"""Reproduce the two builds, interleaved timings and independent replay on Linux."""

import argparse
import csv
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

BASE = "724d741c770d71fe5170c9298a03572cee3db402"
ROOT = Path(__file__).resolve().parents[3]
PAY = Path("crates/orchard/src/circuit/halo2/recovery/ironwood_join_split/proof/payment.rs")
FEATURES = "recovery-circuit,hinoki/experimental-field,hinoki/merkle-batches,hinoki/xof-batches"
# Six blocks per worker count, each permutation exactly once.
BATCHES = ["before", "poly", "expanded", "expanded", "poly", "before",
           "poly", "expanded", "before", "before", "expanded", "poly",
           "expanded", "before", "poly", "poly", "before", "expanded"]
SAMPLES = 4
ENV = dict(os.environ, RUSTFLAGS="-C target-cpu=native", RUST_MIN_STACK="8388608",
           HINOKI_SAMPLES=str(SAMPLES), RAYON_NUM_THREADS="1")
for var in ["HALO2_BITZ_OPENING_TIMINGS", "HINOKI_POLYNOMIAL", "HINOKI_REPLAY",
            "HINOKI_SAVE", "HINOKI_EXPANDED", "CARGO_TARGET_DIR"]:
    ENV.pop(var, None)


def baseline(source, dest):
    """Copy just the benchmark, selecting the stock key and omitting replay."""
    code = (source / PAY).read_text()
    start = code.index("    /// Time the payment API")
    end = code.index("    fn two_note_key()", start)
    bench = code[start:end]
    i = bench.index('            let key = if std::env')
    j = bench.index('            let mut proofs = Vec::new();')
    bench = bench[:i] + "            let key = BonsaiJoinSplitKey::<N>::new().unwrap();\n" + bench[j:]
    replace_once(dest / PAY, "    fn two_note_key()", bench + "    fn two_note_key()")


def replace_once(path, text, replacement):
    data = path.read_text()
    assert data.count(text) == 1, (path, text)
    path.write_text(data.replace(text, replacement))


def instrument(dest):
    """Only the third, untimed binary prints the decoder and verifier trace."""
    src = dest / "crates/hinoki/src"
    site = "        indices.into_iter().collect()"
    replace_once(src / "pcs/beep/mod.rs", site,
                 '        std::eprintln!("sites {positions} {indices:?}");\n' + site)
    length = "        let beep_len = opening.len().checked_sub(prefix_len)?;"
    replace_once(src / "proof/proof_encoding.rs", length, length + '\n' +
                 '        std::eprintln!("opening_bytes {}", root.0.len() + '
                 'mixer_seed.len() + values.len() + beep_len);')


def build(tree):
    cmd = ["cargo", "test", "--locked", "--release", "-p", "zakura-orchard", "--lib",
           "--features", FEATURES, "--no-run", "--message-format=json"]
    output = subprocess.check_output(cmd, cwd=tree, env=ENV, text=True)
    binaries = [obj["executable"] for line in output.splitlines()
                if (obj := json.loads(line)).get("executable")]
    assert len(binaries) == 1
    return binaries[0]


def test(binary, path, backend, workers, cpus, replay=False):
    env = dict(ENV, RAYON_NUM_THREADS=str(workers))
    if backend == "expanded":
        env["HINOKI_EXPANDED"] = "1"
    elif backend == "poly":
        env["HINOKI_POLYNOMIAL"] = "1"
    env["HINOKI_REPLAY" if replay else "HINOKI_SAVE"] = str(path)
    cmd = ["taskset", "-c", cpus, binary, "benchmark_payment_opening", "--ignored",
           "--nocapture", "--test-threads=1"]
    log = path / ("replay" if replay else "timing")
    with log.open("x") as out:
        subprocess.run(cmd, env=env, stdout=out, stderr=subprocess.STDOUT, check=True)


def collect(path):
    workers, batch, backend = path.name.split("-")
    elapsed = {}
    timing_log = (path / "timing").read_text()
    assert "test result: ok. 1 passed" in timing_log
    for line in timing_log.splitlines():
        if "payment n=" in line:
            row = {k: int(v) for k, v in re.findall(r"(\w+)=(\d+)", line)}
            elapsed.setdefault((row.pop("n"), row.pop("run")), {}).update(row)
    assert len(elapsed) == 2 * (SAMPLES + 1)
    replay = (path / "replay").read_text()
    assert "test result: ok. 1 passed" in replay
    trace = re.findall(r"opening_bytes (\d+)\nsites (\d+) \{(.*?)\}\n"
                       r"sites (\d+) \{(.*?)\}\nreplay n=(\d+) run=(\d+) bytes=(\d+)", replay)
    assert len(trace) == len(elapsed), path
    for opening, n0, q0, n1, q1, notes, run, size in trace:
        timing = elapsed.pop((int(notes), int(run)))
        data = (path / f"{notes}-{run}.bin").read_bytes()
        assert timing["bytes"] == int(size) == len(data)
        yield [workers, batch, backend, notes, run, size, opening, timing["prove_us"],
               timing["verify_us"], hashlib.sha256(data).hexdigest(),
               n0, q0.replace(",", ""), n1, q1.replace(",", "")]


def save(out):
    csv_path = out / "polynomial-payment-samples.csv"
    with csv_path.open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow("workers batch backend notes run total_bytes opening_bytes prove_us "
                        "decode_verify_us sha256 leaves0 sites0 leaves1 sites1".split())
        for path in sorted((out / "logs").iterdir()):
            writer.writerows(collect(path))
    subprocess.run([sys.executable, "-B", str(Path(__file__).with_name("polynomial_sizes.py")),
                    str(csv_path)], check=True)


def checkout(path, rev):
    path.mkdir()
    archive = subprocess.Popen(["git", "archive", rev], cwd=ROOT, stdout=subprocess.PIPE)
    subprocess.run(["tar", "-xf", "-", "-C", path], stdin=archive.stdout, check=True)
    assert archive.wait() == 0


def main(out, saved=None):
    out.mkdir()
    (out / "logs").mkdir()
    a, b = out / "base", out / "patched"
    checkout(b, "HEAD")
    if saved is None:
        checkout(a, BASE)
        baseline(b, a)
        binaries = {"before": build(a), "poly": build(b)}
        binaries["expanded"] = binaries["poly"]
    for workers, cpus in [(1, os.getenv("ONE_CPU", "15")), (8, os.getenv("EIGHT_CPUS", "8-15"))]:
        for batch, backend in enumerate(BATCHES, 1):
            path = out / "logs" / f"{workers}-{batch}-{backend}"
            path.mkdir()
            print(path, flush=True)
            if saved is None:
                test(binaries[backend], path, backend, workers, cpus)
            else:
                original = saved / "logs" / path.name
                for filename in ["timing"] + [f"{n}-{i}.bin" for n in (2, 5)
                                              for i in range(SAMPLES + 1)]:
                    (path / filename).write_bytes((original / filename).read_bytes())
    instrument(b)
    verifier = build(b)
    for path in sorted((out / "logs").iterdir()):
        test(verifier, path, path.name.split("-")[-1], 8, os.getenv("EIGHT_CPUS", "8-15"), True)
    save(out)
    if saved is not None:
        name = "polynomial-payment-samples.csv"
        assert (out / name).read_bytes() == (saved / name).read_bytes()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new output directory")
    parser.add_argument("--replay", type=Path, help="read timings and proofs from a previous run")
    args = parser.parse_args()
    main(args.output.resolve(), args.replay)
