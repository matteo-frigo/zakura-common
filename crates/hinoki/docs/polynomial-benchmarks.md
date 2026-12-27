# Polynomial openings on current Bonsai payments

These are complete serialized proofs for the [17-tree Ironwood payment circuit](https://github.com/zakura-core/common/pull/1186).
BEEP is the default. The two experimental layouts trade verification time
and, for the expanded layout, additional encoding work for fewer bytes.
All 288 timed proofs and 72 warm-ups passed verification and replay.

## Proof sizes

Each row pools 48 timed proofs across both worker counts. The opening includes
the header binding. Savings are relative to upstream BEEP for that payment.

| Payment | Opening | Mean total bytes | Observed range | Mean opening bytes | Mean bytes saved | Reduction |
|---|---|---:|---:|---:|---:|---:|
| 2×2 | BEEP | 69,317.3 | 68,448–69,952 | 47,637.3 | — | — |
| 2×2 | Equal | 65,011.3 | 64,384–65,472 | 43,331.3 | 4,306.0 | 6.21% |
| 2×2 | Expanded | 62,101.3 | 61,568–62,496 | 40,421.3 | 7,216.0 | 10.41% |
| 5×5 | BEEP | 73,782.7 | 73,012–74,356 | 50,274.7 | — | — |
| 5×5 | Equal | 71,480.7 | 70,756–71,876 | 47,972.7 | 2,302.0 | 3.12% |
| 5×5 | Expanded | 68,563.3 | 67,900–69,020 | 45,383.3 | 5,219.3 | 7.07% |

## Timings

Medians in milliseconds with the interquartile range in parentheses,
24 timed samples per row. The percentage columns compare each median to
BEEP with the same worker count. Verification includes decoding.

| Workers | Payment | Opening | Prove | Change | Decode + verify | Change |
|---:|---|---|---:|---:|---:|---:|
| 1 | 2×2 | BEEP | 639.76 (631.5–648.9) | — | 74.17 (71.4–76.8) | — |
| 1 | 2×2 | Equal | 622.39 (611.2–631.8) | −2.72% | 89.25 (86.8–92.3) | +20.34% |
| 1 | 2×2 | Expanded | 705.12 (701.4–714.1) | +10.22% | 89.91 (88.3–91.3) | +21.22% |
| 1 | 5×5 | BEEP | 996.59 (986.7–1,029.9) | — | 112.19 (109.7–114.8) | — |
| 1 | 5×5 | Equal | 959.00 (948.0–967.7) | −3.77% | 139.06 (137.0–141.5) | +23.95% |
| 1 | 5×5 | Expanded | 1,177.85 (1,170.6–1,184.2) | +18.19% | 142.62 (141.2–147.3) | +27.12% |
| 8 | 2×2 | BEEP | 339.71 (328.6–347.5) | — | 69.17 (66.7–71.4) | — |
| 8 | 2×2 | Equal | 348.68 (338.1–353.7) | +2.64% | 74.90 (72.2–78.4) | +8.28% |
| 8 | 2×2 | Expanded | 357.31 (353.7–362.1) | +5.18% | 77.14 (75.4–79.8) | +11.52% |
| 8 | 5×5 | BEEP | 500.63 (485.1–504.5) | — | 108.24 (105.8–111.6) | — |
| 8 | 5×5 | Equal | 502.29 (481.7–509.0) | +0.33% | 119.65 (117.7–123.0) | +10.54% |
| 8 | 5×5 | Expanded | 549.14 (540.8–556.7) | +9.69% | 121.59 (120.2–122.9) | +12.33% |

Small differences between medians can be workload noise, especially when
the interquartile ranges overlap. The timings are specific to this host.

## What changed upstream

I used [724d741c](https://github.com/zakura-core/common/commit/724d741c770d71fe5170c9298a03572cee3db402)
for the comparison. The starting point for this experiment was
[the suggestion in #1121](https://github.com/zakura-core/common/issues/1121).
The current baseline includes the [3,072 pad words](https://github.com/zakura-core/common/pull/1126),
[16× second payment fold](https://github.com/zakura-core/common/pull/1148),
[17-tree Bonsai Lite circuit](https://github.com/zakura-core/common/pull/1186),
[deferred verifier rows](https://github.com/zakura-core/common/pull/1114)
and [parallel signature compilation](https://github.com/zakura-core/common/pull/1187).
BEEP now uses 37 + 28 queries for 2×2 and 35 + 27 for 5×5 with these circuits.
The earlier experiment used a different circuit and narrower second BEEP
fold. Comparing the old polynomial measurements with current BEEP would
mix the effects of several changes.

I used [the joint-budget idea in #1155](https://github.com/zakura-core/common/issues/1155)
and [#1171](https://github.com/zakura-core/common/pull/1171) to tune the
two polynomial layers. Both backends keep both sets of leaf salts.
[Removing the first salt](https://github.com/zakura-core/common/issues/1219)
and [changing BEEP's DEEP sample count](https://github.com/zakura-core/common/issues/1168)
are separate proposals. The experiment leaves scalar BEEP's schedule
alone. It binds the polynomial mask layout, pad count, dimensions and
sampling parameters into the experimental key and transcript, as discussed
for scalar masking in [#1215](https://github.com/zakura-core/common/pull/1215).

## Layout selection

The equal layout holds the encoded field payload of each table at the
upstream value. The expanded layout allows twice as many field bytes
in the first table and four times as many in the second. Together that
is 2.4× the field payload. These counts describe encoding work. They
exclude tree nodes and salts and do not measure peak memory.

| Payment | Opening | Grid row log | Logical words | Encoded field payload, MiB | Queries | Disclosed base words |
|---|---|---:|---:|---|---|---:|
| 2×2 | BEEP | 16 | 61,609 | 64 + 16 | 37 + 28 | 1,371 |
| | Equal | 16 | 61,609 | 64 + 16 | 22 + 17 | 1,769 |
| | Expanded | 16 | 61,609 | 128 + 64 | 19 + 14 | 1,617 |
| 5×5 | BEEP | 16 | 99,985 | 128 + 32 | 35 + 27 | 1,476 |
| | Equal | 16 | 99,985 | 128 + 32 | 21 + 16 | 2,027 |
| | Expanded | 17 | 99,931 | 256 + 128 | 18 + 13 | 1,911 |

I screened power-of-two widths of 4, 8, 16 and 32 extension lanes and
different expansion factors. Sixteen lanes at both layers worked well at
these payload limits and keep the four quadratic rounds in each layer.
I also tried witness grid row logs 13 through 20. Logs 13 and 14 failed
the bridge layout checks. Moving 5×5 to 17 shortened the non-opening
portion by 328 bytes without changing the 202-element terminal length.
The equal layout keeps the original grid for a controlled comparison.

[The tuning script](polynomial_search.py) reproduces the local search
for degrees, query counts, ranks, shortening and agreement thresholds at
the selected table sizes. It searches within three queries on either
side of each count and trims expensive candidates. It estimates the
bounds in log space, checks that an appropriate binary pentanomial
exists, then checks the selected values with integer ratios. It makes no
global optimality claim. [Protocol notes](polynomial-opening.md) give
the formulas and [Lean](../formal/README.md) checks the conditional
budget at each chosen parameter set. Neither polynomial opening uses
grinding. Both keep the earlier Hinoki grinding.

## Checking the sizes

Each full proof contains the circuit reductions, the fixed opening
fields, and the sibling hashes needed for two Merkle multiproofs.
The fixed part of the opening includes two 32-byte roots, a 32-byte
mixer seed, 16 bytes per disclosed base word and a 32-byte salt per
queried row. Scalar BEEP also sends twenty 8-byte opening nonces.
The header includes the first root, seed and early binding. Each is
counted once.

| Payment | Opening | Outside opening | Fixed opening | Expected total with shared paths |
|---|---|---:|---:|---:|
| 2×2 | BEEP | 21,680 | 24,272 | 69,323.01 |
| | Equal | 21,680 | 29,648 | 65,031.05 |
| | Expanded | 21,680 | 27,024 | 62,082.93 |
| 5×5 | BEEP | 23,508 | 25,856 | 73,761.18 |
| | Equal | 23,508 | 33,712 | 71,502.24 |
| | Expanded | 23,180 | 31,664 | 68,498.77 |

The rightmost column assumes uniform sampling without replacement in
each tree. At a depth with m nodes, a given node is empty with probability
C(n−n/m,t) / C(n,t) for n leaves and t queries. Summing the expected
occupied internal nodes, excluding the root, and adding 2−t gives the
expected number of siblings. Actual files differ because the paths share
different nodes.

The timed builds saved the complete serialized proofs and verified
them with prepared verification keys. A separate instrumented build
then read all the files back from disk. It printed the opening lengths
at decode time and the two sets of query indices recomputed during
verification. This also exercised the patched verifier on the upstream
proofs. [The independent byte counter](polynomial_sizes.py) walks those
index sets up the trees and charges 32 bytes for every missing sibling.
It checks the resulting opening and total lengths against the decoder,
the timed measurement and the actual file. This uses the Rust verifier
to derive the positions. It provides a separate size calculation, with
no claim of a second cryptographic implementation.

## Measurement method

I used a Ryzen 9 9950X with boost disabled, Rust 1.97.1 and the locked
release build with `-C target-cpu=native`. Both builds enable
`recovery-circuit`, `hinoki/experimental-field`, `hinoki/merkle-batches`
and `hinoki/xof-batches`. CPU 15 ran the single-worker test. CPUs 8–15,
eight physical cores sharing an L3 cache, ran the eight-worker test.
The worker count is `RAYON_NUM_THREADS`. Each process ran one test thread.

The baseline checkout had only the ignored measurement harness added.
The two polynomial profiles ran in one patched binary. Each of the six
orders of BEEP, equal and expanded ran once per worker count. Each batch
used a fresh process. For each payment size, I discarded the first proof
and first verification, then measured four of each. This gives 24 timed
proofs per payment, backend and worker count. I did not discard outliers.

The harness uses the seeded test wallet and public inputs for each size
and fresh prover randomness on every run. Proving includes witness and
proof construction through the payment API and serialization. Verification
includes decoding, public-input checks and verification through the
verification-only key. Key compilation, wallet setup, signing, conversion
to the verifier and file I/O are outside the timers. This is a repeated
payment workload on one machine. It does not measure cold starts, different
wallets or full transaction processing.

## Reproduction

Run these commands in the committed experimental checkout on Linux with
Python 3.9 or newer. The first two use the checked-in data. The third
builds fresh source trees from Git, runs the interleaved measurements,
saves the files, and replays them. Set `ONE_CPU` and `EIGHT_CPUS` for
the local topology. The output directory must be new.

```sh
python3 -B crates/hinoki/docs/polynomial_sizes.py
python3 -B crates/hinoki/docs/polynomial_search.py
ONE_CPU=15 EIGHT_CPUS=8-15 python3 -B crates/hinoki/docs/polynomial_bench.py /tmp/hinoki-run
```

For replay alone, supply a previous run directory containing `logs/`
and `polynomial-payment-samples.csv`. The command builds a new verifier
and checks the regenerated CSV against the original.

```sh
python3 -B crates/hinoki/docs/polynomial_bench.py /tmp/hinoki-check --replay /tmp/hinoki-run
```

[The CSV](polynomial-payment-samples.csv) includes run zero for auditing.
Each row records both index sets and the SHA-256 digest of the complete
proof. New runs use fresh randomness and will have different digests.

## Regression checks

The experimental keys and proof fixtures are new. All existing upstream
pins, expected proofs and consensus vectors remain unchanged. No wallet
or transaction format selects these new keys. An experimental payment
requires explicit agreement on the opening by the prover and verifier.
The tests reject proofs across the three layouts, as well as truncated
proofs and changed public inputs. The four stored experimental proof
lengths are 64,928 and 71,204 bytes for equal, 62,272 and 68,508 bytes
for expanded. The payment pins and experimental fixtures also passed a
build without the optional field, Merkle and XOF batch features.

The release checks passed 272 Hinoki unit tests, two integration tests,
ten payment tests and twelve JoinSplit regression tests. The ignored
benchmark was run separately. Clippy, formatting, the device prover
without default features and the [Lean audit](../formal/README.md)
also passed. To repeat the core checks, use the following commands.

```sh
export RUSTFLAGS="-C target-cpu=native" RUST_MIN_STACK=8388608 RAYON_NUM_THREADS=4
cargo test --locked --release -p zakura-hinoki \
  --features experimental-field,merkle-batches,xof-batches,device-key,device-prover
cargo check --locked --release -p zakura-hinoki --no-default-features --features device-prover
cargo test --locked --release -p zakura-orchard --lib \
  --features recovery-circuit,hinoki/experimental-field,hinoki/merkle-batches,hinoki/xof-batches \
  -- ironwood_join_split::proof::payment::tests ironwood_join_split::proof::tests \
  ironwood_join_split::tests::fixtures --test-threads=1
./crates/hinoki/formal/check.sh
```
