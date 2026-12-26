# Ironwood payment opening measurements

The [experimental opening](polynomial-opening.md) reduced complete proof
bytes by 6.9% and 7.5% and median proving time by 6.1% and 6.4%.
Median verification time rose by 11.8% and 14.0%. BEEP remains the default.

| Payment | Backend | Mean bytes | Observed range | Prove ms | Decode and verify ms |
|---|---|---:|---:|---:|---:|
| 2×2 | BEEP | 70,456 | 69,776–70,928 | 673.16 | 75.75 |
| 2×2 | Polynomial with sumcheck | 65,571.2 | 65,120–65,984 | 632.07 | 84.72 |
| 5×5 | BEEP | 77,268 | 76,836–77,764 | 1,077.11 | 123.88 |
| 5×5 | Polynomial with sumcheck | 71,461.6 | 70,724–71,844 | 1,008.00 | 141.28 |

BEEP used zakura-core/common at `6c13e948` with the benchmark harness
and a policy print outside the timed section. Both builds ran on Linux
x86-64, Ryzen 9 9950X with boost disabled, CPU 15, one Rayon worker,
Rust 1.97.1, release with native code generation. Each process prepared
a Bonsai payment witness and key for each shape, generated 11 proofs
including serialization, then decoded and verified every proof with a
separate verifier key. The order was BEEP, polynomial, polynomial, BEEP.
Times are medians of 20 samples per cell after excluding run zero in
each process. [Raw samples](polynomial-payment-samples.csv) include
the warmups. Results are specific to this host and thread count.

## Proof length check

| Payment | Backend | Queries | Fixed opening bytes | Expected opening bytes | Expected complete bytes |
|---|---|---|---:|---:|---:|
| 2×2 | BEEP | 37 + 28 | 24,480 | 48,746 | 70,426 |
| 2×2 | Polynomial | 23 + 17 | 29,808 | 43,837 | 65,517 |
| 5×5 | BEEP | 35 + 27 | 28,624 | 53,885 | 77,393 |
| 5×5 | Polynomial | 21 + 16 | 33,712 | 47,994 | 71,502 |

The opening includes both roots, seed, field messages, work nonces
where applicable, salts and shared Merkle paths. Only the paths vary.
Each occupied internal node adds its missing children to the proof.
For a depth with m nodes, each is empty with probability
C(n−n/m,t)/C(n,t) under t distinct uniform samples. The calculator
sums expected sibling counts and adds 32 bytes per hash.

Separate diagnostic runs measured the rest of the serialized proof
at 21,680 and 23,508 bytes in both backends. These exceed the implied
constants in the shared chat by 138 and 77 bytes. The expected opening
sizes reproduce the chat estimates. CSV opening lengths and sibling
counts are derived by subtraction.

## Straight Polygero estimates

| Layout | 2×2 opening | 2×2 complete | 5×5 opening | 5×5 complete |
|---|---:|---:|---:|---:|
| Single invocation | 158,065 | 179,745 | 187,033 | 210,541 |
| Two invocations | 110,804 | 132,484 | 120,015 | 143,523 |

These are illustrative expected byte counts for a different opening.
There is no Rust measurement or optimality claim for these rows.
The model pairs the same 62,280 or 100,656 base words, keeps the
16-byte trace lift and replaces the mixer with the Longfellow linear
root layout (k−t data positions and three mask rows). It uses a
256-bit field and the same maximum encoded field payload per table as
the experiment. Each query sends all rows. Roots, hashes and root
salts cost 32 bytes each. Children have no masks or salts. The 3k+s
response elements are either sent directly or packed into the child.
The model assumes Hinoki framing and excludes any further cost for
early witness selection.

The calculator specifies the chosen layouts and checks the per-layer
interactive error against 2⁻¹³⁰ with exact fractions. The counting formula is recorded in
`longfellow-zk/formal/polygero/README.md` and the linear layout in
`longfellow-zk/rust/src/runtime/v2/polygero/DESIGN.md` at `7b921f84`.
These estimates do not establish security for a composed Hinoki proof.

## Reproduction

Run from the repository root. Choose an available CPU if 15 is unavailable.
The patched checkout can exercise both profiles with the same harness.

```sh
python3 crates/hinoki/docs/polynomial_sizes.py
export RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=1 HINOKI_SAMPLES=10
unset HALO2_BITZ_OPENING_TIMINGS
benchmark_payment() {
    taskset -c 15 cargo test --locked --release -p zakura-orchard --lib \
        --features recovery-circuit,hinoki/experimental-field,hinoki/merkle-batches,hinoki/xof-batches \
        benchmark_payment_opening -- --ignored --nocapture
}
unset HINOKI_POLYNOMIAL
benchmark_payment
HINOKI_POLYNOMIAL=1 benchmark_payment
HINOKI_POLYNOMIAL=1 benchmark_payment
benchmark_payment
```

Set `HALO2_BITZ_OPENING_TIMINGS=1` in a separate run to print opening
sizes. For correctness checks run the following commands.

```sh
cargo test --locked --release -p zakura-hinoki \
    --features experimental-field,merkle-batches,xof-batches
cargo test --locked --release -p zakura-orchard --lib \
    --features recovery-circuit,hinoki/experimental-field,hinoki/merkle-batches,hinoki/xof-batches \
    payment::tests
cargo check --locked -p zakura-hinoki --no-default-features --features device-prover
```
