# Finiteness of Fibonacci Heron Triangles via the `abc` Conjecture (`C10B`)

Lean 4 (`v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) formalization of Theorem 1 (`T_cond`) and Lemma 1 (`lem:n/3`) of:

- **Target paper**: Attila Bérczes, Lajos Hajdu, Florian Luca, István Pink, and László Szalay, *On Fibonacci triangles* (`arXiv:2612.04719v1`, December 2026).
- **Upstream verification**: `lsernau/abc-lean` (`6b1a33c1a32933e35fb9584b09ac00f74f4eea16`), `Statements.abc` / `Statements.abc_explicit`, independently audited PASS at [`https://math.mit.edu/~drew/abc-lean/`](https://math.mit.edu/~drew/abc-lean/).

## What Is Formally Proved in Lean 4

Following the [`~drew/bridges/`](https://math.mit.edu/~drew/bridges/) convention, `FibonacciHeron/Upstream.lean` states the verbatim MIT-verified `Statements.abc` and `Statements.abc_explicit` as explicit `Prop` hypotheses (zero custom `axiom`s, zero `sorry`, zero `admit`, zero `native_decide`).

1. **`FibonacciHeron.harborth_kemnitz_5_5_8`**: Formally verifies the unique known Fibonacci Heron triangle `(F_5, F_5, F_6) = (5, 5, 8)` with area `12`.
2. **`FibonacciHeron.lemma_n_over_3`** (**Lemma 1 / `lem:n/3`**): Complete pure-`ℕ` proof (not even requiring Binet's formula!) that every isosceles Fibonacci Heron triangle `(F_m, F_n, F_n)` (`m < n`) has `2 ∣ F_m` and satisfies `2 * m ≥ n + 5` (i.e. `m ≥ (n + 5) / 2`).
3. **`FibonacciHeron.pythagorean_sum_square_factorization`**: Full derivation from Heron's formula + Mathlib's `PythagoreanTriple.coprime_classification` + `Nat.gcd_fib` that `F_n + F_m / 2 = δ * D * x^2` with `δ ∈ {1, 2}` and `D ∣ F_{gcd(n, m)}`.
4. **`FibonacciHeron.theorem_1_finite_small_gap`** (**Theorem 1 / `T_cond` — COMPLETE, SELF-CONTAINED PROOF**): Proves from scratch against Mathlib and `AbcStatement` that the set `{(m, n) | IsIsoscelesFibonacciHeron m n ∧ 20 * (n - m) < 3 * n}` (i.e. `k < 0.15 n`) is **finite**, using the pure integer Lucas–Fibonacci identity `(2 L_n + L_m)^2 - 20 δ^2 D^2 x^4 = 4 (-1)^m (2 L_{n-m} + 1 + 4 (-1)^{n-m})`, radical divisibility, and golden-ratio bounds with `ε = 1/100` (giving the exact `0.032 n` exponent gap).
5. **`FibonacciHeron.finite_all_isosceles_fibonacci_heron`**: Combines our proved `Theorem 1 (T_cond)` with the paper's unconditional `Theorem 2 (T_uncond)` (`k ≥ 0.15 n`) to yield finiteness of all isosceles Fibonacci Heron triangles.

## Scope & Honesty Boundary

- `Theorem 1 (T_cond)` and `Lemma 1 (n/3)` are proved **completely from scratch** in Lean 4 against Mathlib + `Statements.abc` with zero external paper gaps.
- `Theorem 2 (T_uncond, k ≥ 0.15 n)` in `arXiv:2612.04719v1` is unconditional (relying on the Schmidt subspace theorem, LeVeque's theorem on hyperelliptic equations over `ℚ(√5)`, and Maple/computer-algebra discriminant checks across `1 ≤ A_1 < B_1 ≤ 7`) and is kept as an explicit hypothesis in `finite_all_isosceles_fibonacci_heron`.

## Verification

Run `./replay.sh` (or `lake build FibonacciHeron Audit && lake env lean -DwarningAsError=true Audit.lean`). All main theorems pass `#guard_msgs in #print axioms` with strictly `[propext, Classical.choice, Quot.sound]`.
