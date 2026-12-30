import FibonacciHeron.Upstream
import FibonacciHeron.LucasIdentities
import FibonacciHeron.TheoremCond

/-!
# Finiteness of Fibonacci Heron Triangles via the `abc` Conjecture (`C10B`)

Formalizes Theorem 1 (`T_cond`) and Lemma 1 (`lem:n/3`) of
Attila Bérczes, Lajos Hajdu, Florian Luca, István Pink, and László Szalay,
*On Fibonacci triangles* (`arXiv:2612.04719v1`), discharging the `abc` conjecture
verbatim via `Statements.abc` from `lsernau/abc-lean@6b1a33c1`
(independently verified at `https://math.mit.edu/~drew/abc-lean/`).
-/
