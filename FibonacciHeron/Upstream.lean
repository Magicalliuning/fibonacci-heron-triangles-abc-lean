module

public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Upstream Signatures for `arXiv:2612.04719v1` (`C10B`)

Verbatim reproduction of the MIT-verified (`https://math.mit.edu/~drew/abc-lean/`)
`abc` conjecture declaration from `lsernau/abc-lean` (`6b1a33c1a32933e35fb9584b09ac00f74f4eea16`,
`Statements.lean`):
- `Statements.abc`
- `Statements.abc_explicit`

Also defines Heron triangles and Fibonacci Heron triangles following
Attila Bérczes, Lajos Hajdu, Florian Luca, István Pink, and László Szalay,
*On Fibonacci triangles* (`arXiv:2612.04719v1`).
-/


@[expose] public section

set_option linter.unusedVariables false

namespace FibonacciHeron

open UniqueFactorizationMonoid

/-- Verbatim signature of `Statements.abc` from `lsernau/abc-lean@6b1a33c1`
(verified PASS at `https://math.mit.edu/~drew/abc-lean/`). -/
def AbcStatement : Prop :=
  ∀ {ε : ℝ} (hε : 0 < ε),
    ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)

/-- Verbatim signature of `Statements.abc_explicit` from `lsernau/abc-lean@6b1a33c1`. -/
def AbcExplicitStatement : Prop :=
  ∀ (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c),
    c ≤ Real.exp (2 ^ 2 ^ (12 * n + 89)) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ)

/-- Derivation of `AbcStatement` from `AbcExplicitStatement` (mirrors `Theorems.abc`). -/
theorem abcStatement_of_explicit (h : AbcExplicitStatement) : AbcStatement := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨Real.exp (2 ^ 2 ^ (12 * n + 89)), fun a b c ha hb hcop hadd => ?_⟩
  have h1 := h n ha hb hcop hadd
  refine h1.trans ?_
  have hrad_ge1 : (1 : ℝ) ≤ (radical (a * b * c) : ℕ) := by
    have hpos : 0 < (radical (a * b * c) : ℕ) := by
      have habc : a * b * c ≠ 0 := by
        have hc : 0 < c := by omega
        positivity
      exact Nat.pos_of_ne_zero (fun h0 => habc (by
        have := radical_dvd_self (a := a * b * c)
        rw [h0] at this
        exact zero_dvd_iff.mp this))
    exact_mod_cast hpos
  have hexp : (1 : ℝ) + 1 / ((n : ℝ) + 1) ≤ 1 + ε := by linarith
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hrad_ge1 hexp)
    (Real.exp_pos _).le

/-- A positive integer triple `(a, b, c)` forms a Heron triangle if it satisfies the strict
triangle inequalities and has a positive integer area `A` (i.e. `16 A^2 = (a+b+c)(a+b-c)(a+c-b)(b+c-a)`). -/
def IsHeronTriangle (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧
  a + b > c ∧ a + c > b ∧ b + c > a ∧
  ∃ A : ℕ, 0 < A ∧
    16 * A ^ 2 = (a + b + c) * (a + b - c) * (a + c - b) * (b + c - a)

/-- An isosceles Fibonacci Heron triangle `(F_m, F_n, F_n)` with `m < n` (in the paper's notation,
`m = n - k` with `1 ≤ k < n`). -/
def IsIsoscelesFibonacciHeron (m n : ℕ) : Prop :=
  m < n ∧ IsHeronTriangle (Nat.fib m) (Nat.fib n) (Nat.fib n)

/-- The unique known Fibonacci Heron triangle `(5, 5, 8) = (F_5, F_5, F_6)` of Harborth–Kemnitz,
which has area `12`. -/
theorem harborth_kemnitz_5_5_8 :
    IsHeronTriangle (Nat.fib 5) (Nat.fib 5) (Nat.fib 6) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, 12, by decide, ?_⟩
  decide

end FibonacciHeron
end
