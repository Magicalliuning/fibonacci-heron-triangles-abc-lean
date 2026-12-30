module

public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Palomar Challenge: Finiteness of Fibonacci Heron Triangles via the `abc` Conjecture (`C10B`)
-/

@[expose] public section

namespace FibonacciHeron

open UniqueFactorizationMonoid

def AbcStatement : Prop :=
  ∀ {ε : ℝ} (hε : 0 < ε),
    ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)

def IsHeronTriangle (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧
  a + b > c ∧ a + c > b ∧ b + c > a ∧
  ∃ A : ℕ, 0 < A ∧
    16 * A ^ 2 = (a + b + c) * (a + b - c) * (a + c - b) * (b + c - a)

def IsIsoscelesFibonacciHeron (m n : ℕ) : Prop :=
  m < n ∧ IsHeronTriangle (Nat.fib m) (Nat.fib n) (Nat.fib n)

theorem harborth_kemnitz_5_5_8 :
    IsHeronTriangle (Nat.fib 5) (Nat.fib 5) (Nat.fib 6) := by
  sorry

theorem lemma_n_over_3 {m n : ℕ} (hH : IsIsoscelesFibonacciHeron m n) :
    n + 5 ≤ 2 * m := by
  sorry

theorem pythagorean_sum_square_factorization {m n : ℕ} (hH : IsIsoscelesFibonacciHeron m n) :
    ∃ (D δ x : ℕ), 0 < D ∧ (δ = 1 ∨ δ = 2) ∧ 0 < x ∧
      D ∣ Nat.fib (Nat.gcd n m) ∧
      Nat.fib n + Nat.fib m / 2 = δ * D * x ^ 2 := by
  sorry

theorem theorem_1_finite_small_gap (hAbc : AbcStatement) :
    {(m, n) : ℕ × ℕ | IsIsoscelesFibonacciHeron m n ∧ 20 * (n - m) < 3 * n}.Finite := by
  sorry

theorem finite_all_isosceles_fibonacci_heron
    (hAbc : AbcStatement)
    (hUncond : {(m, n) : ℕ × ℕ | IsIsoscelesFibonacciHeron m n ∧ 3 * n ≤ 20 * (n - m)}.Finite) :
    {(m, n) : ℕ × ℕ | IsIsoscelesFibonacciHeron m n}.Finite := by
  sorry

end FibonacciHeron

end
