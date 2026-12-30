module

public import FibonacciHeron.LucasIdentities
public import Mathlib.NumberTheory.PythagoreanTriples
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Proof of Theorem 1 (`T_cond`, `arXiv:2612.04719v1`) via the `abc` Conjecture

Full, complete Lean 4 formalization of Theorem 1 (`T_cond`) of
Bérczes–Hajdu–Luca–Pink–Szalay, *On Fibonacci triangles* (`arXiv:2612.04719v1`):

Assuming `AbcStatement` (verbatim `Statements.abc` from `lsernau/abc-lean@6b1a33c1`),
the set of isosceles Fibonacci Heron triangles `(F_{n-k}, F_n, F_n)` with `k < 0.15 n`
(i.e. `20 * (n - m) < 3 * n`) is **finite**!

Also packages the combined finiteness theorem (`finite_all_isosceles_fibonacci_heron`)
combining our fully proved `Theorem 1 (T_cond)` with the paper's unconditional `Theorem 2 (T_uncond)`
(`k ≥ 0.15 n`).
-/


public section

namespace FibonacciHeron

open UniqueFactorizationMonoid

/-- Pythagorean parameterization of an isosceles Fibonacci Heron triangle `(F_m, F_n, F_n)`:
there exist `D, δ, x : ℕ` with `δ ∈ {1, 2}`, `0 < D`, `0 < x`, `D ∣ Nat.fib (Nat.gcd n m)`,
and `Nat.fib n + Nat.fib m / 2 = δ * D * x ^ 2`. -/
theorem pythagorean_sum_square_factorization {m n : ℕ} (hH : IsIsoscelesFibonacciHeron m n) :
    ∃ (D δ x : ℕ), 0 < D ∧ (δ = 1 ∨ δ = 2) ∧ 0 < x ∧
      D ∣ Nat.fib (Nat.gcd n m) ∧
      Nat.fib n + Nat.fib m / 2 = δ * D * x ^ 2 := by
  obtain ⟨hFm_even, h, hh_pos, hpyth⟩ := isosceles_heron_pythagorean hH
  set b0 := Nat.fib m / 2
  have hb0_pos : 0 < b0 := by
    obtain ⟨t, ht⟩ := hFm_even
    have := hH.2.1
    omega
  set D := Nat.gcd (Nat.fib n) b0
  have hD_pos : 0 < D := Nat.gcd_pos_of_pos_right _ hb0_pos
  have hD_dvd_Fn : D ∣ Nat.fib n := Nat.gcd_dvd_left _ _
  have hD_dvd_b0 : D ∣ b0 := Nat.gcd_dvd_right _ _
  have hD_dvd_gcd_fib : D ∣ Nat.fib (Nat.gcd n m) := by
    rw [Nat.fib_gcd]
    refine Nat.dvd_gcd hD_dvd_Fn ?_
    exact hD_dvd_b0.trans (by obtain ⟨t, ht⟩ := hFm_even; exact ⟨2, by omega⟩)
  -- `D` also divides `h` since `h^2 = F_n^2 - b0^2`.
  have hD_dvd_h : D ∣ h := by
    have hsq : D ^ 2 ∣ h ^ 2 := by
      obtain ⟨u, hu⟩ := hD_dvd_Fn
      obtain ⟨v, hv⟩ := hD_dvd_b0
      refine ⟨u ^ 2 - v ^ 2, ?_⟩
      have hv_le : v ^ 2 ≤ u ^ 2 := by
        have h1 : D ^ 2 * v ^ 2 ≤ D ^ 2 * u ^ 2 := by
          rw [hu, hv] at hpyth; nlinarith
        exact Nat.le_of_mul_le_mul_left h1 (pow_pos hD_pos 2)
      zify [hv_le] at hpyth ⊢
      rw [hu, hv] at hpyth
      push_cast at hpyth
      linarith
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hsq
  obtain ⟨fn', hfn'⟩ := hD_dvd_Fn
  obtain ⟨b0', hb0'⟩ := hD_dvd_b0
  obtain ⟨h', hh'⟩ := hD_dvd_h
  have hfn'_pos : 0 < fn' := by
    have := hH.2.2.1; nlinarith
  have hb0'_pos : 0 < b0' := by nlinarith
  have hh'_pos : 0 < h' := by nlinarith
  have hcop_fn_b0 : Nat.Coprime fn' b0' := by
    have hg := Nat.gcd_div (Nat.gcd_dvd_left (Nat.fib n) b0) (Nat.gcd_dvd_right (Nat.fib n) b0)
    have h1 : Nat.fib n / D = fn' := by rw [hfn']; exact Nat.mul_div_cancel_left fn' hD_pos
    have h2 : b0 / D = b0' := by rw [hb0']; exact Nat.mul_div_cancel_left b0' hD_pos
    rw [h1, h2, Nat.div_self hD_pos] at hg
    exact hg
  have hpyth' : h' ^ 2 + b0' ^ 2 = fn' ^ 2 := by
    rw [hfn', hb0', hh'] at hpyth
    have hD2 : 0 < D ^ 2 := pow_pos hD_pos 2
    nlinarith
  -- `h'` and `b0'` are coprime (any common prime divisor divides `fn'`, contradicting `Coprime fn' b0'`).
  have hcop_h_b0 : Nat.Coprime h' b0' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hph : p ∣ h' := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpb : p ∣ b0' := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpfn2 : p ∣ fn' ^ 2 := by
      rw [← hpyth']
      exact dvd_add (dvd_pow hph (by decide)) (dvd_pow hpb (by decide))
    have hpfn : p ∣ fn' := hp.dvd_of_dvd_pow hpfn2
    have h1 : p ∣ Nat.gcd fn' b0' := Nat.dvd_gcd hpfn hpb
    rw [hcop_fn_b0.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  -- Apply Mathlib's `PythagoreanTriple.coprime_classification` to `(h', b0', fn')`.
  have hPT : PythagoreanTriple (h' : ℤ) (b0' : ℤ) (fn' : ℤ) := by
    unfold PythagoreanTriple
    exact_mod_cast (by nlinarith : h' * h' + b0' * b0' = fn' * fn')
  have hgcdZ : Int.gcd (h' : ℤ) (b0' : ℤ) = 1 := by
    simpa using hcop_h_b0.gcd_eq_one
  obtain ⟨a, b, hxy, hz, _, _⟩ := PythagoreanTriple.coprime_classification.mp ⟨hPT, hgcdZ⟩
  have hfn_eq : (fn' : ℤ) = a ^ 2 + b ^ 2 := by
    rcases hz with h1 | h2
    · exact h1
    · have : (0 : ℤ) < fn' := Int.natCast_pos.mpr hfn'_pos
      nlinarith [sq_nonneg a, sq_nonneg b]
  have hsum_pos : 0 < fn' + b0' := by omega
  rcases hxy with ⟨_, hb0_eq⟩ | ⟨_, hb0_eq⟩
  · -- Case `b0' = 2 * a * b`: `fn' + b0' = (a + b)^2` (`δ = 1`, `x = |a + b|`).
    have hsumZ : ((fn' + b0' : ℕ) : ℤ) = (a + b) ^ 2 := by
      push_cast; rw [hfn_eq, hb0_eq]; ring
    set x := (a + b).natAbs
    have hx_sq : fn' + b0' = x ^ 2 := by
      zify
      push_cast at hsumZ
      rw [hsumZ]
      exact (Int.natAbs_sq (a + b)).symm
    have hx_pos : 0 < x := by
      by_contra hx0
      have : x = 0 := by omega
      rw [this] at hx_sq; omega
    refine ⟨D, 1, x, hD_pos, Or.inl rfl, hx_pos, hD_dvd_gcd_fib, ?_⟩
    rw [hfn', hb0']
    calc D * fn' + D * b0' = D * (fn' + b0') := by ring
      _ = 1 * D * x ^ 2 := by rw [hx_sq]; ring
  · -- Case `b0' = a^2 - b^2`: `fn' + b0' = 2 * a^2` (`δ = 2`, `x = |a|`).
    have hsumZ : ((fn' + b0' : ℕ) : ℤ) = 2 * a ^ 2 := by
      push_cast; rw [hfn_eq, hb0_eq]; ring
    set x := a.natAbs
    have hx_sq : fn' + b0' = 2 * x ^ 2 := by
      zify
      push_cast at hsumZ
      rw [hsumZ, Int.natAbs_sq]
    have hx_pos : 0 < x := by
      by_contra hx0
      have : x = 0 := by omega
      rw [this] at hx_sq; omega
    refine ⟨D, 2, x, hD_pos, Or.inr rfl, hx_pos, hD_dvd_gcd_fib, ?_⟩
    rw [hfn', hb0']
    calc D * fn' + D * b0' = D * (fn' + b0') := by ring
      _ = 2 * D * x ^ 2 := by rw [hx_sq]; ring

/-- Helper: if `A = (U^2) / D1`, `B = (20 * δ^2 * D^2 * x^4) / D1`, `C = V / D1` are all positive
divisors of `U^2`, `20 * δ^2 * D^2 * x^4`, `V` respectively, then
`radical (A * B * C) ≤ 20 * δ * D * x * U * V`. -/
private lemma radical_abc_bound {A B C U δ D x V : ℕ}
    (hA_dvd : A ∣ U ^ 2) (hB_dvd : B ∣ 20 * δ ^ 2 * D ^ 2 * x ^ 4) (hC_dvd : C ∣ V)
    (hU : 0 < U) (hδ : 0 < δ) (hD : 0 < D) (hx : 0 < x) (hV : 0 < V) :
    (radical (A * B * C) : ℕ) ≤ 20 * δ * D * x * U * V := by
  have hM_pos : 0 < 20 * δ * D * x * U * V := by positivity
  have hdvd_pow : A * B * C ∣ (20 * δ * D * x * U * V) ^ 4 := by
    have h1 : A * B * C ∣ U ^ 2 * (20 * δ ^ 2 * D ^ 2 * x ^ 4) * V :=
      mul_dvd_mul (mul_dvd_mul hA_dvd hB_dvd) hC_dvd
    refine h1.trans ?_
    refine ⟨20 ^ 3 * δ ^ 2 * D ^ 2 * U ^ 2 * V ^ 3, ?_⟩
    ring
  have hM4_ne : (20 * δ * D * x * U * V) ^ 4 ≠ 0 := by positivity
  have hrad_dvd : radical (A * B * C) ∣ radical ((20 * δ * D * x * U * V) ^ 4) :=
    radical_dvd_radical hdvd_pow hM4_ne
  rw [radical_pow _ (by decide : 4 ≠ 0)] at hrad_dvd
  have hrad_dvd_M : radical (A * B * C) ∣ 20 * δ * D * x * U * V :=
    hrad_dvd.trans radical_dvd_self
  exact Nat.le_of_dvd hM_pos hrad_dvd_M

/-- **Theorem 1 (`T_cond`, `arXiv:2612.04719v1`)**:
Assuming the `abc` conjecture (`AbcStatement`, verbatim `Statements.abc` from
`lsernau/abc-lean@6b1a33c1`), there are only finitely many isosceles Fibonacci Heron
triangles `(F_{n-k}, F_n, F_n)` with `k < 0.15 n` (i.e. `20 * (n - m) < 3 * n`). -/
theorem theorem_1_finite_small_gap (hAbc : AbcStatement) :
    {(m, n) : ℕ × ℕ | IsIsoscelesFibonacciHeron m n ∧ 20 * (n - m) < 3 * n}.Finite := by
  -- Apply `AbcStatement` with `ε = 1 / 100`.
  obtain ⟨K, hK⟩ := hAbc (ε := (1 : ℝ) / 100) (by norm_num)
  set K₀ : ℝ := max K 1
  have hK₀_pos : (0 : ℝ) < K₀ := by positivity
  have hK_le : K ≤ K₀ := le_max_left K 1
  -- Show every `(m, n)` in the set satisfies `phi ^ (0.032 * n) ≤ C₀` for an explicit constant `C₀`,
  -- which yields an explicit upper bound `N₀` on `n` (and hence on `m < n`).
  set C₀ : ℝ := K₀ * 36 * (40 * 36 * Real.sqrt 2 * 6) ^ ((101 : ℝ) / 100)
  have hC₀_pos : (0 : ℝ) < C₀ := by positivity
  -- Choose `N₀ : ℕ` so that `C₀ < phi ^ ((4 : ℝ) / 125 * N₀)` (note `4 / 125 = 0.032`).
  have hlog_phi_pos : 0 < Real.log phi := Real.log_pos one_lt_phi
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.log C₀ / ((4 / 125 : ℝ) * Real.log phi))
  -- Every pair `(m, n)` in the set lies in `Finset.range N₀ ×ˢ Finset.range N₀`.
  refine ((Finset.range N₀ ×ˢ Finset.range N₀).finite_toSet).subset ?_
  rintro ⟨m, n⟩ ⟨hH, hgap⟩
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  suffices hn_lt : n < N₀ by exact ⟨hH.1.trans hn_lt, hn_lt⟩
  -- Step 1: Extract Pythagorean factorization `F_n + F_m / 2 = δ D x^2`.
  obtain ⟨hFm_even, _, _, _⟩ := isosceles_heron_pythagorean hH
  obtain ⟨D, δ, x, hD_pos, hδ_cases, hx_pos, hD_dvd_fib, hsum_eq⟩ :=
    pythagorean_sum_square_factorization hH
  have hδ_pos : 0 < δ := by rcases hδ_cases with rfl | rfl <;> decide
  have hδ_le2 : δ ≤ 2 := by rcases hδ_cases with rfl | rfl <;> decide
  set k := n - m
  have hk_pos : 0 < k := by have := hH.1; omega
  have hmn : m ≤ n := hH.1.le
  -- Step 2: Integer Diophantine identity `U^2 - 20 δ^2 D^2 x^4 = V_signed`.
  set U : ℕ := 2 * lucas n + lucas m
  have hU_pos : 0 < U := by have := lucas_pos n; omega
  have h2Fn_add_Fm : 2 * Nat.fib n + Nat.fib m = 2 * δ * D * x ^ 2 := by
    obtain ⟨t, ht⟩ := hFm_even
    have ht' : Nat.fib m / 2 = t := by omega
    rw [ht'] at hsum_eq
    calc 2 * Nat.fib n + Nat.fib m = 2 * (Nat.fib n + t) := by omega
      _ = 2 * (δ * D * x ^ 2) := by rw [hsum_eq]
      _ = 2 * δ * D * x ^ 2 := by ring
  set V_signed : ℤ := 4 * (-1 : ℤ) ^ m * (2 * (lucas k : ℤ) + 1 + 4 * (-1 : ℤ) ^ k)
  have hident : (U : ℤ) ^ 2 - (20 * δ ^ 2 * D ^ 2 * x ^ 4 : ℕ) = V_signed := by
    have hid := U_sq_sub_five_sq hmn
    have hsq : 5 * (2 * (Nat.fib n : ℤ) + (Nat.fib m : ℤ)) ^ 2 =
        ((20 * δ ^ 2 * D ^ 2 * x ^ 4 : ℕ) : ℤ) := by
      have hcast : 2 * (Nat.fib n : ℤ) + (Nat.fib m : ℤ) = (2 * δ * D * x ^ 2 : ℕ) := by
        exact_mod_cast h2Fn_add_Fm
      rw [hcast]
      push_cast
      ring
    rw [hsq] at hid
    simpa [U, V_signed, k] using hid
  set V : ℕ := V_signed.natAbs
  have hV_pos : 0 < V := by
    have hinner_ne : (2 * (lucas k : ℤ) + 1 + 4 * (-1 : ℤ) ^ k) ≠ 0 := by
      by_cases hk1 : k = 1
      · rw [hk1]; norm_num
      · have hk2 : 2 ≤ k := by omega
        have hLk3 : (3 : ℤ) ≤ lucas k := by exact_mod_cast lucas_ge_three hk2
        have hpow_ge : (-1 : ℤ) ≤ (-1 : ℤ) ^ k := by
          rcases Nat.even_or_odd k with ⟨j, hk⟩ | ⟨j, hk⟩
          · rw [hk, ← two_mul, pow_mul]; norm_num
          · rw [hk, pow_add, pow_mul]; norm_num
        linarith
    have hVs_ne : V_signed ≠ 0 := by
      simp only [V_signed]
      refine mul_ne_zero (mul_ne_zero (by decide) ?_) hinner_ne
      exact pow_ne_zero m (by decide)
    exact Int.natAbs_pos.mpr hVs_ne
  -- Step 3: Divide out `D1 = gcd(U^2, V)` and apply `AbcStatement` in both sign cases of `V_signed`.
  set B_full : ℕ := 20 * δ ^ 2 * D ^ 2 * x ^ 4
  have hB_full_pos : 0 < B_full := by positivity
  set D1 : ℕ := Nat.gcd (U ^ 2) V
  have hD1_pos : 0 < D1 := Nat.gcd_pos_of_pos_right _ hV_pos
  have hD1_dvd_U2 : D1 ∣ U ^ 2 := Nat.gcd_dvd_left _ _
  have hD1_dvd_V : D1 ∣ V := Nat.gcd_dvd_right _ _
  have hD1_dvd_B : D1 ∣ B_full := by
    have h1 : (D1 : ℤ) ∣ (U : ℤ) ^ 2 := by exact_mod_cast hD1_dvd_U2
    have h2 : (D1 : ℤ) ∣ V_signed := by
      have : (D1 : ℤ) ∣ (V : ℤ) := by exact_mod_cast hD1_dvd_V
      exact Int.dvd_natAbs.mp this
    have h3 : (D1 : ℤ) ∣ (B_full : ℤ) := by
      have : (B_full : ℤ) = (U : ℤ) ^ 2 - V_signed := by linarith [hident]
      rw [this]; exact dvd_sub h1 h2
    exact Int.ofNat_dvd.mp h3
  set A0 := U ^ 2 / D1
  set B0 := B_full / D1
  set C0 := V / D1
  have hA0_pos : 0 < A0 := Nat.div_pos (Nat.le_of_dvd (pow_pos hU_pos 2) hD1_dvd_U2) hD1_pos
  have hB0_pos : 0 < B0 := Nat.div_pos (Nat.le_of_dvd hB_full_pos hD1_dvd_B) hD1_pos
  have hC0_pos : 0 < C0 := Nat.div_pos (Nat.le_of_dvd hV_pos hD1_dvd_V) hD1_pos
  have hA0_cop_C0 : Nat.Coprime A0 C0 := by
    have hg := Nat.gcd_div hD1_dvd_U2 hD1_dvd_V
    rw [Nat.div_self hD1_pos] at hg
    exact hg
  have hU2_abc : (A0 : ℝ) ≤ K₀ * ((20 * δ * D * x * U * V : ℕ) : ℝ) ^ ((101 : ℝ) / 100) := by
    have hrad_le : ∀ (X Y Z : ℕ), X * Y * Z = A0 * B0 * C0 →
        ((radical (X * Y * Z) : ℕ) : ℝ) ≤ ((20 * δ * D * x * U * V : ℕ) : ℝ) := fun X Y Z heq => by
      rw [heq]
      exact_mod_cast radical_abc_bound
        (Nat.div_dvd_of_dvd hD1_dvd_U2) (Nat.div_dvd_of_dvd hD1_dvd_B)
        (Nat.div_dvd_of_dvd hD1_dvd_V) hU_pos hδ_pos hD_pos hx_pos hV_pos
    rcases le_or_gt 0 V_signed with hpos | hneg
    · -- `V_signed ≥ 0`: `B0 + C0 = A0`, `Coprime B0 C0`.
      have hV_eq : (V : ℤ) = V_signed := Int.natAbs_of_nonneg hpos
      have hadd_full : B_full + V = U ^ 2 := by
        have : (B_full : ℤ) + (V : ℤ) = (U : ℤ) ^ 2 := by linarith [hident, hV_eq]
        exact_mod_cast this
      have hadd : B0 + C0 = A0 := by
        have hmul : D1 * (B0 + C0) = D1 * A0 := by
          rw [mul_add, Nat.mul_div_cancel' hD1_dvd_B, Nat.mul_div_cancel' hD1_dvd_V,
            Nat.mul_div_cancel' hD1_dvd_U2, hadd_full]
        exact Nat.eq_of_mul_eq_mul_left hD1_pos hmul
      have hcop : Nat.Coprime B0 C0 := by
        have h1 : Nat.Coprime (B0 + C0) C0 := hadd.symm ▸ hA0_cop_C0
        simpa [Nat.coprime_add_self_right] using h1
      have habc := hK B0 C0 A0 hB0_pos hC0_pos hcop hadd
      have hrad := hrad_le B0 C0 A0 (by ring)
      calc (A0 : ℝ) ≤ K * ((radical (B0 * C0 * A0) : ℕ) : ℝ) ^ (1 + (1 : ℝ) / 100) := habc
        _ ≤ K₀ * ((20 * δ * D * x * U * V : ℕ) : ℝ) ^ ((101 : ℝ) / 100) := by
          have hexp : (1 : ℝ) + 1 / 100 = 101 / 100 := by norm_num
          rw [hexp]
          refine mul_le_mul hK_le ?_ (by positivity) hK₀_pos.le
          exact Real.rpow_le_rpow (by positivity) hrad (by norm_num)
    · -- `V_signed < 0`: `A0 + C0 = B0`, `Coprime A0 C0`, and `A0 < B0`.
      have hV_eq : (V : ℤ) = -V_signed := Int.ofNat_natAbs_of_nonpos hneg.le
      have hadd_full : U ^ 2 + V = B_full := by
        have : (U : ℤ) ^ 2 + (V : ℤ) = (B_full : ℤ) := by linarith [hident, hV_eq]
        exact_mod_cast this
      have hadd : A0 + C0 = B0 := by
        have hmul : D1 * (A0 + C0) = D1 * B0 := by
          rw [mul_add, Nat.mul_div_cancel' hD1_dvd_U2, Nat.mul_div_cancel' hD1_dvd_V,
            Nat.mul_div_cancel' hD1_dvd_B, hadd_full]
        exact Nat.eq_of_mul_eq_mul_left hD1_pos hmul
      have habc := hK A0 C0 B0 hA0_pos hC0_pos hA0_cop_C0 hadd
      have hrad := hrad_le A0 C0 B0 (by ring)
      have hA_le_B : (A0 : ℝ) ≤ (B0 : ℝ) := by exact_mod_cast (by omega : A0 ≤ B0)
      calc (A0 : ℝ) ≤ (B0 : ℝ) := hA_le_B
        _ ≤ K * ((radical (A0 * C0 * B0) : ℕ) : ℝ) ^ (1 + (1 : ℝ) / 100) := habc
        _ ≤ K₀ * ((20 * δ * D * x * U * V : ℕ) : ℝ) ^ ((101 : ℝ) / 100) := by
          have hexp : (1 : ℝ) + 1 / 100 = 101 / 100 := by norm_num
          rw [hexp]
          refine mul_le_mul hK_le ?_ (by positivity) hK₀_pos.le
          exact Real.rpow_le_rpow (by positivity) hrad (by norm_num)
  -- Step 4: Quantitative golden-ratio bounds on `U, V, D1, D, x`.
  have hphi_pos : (0 : ℝ) < phi := phi_pos
  have hU_lb : phi ^ n ≤ (U : ℝ) := by
    have hLn : phi ^ n / 2 ≤ (lucas n : ℝ) := half_phi_pow_le_lucas n
    have hLm : (0 : ℝ) ≤ (lucas m : ℝ) := by positivity
    have hUcast : (U : ℝ) = 2 * (lucas n : ℝ) + (lucas m : ℝ) := by exact_mod_cast rfl
    linarith
  have hU_ub : (U : ℝ) ≤ 6 * phi ^ n := by
    have hLn := lucas_le_two_phi_pow n
    have hLm := lucas_le_two_phi_pow m
    have hpow_le : phi ^ m ≤ phi ^ n := pow_le_pow_right₀ one_lt_phi.le hmn
    have hUcast : (U : ℝ) = 2 * (lucas n : ℝ) + (lucas m : ℝ) := by exact_mod_cast rfl
    linarith
  have hV_ub : (V : ℝ) ≤ 36 * phi ^ k := by
    have hV_nat : V ≤ 4 * (2 * lucas k + 5) := by
      have h1 : (V : ℤ) ≤ 4 * (2 * (lucas k : ℤ) + 5) := by
        have hpow1 : |(-1 : ℤ) ^ m| = 1 := by
          rw [abs_pow]; simp
        have hpow2 : (-1 : ℤ) ^ k ≤ 1 ∧ -1 ≤ (-1 : ℤ) ^ k := by
          rcases Nat.even_or_odd k with ⟨j, hk⟩ | ⟨j, hk⟩
          · rw [hk, ← two_mul, pow_mul]; norm_num
          · rw [hk, pow_add, pow_mul]; norm_num
        have hLk : (0 : ℤ) ≤ lucas k := by positivity
        have habs : |V_signed| ≤ 4 * (2 * (lucas k : ℤ) + 5) := by
          simp only [V_signed, abs_mul, hpow1, mul_one, show |(4 : ℤ)| = 4 by decide]
          have hinner : |2 * (lucas k : ℤ) + 1 + 4 * (-1 : ℤ) ^ k| ≤ 2 * (lucas k : ℤ) + 5 := by
            rw [abs_le]; constructor <;> linarith
          linarith
        simpa [V] using habs
      exact_mod_cast h1
    have hLk_ub := lucas_le_two_phi_pow k
    have h1_le_phi : (1 : ℝ) ≤ phi ^ k := one_le_pow₀ one_lt_phi.le
    calc (V : ℝ) ≤ 4 * (2 * (lucas k : ℝ) + 5) := by exact_mod_cast hV_nat
      _ ≤ 4 * (2 * (2 * phi ^ k) + 5 * phi ^ k) := by linarith
      _ = 36 * phi ^ k := by ring
  have hD1_ub : (D1 : ℝ) ≤ 36 * phi ^ k := by
    have : (D1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast Nat.le_of_dvd hV_pos hD1_dvd_V
    exact this.trans hV_ub
  have hD_ub : (D : ℝ) ≤ phi ^ k := by
    have hgcd_le : Nat.gcd n m ≤ k := by
      have hdvd : Nat.gcd n m ∣ k := by
        have h1 : Nat.gcd n m ∣ n := Nat.gcd_dvd_left n m
        have h2 : Nat.gcd n m ∣ m := Nat.gcd_dvd_right n m
        exact Nat.dvd_sub h1 h2
      exact Nat.le_of_dvd hk_pos hdvd
    have hD_le_Fk : D ≤ Nat.fib k :=
      (Nat.le_of_dvd (Nat.fib_pos.mpr (Nat.gcd_pos_of_pos_left m (by omega))) hD_dvd_fib).trans
        (Nat.fib_mono hgcd_le)
    exact (by exact_mod_cast hD_le_Fk : (D : ℝ) ≤ (Nat.fib k : ℝ)).trans (fib_le_phi_pow k)
  have hx_ub : (x : ℝ) ≤ Real.sqrt 2 * phi ^ ((n : ℝ) / 2) := by
    have hx2_nat : x ^ 2 ≤ 2 * Nat.fib n := by
      have h1 : x ^ 2 ≤ δ * D * x ^ 2 := by
        have : 1 ≤ δ * D := Nat.mul_pos hδ_pos hD_pos
        nlinarith
      have h2 : Nat.fib m ≤ Nat.fib n := Nat.fib_mono hmn
      omega
    have hx2_real : (x : ℝ) ^ 2 ≤ 2 * phi ^ n := by
      calc (x : ℝ) ^ 2 ≤ 2 * (Nat.fib n : ℝ) := by exact_mod_cast hx2_nat
        _ ≤ 2 * phi ^ n := by linarith [fib_le_phi_pow n]
    have hrhs_sq : (Real.sqrt 2 * phi ^ ((n : ℝ) / 2)) ^ 2 = 2 * phi ^ n := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast (phi ^ ((n : ℝ) / 2)) 2,
        ← Real.rpow_mul phi_pos.le]
      have : ((n : ℝ) / 2) * (2 : ℕ) = (n : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    have hsq_le : (x : ℝ) ^ 2 ≤ (Real.sqrt 2 * phi ^ ((n : ℝ) / 2)) ^ 2 := by
      linarith
    exact le_of_sq_le_sq hsq_le (by positivity)
  -- Step 5: Combine `U^2 = D1 * A0` with the `abc` bound and golden-ratio bounds.
  have hU2_eq : ((U : ℝ) ^ 2) = (D1 : ℝ) * (A0 : ℝ) := by
    have hnat : U ^ 2 = D1 * A0 := (Nat.mul_div_cancel' hD1_dvd_U2).symm
    exact_mod_cast hnat
  have hprod_ub : ((20 * δ * D * x * U * V : ℕ) : ℝ) ≤
      (40 * 36 * Real.sqrt 2 * 6) * phi ^ ((3 : ℝ) / 2 * (n : ℝ) + 2 * (k : ℝ)) := by
    have hδR : (δ : ℝ) ≤ 2 := by exact_mod_cast hδ_le2
    have hcast : ((20 * δ * D * x * U * V : ℕ) : ℝ) =
        20 * (δ : ℝ) * (D : ℝ) * (x : ℝ) * (U : ℝ) * (V : ℝ) := by push_cast; ring
    rw [hcast]
    have hpow_comb : phi ^ (k : ℝ) * phi ^ ((n : ℝ) / 2) * phi ^ (n : ℝ) * phi ^ (k : ℝ) =
        phi ^ ((3 : ℝ) / 2 * (n : ℝ) + 2 * (k : ℝ)) := by
      rw [← Real.rpow_add phi_pos, ← Real.rpow_add phi_pos, ← Real.rpow_add phi_pos]
      congr 1; ring
    have hD' : (D : ℝ) ≤ phi ^ (k : ℝ) := by simpa [Real.rpow_natCast] using hD_ub
    have hU' : (U : ℝ) ≤ 6 * phi ^ (n : ℝ) := by simpa [Real.rpow_natCast] using hU_ub
    have hV' : (V : ℝ) ≤ 36 * phi ^ (k : ℝ) := by simpa [Real.rpow_natCast] using hV_ub
    calc 20 * (δ : ℝ) * (D : ℝ) * (x : ℝ) * (U : ℝ) * (V : ℝ)
        ≤ 20 * 2 * (phi ^ (k : ℝ)) * (Real.sqrt 2 * phi ^ ((n : ℝ) / 2)) *
            (6 * phi ^ (n : ℝ)) * (36 * phi ^ (k : ℝ)) := by
          gcongr
      _ = (40 * 36 * Real.sqrt 2 * 6) *
            (phi ^ (k : ℝ) * phi ^ ((n : ℝ) / 2) * phi ^ (n : ℝ) * phi ^ (k : ℝ)) := by ring
      _ = (40 * 36 * Real.sqrt 2 * 6) * phi ^ ((3 : ℝ) / 2 * (n : ℝ) + 2 * (k : ℝ)) := by
          rw [hpow_comb]
  have hmain_rpow : phi ^ (2 * (n : ℝ)) ≤
      C₀ * phi ^ ((k : ℝ) + ((101 : ℝ) / 100) * ((3 : ℝ) / 2 * (n : ℝ) + 2 * (k : ℝ))) := by
    have hU2_lb : phi ^ (2 * (n : ℝ)) ≤ (U : ℝ) ^ 2 := by
      have : phi ^ (2 * (n : ℝ)) = (phi ^ n) ^ 2 := by
        rw [← Real.rpow_natCast (phi ^ n) 2, ← Real.rpow_natCast phi n, ← Real.rpow_mul phi_pos.le]
        congr 1; push_cast; ring
      rw [this]
      exact pow_le_pow_left₀ (by positivity) hU_lb 2
    have hD1' : (D1 : ℝ) ≤ 36 * phi ^ (k : ℝ) := by simpa [Real.rpow_natCast] using hD1_ub
    have hrpow_prod : (((40 * 36 * Real.sqrt 2 * 6) *
        phi ^ ((3 : ℝ) / 2 * (n : ℝ) + 2 * (k : ℝ))) ^ ((101 : ℝ) / 100)) =
        (40 * 36 * Real.sqrt 2 * 6) ^ ((101 : ℝ) / 100) *
        phi ^ (((101 : ℝ) / 100) * ((3 : ℝ) / 2 * (n : ℝ) + 2 * (k : ℝ))) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul phi_pos.le]
      congr 2; ring
    calc phi ^ (2 * (n : ℝ)) ≤ (U : ℝ) ^ 2 := hU2_lb
      _ = (D1 : ℝ) * (A0 : ℝ) := hU2_eq
      _ ≤ (36 * phi ^ (k : ℝ)) * (K₀ * ((20 * δ * D * x * U * V : ℕ) : ℝ) ^ ((101 : ℝ) / 100)) :=
          mul_le_mul hD1' hU2_abc (by positivity) (by positivity)
      _ ≤ (36 * phi ^ (k : ℝ)) * (K₀ * ((40 * 36 * Real.sqrt 2 * 6) *
            phi ^ ((3 : ℝ) / 2 * (n : ℝ) + 2 * (k : ℝ))) ^ ((101 : ℝ) / 100)) := by
          gcongr
      _ = C₀ * (phi ^ (k : ℝ) * phi ^ (((101 : ℝ) / 100) * ((3 : ℝ) / 2 * (n : ℝ) + 2 * (k : ℝ)))) := by
          rw [hrpow_prod]; simp only [C₀]; ring
      _ = C₀ * phi ^ ((k : ℝ) + ((101 : ℝ) / 100) * ((3 : ℝ) / 2 * (n : ℝ) + 2 * (k : ℝ))) := by
          rw [← Real.rpow_add phi_pos]
  -- Step 6: Exponent comparison: `2n - (k + 1.01 * (1.5 n + 2 k)) = 0.485 n - 3.02 k ≥ 0.032 n`.
  have hk_lt : (k : ℝ) < (3 / 20 : ℝ) * (n : ℝ) := by
    have : (20 : ℝ) * (k : ℝ) < 3 * (n : ℝ) := by exact_mod_cast hgap
    linarith
  have hexp_gap : (k : ℝ) + ((101 : ℝ) / 100) * ((3 : ℝ) / 2 * (n : ℝ) + 2 * (k : ℝ)) +
      (4 / 125 : ℝ) * (n : ℝ) ≤ 2 * (n : ℝ) := by
    linarith
  have hphi_bound : phi ^ ((4 / 125 : ℝ) * (n : ℝ)) ≤ C₀ := by
    have h1 : phi ^ ((k : ℝ) + ((101 : ℝ) / 100) * ((3 : ℝ) / 2 * (n : ℝ) + 2 * (k : ℝ))) *
        phi ^ ((4 / 125 : ℝ) * (n : ℝ)) ≤
        C₀ * phi ^ ((k : ℝ) + ((101 : ℝ) / 100) * ((3 : ℝ) / 2 * (n : ℝ) + 2 * (k : ℝ))) := by
      rw [← Real.rpow_add phi_pos]
      exact (Real.rpow_le_rpow_of_exponent_le one_lt_phi.le hexp_gap).trans hmain_rpow
    have hpos : 0 < phi ^ ((k : ℝ) + ((101 : ℝ) / 100) * ((3 : ℝ) / 2 * (n : ℝ) + 2 * (k : ℝ))) :=
      Real.rpow_pos_of_pos phi_pos _
    nlinarith
  -- Take logarithms to conclude `n < N₀`.
  have hlog_le : (4 / 125 : ℝ) * (n : ℝ) * Real.log phi ≤ Real.log C₀ := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos phi_pos _) hphi_bound
    rwa [Real.log_rpow phi_pos] at h
  have hn_real : (n : ℝ) ≤ Real.log C₀ / ((4 / 125 : ℝ) * Real.log phi) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hn_lt_real : (n : ℝ) < (N₀ : ℝ) := lt_of_le_of_lt hn_real hN₀
  exact_mod_cast hn_lt_real

/-- Combined finiteness theorem: combining our fully proved `Theorem 1 (T_cond)` (`k < 0.15 n`)
with the unconditional `Theorem 2 (T_uncond)` (`k ≥ 0.15 n`) of Bérczes–Hajdu–Luca–Pink–Szalay
(`arXiv:2612.04719v1`) yields finiteness of all isosceles Fibonacci Heron triangles `(F_m, F_n, F_n)`. -/
theorem finite_all_isosceles_fibonacci_heron
    (hAbc : AbcStatement)
    (hUncond : {(m, n) : ℕ × ℕ | IsIsoscelesFibonacciHeron m n ∧ 3 * n ≤ 20 * (n - m)}.Finite) :
    {(m, n) : ℕ × ℕ | IsIsoscelesFibonacciHeron m n}.Finite := by
  have hsmall := theorem_1_finite_small_gap hAbc
  refine (hsmall.union hUncond).subset ?_
  rintro ⟨m, n⟩ hH
  by_cases hgap : 20 * (n - m) < 3 * n
  · exact Or.inl ⟨hH, hgap⟩
  · exact Or.inr ⟨hH, by omega⟩

end FibonacciHeron
end
