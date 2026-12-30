module

public import FibonacciHeron.Upstream
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Fibonacci–Lucas Identities, Growth Bounds, and Lemma 1 (`n/3`) (`C10B`)

Purely elementary integer identities and golden-ratio bounds for `Nat.fib` and the Lucas
sequence `lucas`, plus a complete proof of Lemma 1 (`lem:n/3`, `m ≥ (n + 5) / 2`) of
Bérczes–Hajdu–Luca–Pink–Szalay (`arXiv:2612.04719v1`):

1. `lucas_sq_sub_five_fib_sq`: `L_n^2 - 5 F_n^2 = 4 (-1)^n`.
2. `lucas_mul_sub_five_fib_mul`: `L_n L_m - 5 F_n F_m = 2 (-1)^m L_{n-m}` for `m ≤ n`.
3. `U_sq_sub_five_sq`: `(2 L_n + L_m)^2 - 5 (2 F_n + F_m)^2 = 4 (-1)^m (2 L_{n-m} + 1 + 4 (-1)^{n-m})`.
4. `golden_bounds`: explicit lower/upper bounds on `F_n` and `L_n` in terms of `φ = (1 + √5) / 2`.
5. `lemma_n_over_3`: any isosceles Fibonacci Heron triangle `(F_m, F_n, F_n)` with `m < n`
   satisfies `2 * m ≥ n + 5` (i.e. `m ≥ (n + 5) / 2`) and `2 ∣ Nat.fib m`.
-/


@[expose] public section

namespace FibonacciHeron

/-- The Lucas sequence `L_0 = 2, L_1 = 1, L_{n+2} = L_{n+1} + L_n`. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

@[simp] lemma lucas_zero : lucas 0 = 2 := rfl
@[simp] lemma lucas_one : lucas 1 = 1 := rfl
@[simp] lemma lucas_add_two (n : ℕ) : lucas (n + 2) = lucas (n + 1) + lucas n := rfl

lemma lucas_pos (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih0 ih1 => simp [lucas_add_two]; omega

lemma lucas_ge_three {k : ℕ} (hk : 2 ≤ k) : 3 ≤ lucas k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  induction k' with
  | zero => decide
  | succ m ih =>
    have : 2 + (m + 1) = (m + 1) + 2 := by omega
    rw [this, lucas_add_two]
    have h1 := lucas_pos (m + 1)
    have h2 : 3 ≤ lucas (m + 1 + 1) := by
      simpa [show m + 1 + 1 = 2 + m by omega] using ih
    omega

/-- `L_n = F_{n+1} + F_{n-1}` (expressed as `L_{n+1} = F_{n+2} + F_n`). -/
lemma lucas_succ_eq_fib_add (n : ℕ) : lucas (n + 1) = Nat.fib (n + 2) + Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih0 ih1 =>
    rw [lucas_add_two, ih1, ih0]
    have hf1 : Nat.fib (n + 4) = Nat.fib (n + 3) + Nat.fib (n + 2) := by
      have h := Nat.fib_add_two (n := n + 2)
      rw [show n + 2 + 2 = n + 4 by omega, show n + 2 + 1 = n + 3 by omega] at h
      omega
    have hf2 : Nat.fib (n + 2) = Nat.fib (n + 1) + Nat.fib n := by
      rw [Nat.fib_add_two]; omega
    rw [show n + 2 + 2 = n + 4 by omega, show n + 1 + 2 = n + 3 by omega]
    omega

/-- `2 F_{n+1} = L_n + F_n` and `2 L_{n+1} = 5 F_n + L_n` (paired step identities in `ℤ`). -/
lemma fib_lucas_step (n : ℕ) :
    (2 * (Nat.fib (n + 1) : ℤ) = (lucas n : ℤ) + (Nat.fib n : ℤ)) ∧
    (2 * (lucas (n + 1) : ℤ) = 5 * (Nat.fib n : ℤ) + (lucas n : ℤ)) := by
  induction n with
  | zero => decide
  | succ m ih =>
    rcases ih with ⟨hF, hL⟩
    have hF2 : (Nat.fib (m + 2) : ℤ) = (Nat.fib (m + 1) : ℤ) + (Nat.fib m : ℤ) := by
      have : Nat.fib (m + 2) = Nat.fib (m + 1) + Nat.fib m := by rw [Nat.fib_add_two]; omega
      exact_mod_cast this
    have hL2 : (lucas (m + 2) : ℤ) = (lucas (m + 1) : ℤ) + (lucas m : ℤ) := by
      exact_mod_cast lucas_add_two m
    constructor <;> linarith

/-- Classical Fibonacci–Lucas norm identity: `L_n^2 - 5 F_n^2 = 4 (-1)^n`. -/
theorem lucas_sq_sub_five_fib_sq (n : ℕ) :
    (lucas n : ℤ) ^ 2 - 5 * (Nat.fib n : ℤ) ^ 2 = 4 * (-1 : ℤ) ^ n := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    obtain ⟨hF, hL⟩ := fib_lucas_step m
    have h4 : 4 * ((lucas (m + 1) : ℤ) ^ 2 - 5 * (Nat.fib (m + 1) : ℤ) ^ 2) =
        -4 * ((lucas m : ℤ) ^ 2 - 5 * (Nat.fib m : ℤ) ^ 2) := by
      have h1 : (2 * (lucas (m + 1) : ℤ)) ^ 2 - 5 * (2 * (Nat.fib (m + 1) : ℤ)) ^ 2 =
          (5 * (Nat.fib m : ℤ) + (lucas m : ℤ)) ^ 2 - 5 * ((lucas m : ℤ) + (Nat.fib m : ℤ)) ^ 2 := by
        rw [hF, hL]
      linarith
    rw [ih] at h4
    rw [pow_succ (-1 : ℤ) m]
    linarith

/-- Subtraction identity: `L_{m+k} L_m - 5 F_{m+k} F_m = 2 (-1)^m L_k` (proved by induction on `m`). -/
theorem lucas_mul_sub_five_fib_mul (k m : ℕ) :
    (lucas (m + k) : ℤ) * (lucas m : ℤ) - 5 * (Nat.fib (m + k) : ℤ) * (Nat.fib m : ℤ) =
      2 * (-1 : ℤ) ^ m * (lucas k : ℤ) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    obtain ⟨hFm, hLm⟩ := fib_lucas_step m
    obtain ⟨hFmk, hLmk⟩ := fib_lucas_step (m + k)
    have hadd : m + 1 + k = m + k + 1 := by omega
    rw [hadd]
    have h4 : 4 * ((lucas (m + k + 1) : ℤ) * (lucas (m + 1) : ℤ) -
          5 * (Nat.fib (m + k + 1) : ℤ) * (Nat.fib (m + 1) : ℤ)) =
        -4 * ((lucas (m + k) : ℤ) * (lucas m : ℤ) -
          5 * (Nat.fib (m + k) : ℤ) * (Nat.fib m : ℤ)) := by
      have h1 : (2 * (lucas (m + k + 1) : ℤ)) * (2 * (lucas (m + 1) : ℤ)) -
          5 * (2 * (Nat.fib (m + k + 1) : ℤ)) * (2 * (Nat.fib (m + 1) : ℤ)) =
          (5 * (Nat.fib (m + k) : ℤ) + (lucas (m + k) : ℤ)) * (5 * (Nat.fib m : ℤ) + (lucas m : ℤ)) -
          5 * ((lucas (m + k) : ℤ) + (Nat.fib (m + k) : ℤ)) * ((lucas m : ℤ) + (Nat.fib m : ℤ)) := by
        rw [hFm, hLm, hFmk, hLmk]
      linarith
    rw [ih] at h4
    rw [pow_succ (-1 : ℤ) m]
    linarith

/-- Key Diophantine identity of Bérczes–Hajdu–Luca–Pink–Szalay (`arXiv:2612.04719v1`, Section 2):
with `U = 2 L_n + L_m` and `V = 4 (-1)^m (2 L_{n-m} + 1 + 4 (-1)^{n-m})`, we have
`U^2 - 5 (2 F_n + F_m)^2 = V` for all `m ≤ n`. -/
theorem U_sq_sub_five_sq {m n : ℕ} (hmn : m ≤ n) :
    (2 * (lucas n : ℤ) + (lucas m : ℤ)) ^ 2 - 5 * (2 * (Nat.fib n : ℤ) + (Nat.fib m : ℤ)) ^ 2 =
      4 * (-1 : ℤ) ^ m * (2 * (lucas (n - m) : ℤ) + 1 + 4 * (-1 : ℤ) ^ (n - m)) := by
  set k := n - m
  have hn : n = m + k := by omega
  rw [hn]
  have h1 := lucas_sq_sub_five_fib_sq (m + k)
  have h2 := lucas_sq_sub_five_fib_sq m
  have h3 := lucas_mul_sub_five_fib_mul k m
  have hpow : (-1 : ℤ) ^ (m + k) = (-1 : ℤ) ^ m * (-1 : ℤ) ^ k := pow_add (-1 : ℤ) m k
  rw [hpow] at h1
  linear_combination 4 * h1 + 4 * h3 + h2

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma one_lt_phi : (1 : ℝ) < phi := by
  unfold phi
  have h : (1 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

lemma phi_pos : (0 : ℝ) < phi := by linarith [one_lt_phi]

lemma phi_lt_two : phi < 2 := by
  unfold phi
  have h : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Upper bound `F_n ≤ φ^n` for all `n : ℕ`. -/
theorem fib_le_phi_pow (n : ℕ) : (Nat.fib n : ℝ) ≤ phi ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp; linarith [one_lt_phi]
  | more n ih0 ih1 =>
    have hf : (Nat.fib (n + 2) : ℝ) = (Nat.fib (n + 1) : ℝ) + (Nat.fib n : ℝ) := by
      have : Nat.fib (n + 2) = Nat.fib (n + 1) + Nat.fib n := by rw [Nat.fib_add_two]; omega
      exact_mod_cast this
    rw [hf, pow_add, phi_sq]
    have hpow : phi ^ n * (phi + 1) = phi ^ (n + 1) + phi ^ n := by rw [pow_succ]; ring
    linarith

/-- Upper bound `L_n ≤ 2 * φ^n` for all `n : ℕ`. -/
theorem lucas_le_two_phi_pow (n : ℕ) : (lucas n : ℝ) ≤ 2 * phi ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp; linarith [one_lt_phi]
  | more n ih0 ih1 =>
    have hl : (lucas (n + 2) : ℝ) = (lucas (n + 1) : ℝ) + (lucas n : ℝ) := by
      exact_mod_cast lucas_add_two n
    rw [hl, pow_add, phi_sq]
    have hpow : 2 * (phi ^ n * (phi + 1)) = 2 * phi ^ (n + 1) + 2 * phi ^ n := by
      rw [pow_succ]; ring
    linarith

/-- Lower bound `φ^n / 2 ≤ L_n` for all `n : ℕ`. -/
theorem half_phi_pow_le_lucas (n : ℕ) : phi ^ n / 2 ≤ (lucas n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => simp; linarith [phi_lt_two]
  | more n ih0 ih1 =>
    have hl : (lucas (n + 2) : ℝ) = (lucas (n + 1) : ℝ) + (lucas n : ℝ) := by
      exact_mod_cast lucas_add_two n
    rw [hl, pow_add, phi_sq]
    have hpow : phi ^ n * (phi + 1) / 2 = phi ^ (n + 1) / 2 + phi ^ n / 2 := by
      rw [pow_succ]; ring
    linarith

/-- Every isosceles Fibonacci Heron triangle `(F_m, F_n, F_n)` (`m < n`) has `F_m` even and
an integer altitude `h > 0` satisfying `h^2 + (F_m / 2)^2 = F_n^2`. -/
theorem isosceles_heron_pythagorean {m n : ℕ} (hH : IsIsoscelesFibonacciHeron m n) :
    2 ∣ Nat.fib m ∧ ∃ h : ℕ, 0 < h ∧ h ^ 2 + (Nat.fib m / 2) ^ 2 = Nat.fib n ^ 2 := by
  rcases hH with ⟨hmn, hFm_pos, hFn_pos, _, htri1, _, htri3, A, hA_pos, hheron⟩
  -- Simplify Heron's formula for `(F_m, F_n, F_n)`: `16 A^2 = F_m^2 * (4 F_n^2 - F_m^2)`.
  have hlt : Nat.fib m < 2 * Nat.fib n := by omega
  have hsimp : (Nat.fib m + Nat.fib n + Nat.fib n) *
      (Nat.fib m + Nat.fib n - Nat.fib n) *
      (Nat.fib m + Nat.fib n - Nat.fib n) *
      (Nat.fib n + Nat.fib n - Nat.fib m) =
      Nat.fib m ^ 2 * ((2 * Nat.fib n) ^ 2 - Nat.fib m ^ 2) := by
    have h1 : Nat.fib m + Nat.fib n - Nat.fib n = Nat.fib m := by omega
    have h2 : Nat.fib m + Nat.fib n + Nat.fib n = 2 * Nat.fib n + Nat.fib m := by omega
    have h3 : Nat.fib n + Nat.fib n - Nat.fib m = 2 * Nat.fib n - Nat.fib m := by omega
    rw [h1, h2, h3]
    zify [hlt.le, (Nat.pow_le_pow_left hlt.le 2)]
    ring
  rw [hsimp] at hheron
  -- Hence `F_m^2 ∣ (4 A)^2`, so `F_m ∣ 4 A`.
  have hdvd_sq : Nat.fib m ^ 2 ∣ (4 * A) ^ 2 := by
    refine ⟨(2 * Nat.fib n) ^ 2 - Nat.fib m ^ 2, ?_⟩
    linarith
  have hdvd : Nat.fib m ∣ 4 * A := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdvd_sq
  obtain ⟨H, hH_eq⟩ := hdvd
  have hH_sq : H ^ 2 + Nat.fib m ^ 2 = (2 * Nat.fib n) ^ 2 := by
    have hmul : Nat.fib m ^ 2 * H ^ 2 = Nat.fib m ^ 2 * ((2 * Nat.fib n) ^ 2 - Nat.fib m ^ 2) := by
      have : (4 * A) ^ 2 = Nat.fib m ^ 2 * H ^ 2 := by rw [hH_eq]; ring
      linarith
    have hFm2_pos : 0 < Nat.fib m ^ 2 := pow_pos hFm_pos 2
    have hsub := Nat.eq_of_mul_eq_mul_left hFm2_pos hmul
    have hle : Nat.fib m ^ 2 ≤ (2 * Nat.fib n) ^ 2 := Nat.pow_le_pow_left hlt.le 2
    omega
  -- Mod 4 obstruction: `F_m` cannot be odd, otherwise `H^2 ≡ 3 (mod 4)`.
  have hFm_even : 2 ∣ Nat.fib m := by
    by_contra hodd
    have hm1 : Nat.fib m % 2 = 1 := by omega
    have hmod4 : (H ^ 2 + Nat.fib m ^ 2) % 4 = ((2 * Nat.fib n) ^ 2) % 4 := by rw [hH_sq]
    have hR : ((2 * Nat.fib n) ^ 2) % 4 = 0 := by
      have : (2 * Nat.fib n) ^ 2 = 4 * Nat.fib n ^ 2 := by ring
      omega
    have hFm_sq_mod : (Nat.fib m ^ 2) % 4 = 1 := by
      have : Nat.fib m = 2 * (Nat.fib m / 2) + 1 := by omega
      rw [this]
      have : (2 * (Nat.fib m / 2) + 1) ^ 2 = 4 * ((Nat.fib m / 2) ^ 2 + Nat.fib m / 2) + 1 := by ring
      omega
    have hH_sq_mod : H ^ 2 % 4 = 0 ∨ H ^ 2 % 4 = 1 := by
      rcases Nat.even_or_odd H with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left; have h4k : (k + k) ^ 2 = 4 * k ^ 2 := by ring
        rw [h4k]; omega
      · right; have h4k : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
        rw [h4k]; omega
    omega
  -- Since `2 ∣ F_m`, `2 ∣ H` as well, giving `h = H / 2`.
  obtain ⟨b0, hb0⟩ := hFm_even
  have hH_even : 2 ∣ H := by
    have h4 : 2 ∣ H ^ 2 := by
      have : H ^ 2 = 4 * (Nat.fib n ^ 2 - b0 ^ 2) := by
        have hle : b0 ^ 2 ≤ Nat.fib n ^ 2 := by nlinarith
        zify [hle] at hH_sq ⊢
        rw [hb0] at hH_sq
        push_cast at hH_sq
        linarith
      omega
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h4
  obtain ⟨h, hh⟩ := hH_even
  have hpyth : h ^ 2 + (Nat.fib m / 2) ^ 2 = Nat.fib n ^ 2 := by
    have hb0' : Nat.fib m / 2 = b0 := by omega
    rw [hb0']
    rw [hb0, hh] at hH_sq
    nlinarith
  have hh_pos : 0 < h := by
    by_contra h0
    have hheq : h = 0 := by omega
    have hH0 : H = 0 := by omega
    have : 4 * A = 0 := by rw [hH_eq, hH0, mul_zero]
    omega
  exact ⟨⟨b0, hb0⟩, h, hh_pos, hpyth⟩

/-- Pure-`ℕ` Fibonacci identity used in Lemma 1 (`n/3`):
for every `m ≥ 4`, `F_m^2 + 4 < 8 * F_{2m - 4}`. -/
private lemma fib_sq_add_four_lt_eight_fib {m : ℕ} (hm : 4 ≤ m) :
    Nat.fib m ^ 2 + 4 < 8 * Nat.fib (2 * m - 4) := by
  set t := m - 3
  have hm_eq : m = t + 3 := by omega
  have ht_pos : 1 ≤ t := by omega
  have h2m : 2 * m - 4 = (t + 1) + (t + 1) := by omega
  rw [h2m, hm_eq]
  -- Use `Nat.fib_add`: `F_{t + (t + 1) + 1} = F_t * F_{t+1} + F_{t+1} * F_{t+2}`.
  have hadd : Nat.fib ((t + 1) + (t + 1)) =
      Nat.fib t * Nat.fib (t + 1) + Nat.fib (t + 1) * Nat.fib (t + 2) := by
    have h := Nat.fib_add t (t + 1)
    rw [show t + (t + 1) + 1 = (t + 1) + (t + 1) by omega] at h
    exact h
  have hf2 : Nat.fib (t + 2) = Nat.fib (t + 1) + Nat.fib t := by rw [Nat.fib_add_two]; omega
  have hf3 : Nat.fib (t + 3) = Nat.fib (t + 2) + Nat.fib (t + 1) := by
    have h := Nat.fib_add_two (n := t + 1)
    rw [show t + 1 + 2 = t + 3 by omega, show t + 1 + 1 = t + 2 by omega] at h
    omega
  have hFt : 1 ≤ Nat.fib t := Nat.fib_pos.mpr ht_pos
  have hFt1 : Nat.fib t ≤ Nat.fib (t + 1) := Nat.fib_mono (by omega)
  nlinarith

/-- **Lemma 1 (`lem:n/3`, `arXiv:2612.04719v1`)**:
Every isosceles Fibonacci Heron triangle `(F_m, F_n, F_n)` (`m < n`) satisfies `2 * m ≥ n + 5`
(equivalently `m ≥ (n + 5) / 2`). -/
theorem lemma_n_over_3 {m n : ℕ} (hH : IsIsoscelesFibonacciHeron m n) :
    n + 5 ≤ 2 * m := by
  obtain ⟨hFm_even, h, hh_pos, hpyth⟩ := isosceles_heron_pythagorean hH
  have hmn : m < n := hH.1
  -- Since `2 ∣ F_m` and `F_m > 0`, we must have `m ≥ 3`.
  have hm3 : 3 ≤ m := by
    by_contra hm_lt
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · have := hH.2.1; simp at this
    · norm_num at hFm_even
    · norm_num at hFm_even
  -- Since `F_m > 0` and `2 ∣ F_m`, `F_m / 2 ≥ 1`, so `h < F_n`, hence `h ≤ F_n - 1`.
  have hFm_pos : 0 < Nat.fib m := hH.2.1
  have hb0_pos : 0 < Nat.fib m / 2 := by
    obtain ⟨b0, hb0⟩ := hFm_even
    omega
  have h_lt : h < Nat.fib n := by nlinarith
  have h_le : h + 1 ≤ Nat.fib n := h_lt
  -- From `h^2 + (F_m / 2)^2 = F_n^2` and `h ≤ F_n - 1`, deduce `8 F_n ≤ F_m^2 + 4`.
  have hineq : 8 * Nat.fib n ≤ Nat.fib m ^ 2 + 4 := by
    obtain ⟨b0, hb0⟩ := hFm_even
    have hb0' : Nat.fib m / 2 = b0 := by omega
    rw [hb0'] at hpyth
    rw [hb0]
    nlinarith
  -- If `2 * m ≤ n + 4`, we get a contradiction!
  by_contra hbad
  have hle : 2 * m ≤ n + 4 := by omega
  by_cases hm3eq : m = 3
  · subst hm3eq
    have hn4 : 4 ≤ n := by omega
    have hFn3 : 3 ≤ Nat.fib n := by
      calc 3 = Nat.fib 4 := by decide
        _ ≤ Nat.fib n := Nat.fib_mono hn4
    have : Nat.fib 3 = 2 := by decide
    rw [this] at hineq
    omega
  · have hm4 : 4 ≤ m := by omega
    have hbound := fib_sq_add_four_lt_eight_fib hm4
    have hmono : Nat.fib (2 * m - 4) ≤ Nat.fib n := Nat.fib_mono (by omega)
    omega

end FibonacciHeron
end
