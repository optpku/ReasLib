module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter

namespace Real

/-- The two odd quarter-turn cosine increments are expressed by sine and cosine. -/
private lemma cos_quarter_turn_increments (θ : ℝ) :
    (Real.cos (θ + Real.pi / 2) - Real.cos θ = -(Real.sin θ + Real.cos θ)) ∧
      (Real.cos (θ + 3 * Real.pi / 2) - Real.cos θ = Real.sin θ - Real.cos θ) := by
  constructor
  · calc
      Real.cos (θ + Real.pi / 2) - Real.cos θ = -Real.sin θ - Real.cos θ := by
        rw [Real.cos_add_pi_div_two]
      _ = -(Real.sin θ + Real.cos θ) := by ring_nf
  · have hcos : Real.cos (θ + 3 * Real.pi / 2) = Real.sin θ := by
      calc
        Real.cos (θ + 3 * Real.pi / 2) = Real.cos ((θ + Real.pi) + Real.pi / 2) := by ring_nf
        _ = -Real.sin (θ + Real.pi) := by
              simpa using Real.cos_add_pi_div_two (θ + Real.pi)
        _ = Real.sin θ := by simp [Real.sin_add_pi]
    calc
      Real.cos (θ + 3 * Real.pi / 2) - Real.cos θ = Real.sin θ - Real.cos θ := by
        rw [hcos]

/-- At every real phase, one of the shifts by π/2 or 3π/2 changes cosine by at least one in absolute value. -/
lemma exists_quarter_turn_cos_sub_ge_one (θ : ℝ) :
    ∃ j ∈ ({1, 3} : Set ℕ),
      1 ≤ |Real.cos (θ + (j : ℝ) * Real.pi / 2) - Real.cos θ| := by
  rcases cos_quarter_turn_increments θ with ⟨hquarter, hthreeQuarter⟩
  let u : ℝ := |Real.sin θ + Real.cos θ|
  let v : ℝ := |Real.sin θ - Real.cos θ|
  have hsum : u ^ 2 + v ^ 2 = 2 := by
    have hu_sq : u ^ 2 = (Real.sin θ + Real.cos θ) ^ 2 := by
      simp [u, sq_abs]
    have hv_sq : v ^ 2 = (Real.sin θ - Real.cos θ) ^ 2 := by
      simp [v, sq_abs]
    rw [hu_sq, hv_sq]
    ring_nf
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hmax : 1 ≤ max u v := by
    by_contra h
    have hlt : max u v < 1 := lt_of_not_ge h
    have hu_lt : u < 1 := lt_of_le_of_lt (le_max_left u v) hlt
    have hv_lt : v < 1 := lt_of_le_of_lt (le_max_right u v) hlt
    have hu_sq_lt : u ^ 2 < 1 := by
      have hu_nonneg : 0 ≤ u := by
        simp [u]
      nlinarith
    have hv_sq_lt : v ^ 2 < 1 := by
      have hv_nonneg : 0 ≤ v := by
        simp [v]
      nlinarith
    have hsum_lt : u ^ 2 + v ^ 2 < 2 := by
      nlinarith
    linarith
  by_cases huv : u ≤ v
  · have hv_ge : 1 ≤ v := by
      calc
        1 ≤ max u v := hmax
        _ = v := max_eq_right huv
    refine ⟨3, by simp, ?_⟩
    have hrewrite :
        |Real.cos (θ + (3 : ℝ) * Real.pi / 2) - Real.cos θ| = v := by
      calc
        |Real.cos (θ + (3 : ℝ) * Real.pi / 2) - Real.cos θ|
            = |Real.cos (θ + 3 * Real.pi / 2) - Real.cos θ| := by ring_nf
        _ = |Real.sin θ - Real.cos θ| := by rw [hthreeQuarter]
        _ = v := by simp [v]
    simpa [hrewrite] using hv_ge
  · have hvu : v ≤ u := le_of_not_ge huv
    have hu_ge : 1 ≤ u := by
      calc
        1 ≤ max u v := hmax
        _ = u := max_eq_left hvu
    refine ⟨1, by simp, ?_⟩
    have hrewrite :
        |Real.cos (θ + Real.pi / 2) - Real.cos θ| = u := by
      calc
        |Real.cos (θ + Real.pi / 2) - Real.cos θ| = |-Real.sin θ - Real.cos θ| := by
          rw [Real.cos_add_pi_div_two]
        _ = |-(Real.sin θ + Real.cos θ)| := by ring_nf
        _ = |Real.sin θ + Real.cos θ| := by simpa using abs_neg (Real.sin θ + Real.cos θ)
        _ = u := by simp [u]
    have hu_goal : 1 ≤ |Real.cos (θ + Real.pi / 2) - Real.cos θ| := by
      simpa [hrewrite] using hu_ge
    simpa using hu_goal

/-- Every positive zero of real sine is at least π. -/
lemma pi_le_of_pos_of_sin_eq_zero
    (t : ℝ) (ht_pos : 0 < t) (ht_sin : Real.sin t = 0) :
    Real.pi ≤ t := by
  rcases (Real.sin_eq_zero_iff.mp ht_sin) with ⟨n, hn⟩
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by
    have hmul_pos : 0 < (n : ℝ) * Real.pi := by
      simpa [hn] using ht_pos
    exact (mul_pos_iff_of_pos_right Real.pi_pos).mp hmul_pos
  have hn_pos_int : (0 : ℤ) < n := Int.cast_pos.mp hn_pos_real
  have hn_ge_one : (1 : ℤ) ≤ n := Int.add_one_le_iff.mpr hn_pos_int
  have hn_ge_one_real : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn_ge_one
  have hmul_le : Real.pi ≤ (n : ℝ) * Real.pi := by
    calc
      Real.pi = (1 : ℝ) * Real.pi := by ring
      _ ≤ (n : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_right hn_ge_one_real (le_of_lt Real.pi_pos)
  calc
    Real.pi ≤ (n : ℝ) * Real.pi := hmul_le
    _ = t := hn

/-- The infimum of the positive real zeros of sine is π. -/
lemma sInf_pos_sin_zero_eq_pi :
    sInf {t : ℝ | t ∈ Set.Ioi (0 : ℝ) ∧ Real.sin t = 0} = Real.pi := by
  let S : Set ℝ := {t : ℝ | t ∈ Set.Ioi (0 : ℝ) ∧ Real.sin t = 0}
  have hS_nonempty : Set.Nonempty S := by
    refine ⟨Real.pi, ?_⟩
    exact ⟨Real.pi_pos, Real.sin_pi⟩
  have hS_bddBelow : BddBelow S := by
    refine ⟨0, ?_⟩
    intro t ht
    exact le_of_lt ht.1
  have hpi_mem : Real.pi ∈ S := by
    exact ⟨Real.pi_pos, Real.sin_pi⟩
  have hsInf_le_pi : sInf S ≤ Real.pi := csInf_le hS_bddBelow hpi_mem
  have hpi_le_sInf : Real.pi ≤ sInf S := by
    refine le_csInf hS_nonempty ?_
    intro t ht
    exact pi_le_of_pos_of_sin_eq_zero t ht.1 ht.2
  have hsInf_eq_pi : sInf S = Real.pi := le_antisymm hsInf_le_pi hpi_le_sInf
  simpa [S] using hsInf_eq_pi

/-- The affine sequence `n ↦ 2n + c` diverges to `∞`. -/
private lemma tendsto_linear_shift_atTop (c : ℝ) :
    Tendsto (fun n : ℕ => (2 : ℝ) * (n : ℝ) + c) atTop atTop := by
  refine Filter.tendsto_atTop.2 ?_
  intro B
  obtain ⟨N, hN⟩ := exists_nat_ge ((B - c) / 2)
  refine Filter.eventually_atTop.2 ?_
  refine ⟨N, ?_⟩
  intro n hn
  have hNreal : (B - c) / 2 ≤ (n : ℝ) := by
    have hN' : (B - c) / 2 ≤ (N : ℝ) := by exact_mod_cast hN
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact hN'.trans hn'
  have hmul : B - c ≤ (2 : ℝ) * (n : ℝ) := by
    have :=
        mul_le_mul_of_nonneg_left hNreal (by norm_num : (0 : ℝ) ≤ (2 : ℝ))
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
  have : B ≤ (2 : ℝ) * (n : ℝ) + c := by
    have := add_le_add_right hmul c
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  simpa using this

/-- Exact value of `sin (π (2n + 1/2))`. -/
private lemma sin_pi_two_n_add_half (n : ℕ) :
    Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 1 / 2)) = 1 := by
  have hcos_even : Real.cos (Real.pi * ((2 : ℝ) * (n : ℝ))) = 1 := by
    have h := Real.cos_nat_mul_pi (2 * n)
    have hpow' : ((-1 : ℝ) ^ 2) ^ n = 1 := by simp [pow_two]
    have hpow := (pow_mul (-1 : ℝ) 2 n).trans hpow'
    simpa [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc, hpow] using h
  have hsin_add :
      Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ)) + Real.pi / 2) =
        Real.cos (Real.pi * ((2 : ℝ) * (n : ℝ))) := by
    have := Real.sin_add (Real.pi * ((2 : ℝ) * (n : ℝ))) (Real.pi / 2)
    simpa [Real.sin_pi_div_two, Real.cos_pi_div_two, add_comm, add_left_comm,
      add_assoc, mul_comm, mul_left_comm, mul_assoc, zero_mul, zero_add,
      one_mul] using this
  have hpi : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by
    simp [div_eq_mul_inv]
  have harg :
      Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 1 / 2)) =
        Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ)) + Real.pi / 2) := by
    have harg_eq :
        Real.pi * ((2 : ℝ) * (n : ℝ) + 1 / 2) =
          Real.pi * ((2 : ℝ) * (n : ℝ)) + Real.pi / 2 := by
      simpa [hpi] using
        (mul_add Real.pi ((2 : ℝ) * (n : ℝ)) (1 / 2))
    exact congrArg Real.sin harg_eq
  calc
    Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 1 / 2))
        = Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ)) + Real.pi / 2) := harg
    _ = Real.cos (Real.pi * ((2 : ℝ) * (n : ℝ))) := hsin_add
    _ = 1 := hcos_even

/-- Exact value of `sin (π (2n + 3/2))`. -/
private lemma sin_pi_two_n_add_three_halves (n : ℕ) :
    Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 3 / 2)) = -1 := by
  have hcos_int : Real.cos (Real.pi * ((2 : ℝ) * (n : ℝ) + 1)) = -1 := by
    have h := Real.cos_nat_mul_pi (2 * n + 1)
    have hpow_even : (-1 : ℝ) ^ (2 * n) = 1 := by
      have hpow' : ((-1 : ℝ) ^ 2) ^ n = 1 := by simp [pow_two]
      exact (pow_mul (-1 : ℝ) 2 n).trans hpow'
    have hpow_odd' : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
      simpa [Nat.succ_eq_add_one, hpow_even] using
        (pow_succ (-1 : ℝ) (2 * n))
    have hpow_odd : (-1 : ℝ) ^ (n * 2 + 1) = -1 := by
      simpa [Nat.mul_comm] using hpow_odd'
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm, mul_left_comm,
      mul_assoc, Nat.mul_comm, hpow_odd] using h
  have hcos_pi_two : Real.cos (Real.pi / 2) = 0 := by
    simp
  have hsin_pi_two : Real.sin (Real.pi / 2) = 1 := by
    simp
  have hsin_add :
      Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 1) + Real.pi / 2) =
        Real.cos (Real.pi * ((2 : ℝ) * (n : ℝ) + 1)) := by
    have := Real.sin_add (Real.pi * ((2 : ℝ) * (n : ℝ) + 1)) (Real.pi / 2)
    simpa [Real.sin_pi_div_two, Real.cos_pi_div_two, add_comm, add_left_comm,
      add_assoc, mul_comm, mul_left_comm, mul_assoc, zero_mul, zero_add,
      one_mul] using this
  have hpi : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by
    simp [div_eq_mul_inv]
  have harg :
      Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 3 / 2)) =
        Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 1) + Real.pi / 2) := by
    have hthree :
        (2 : ℝ) * (n : ℝ) + 3 / 2 =
          ((2 : ℝ) * (n : ℝ) + 1) + 1 / 2 := by
      ring
    have hmul :
        Real.pi * (((2 : ℝ) * (n : ℝ) + 1) + 1 / 2) =
          Real.pi * ((2 : ℝ) * (n : ℝ) + 1) + Real.pi / 2 := by
      simpa [hpi] using
        (mul_add Real.pi ((2 : ℝ) * (n : ℝ) + 1) (1 / 2))
    have harg_eq :
        Real.pi * ((2 : ℝ) * (n : ℝ) + 3 / 2) =
          Real.pi * ((2 : ℝ) * (n : ℝ) + 1) + Real.pi / 2 := by
      simpa [hthree] using hmul
    exact congrArg Real.sin harg_eq
  calc
    Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 3 / 2))
        = Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 1) + Real.pi / 2) := harg
    _ = Real.cos (Real.pi * ((2 : ℝ) * (n : ℝ) + 1)) := hsin_add
    _ = -1 := hcos_int

/-- The real function `x ↦ sin (πx)` has no finite limit at positive infinity. -/
lemma not_exists_tendsto_sin_pi_mul_atTop :
    ¬ ∃ L : ℝ, Tendsto (fun x : ℝ => Real.sin (Real.pi * x)) atTop (nhds L) := by
  intro h
  obtain ⟨L, hL⟩ := h
  have h_seq₁ :
      Tendsto (fun n : ℕ => Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 1 / 2)))
        atTop (nhds L) :=
    hL.comp (tendsto_linear_shift_atTop (1 / 2))
  have h_const_seq₁ :
      (fun n : ℕ => Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 1 / 2))) =
        fun _ : ℕ => (1 : ℝ) := by
    funext n; exact sin_pi_two_n_add_half n
  have h_one_to_L :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds L) :=
    h_const_seq₁ ▸ h_seq₁
  have h_one_const : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds (1 : ℝ)) :=
    tendsto_const_nhds
  have hL_eq_one :
      (1 : ℝ) = L :=
    tendsto_nhds_unique (f := fun _ : ℕ => (1 : ℝ)) h_one_const h_one_to_L
  have h_seq₂ :
      Tendsto (fun n : ℕ => Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 3 / 2)))
        atTop (nhds L) :=
    hL.comp (tendsto_linear_shift_atTop (3 / 2))
  have h_const_seq₂ :
      (fun n : ℕ => Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 3 / 2))) =
        fun _ : ℕ => (-1 : ℝ) := by
    funext n; exact sin_pi_two_n_add_three_halves n
  have h_neg_one_to_L :
      Tendsto (fun _ : ℕ => (-1 : ℝ)) atTop (nhds L) :=
    h_const_seq₂ ▸ h_seq₂
  have h_neg_one_const :
      Tendsto (fun _ : ℕ => (-1 : ℝ)) atTop (nhds (-1 : ℝ)) :=
    tendsto_const_nhds
  have hL_eq_neg_one :
      (-1 : ℝ) = L :=
    tendsto_nhds_unique (f := fun _ : ℕ => (-1 : ℝ))
      h_neg_one_const h_neg_one_to_L
  have : (1 : ℝ) = (-1 : ℝ) := hL_eq_one.trans hL_eq_neg_one.symm
  exact (by norm_num : (1 : ℝ) ≠ -1) this

/-- The real sequence `n ↦ sin (πn)` converges to zero. -/
lemma tendsto_sin_pi_mul_nat :
    Tendsto (fun n : ℕ => Real.sin (Real.pi * n)) atTop (nhds 0) := by
  have hconst :
      (fun n : ℕ => Real.sin (Real.pi * n)) = fun _ : ℕ => (0 : ℝ) := by
    funext n
    simpa [mul_comm] using Real.sin_nat_mul_pi n
  exact hconst.symm ▸
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))

end Real
