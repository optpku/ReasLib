/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Principal polar coordinates of complex numbers

The sine and cosine coordinates of a unit-circle point determine a
unique angle in `(-π, π]`. Equal positive-radius polar exponentials
have the same radius and angles differing by an integer multiple of
`2π`. Every nonzero complex number therefore has a unique polar
representation with positive radius and angle in `(-π, π]`, given
by its norm and principal argument.
-/

@[expose] public section

namespace Real

/-- Unit-circle sine and cosine coordinates determine a unique angle in (-π, π]. -/
theorem existsUnique_angle_in_Ioc_neg_pi_pi_of_sq_add_sq_eq_one
    (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃! θ : ℝ,
      θ ∈ Set.Ioc (-Real.pi) Real.pi ∧
      Real.sin θ = x ∧ Real.cos θ = y := by
  have hex : ∃ θ : ℝ, θ ∈ Set.Ioc (-Real.pi) Real.pi ∧ Real.sin θ = x ∧ Real.cos θ = y := by
    let z : ℂ := y + x * Complex.I
    have hz_norm_sq : ‖z‖ ^ 2 = 1 := by
      calc
        ‖z‖ ^ 2 = Complex.normSq z := Complex.sq_norm z
        _ = y ^ 2 + x ^ 2 := by
          simpa [z] using (Complex.normSq_add_mul_I y x)
        _ = 1 := by nlinarith [hxy]
    have hz_norm : ‖z‖ = 1 := by
      have hz_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
      nlinarith [hz_norm_sq, hz_nonneg]
    have hz_ne : z ≠ 0 := by
      intro hz0
      have hz_norm_ne_zero : ‖z‖ ≠ 0 := by
        rw [hz_norm]
        norm_num
      have hz_norm_eq_zero : ‖z‖ = 0 := by
        simpa [hz0]
      exact hz_norm_ne_zero hz_norm_eq_zero
    refine ⟨Complex.arg z, ?_⟩
    have harg_mem : Complex.arg z ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc z
    have hsin : Real.sin (Complex.arg z) = x := by
      calc
        Real.sin (Complex.arg z) = z.im / ‖z‖ := Complex.sin_arg z
        _ = x / ‖z‖ := by simp [z]
        _ = x := by rw [hz_norm, div_one]
    have hcos : Real.cos (Complex.arg z) = y := by
      calc
        Real.cos (Complex.arg z) = z.re / ‖z‖ := Complex.cos_arg hz_ne
        _ = y / ‖z‖ := by simp [z]
        _ = y := by rw [hz_norm, div_one]
    exact ⟨harg_mem, hsin, hcos⟩
  rcases hex with ⟨θ, hθ, hsin, hcos⟩
  refine ⟨θ, ⟨hθ, hsin, hcos⟩, ?_⟩
  intro α hα
  have hargθ : Complex.arg ((y : ℂ) + x * Complex.I) = θ := by
    rw [← hcos, ← hsin]
    simpa using Complex.arg_cos_add_sin_mul_I hθ
  have hargα : Complex.arg ((y : ℂ) + x * Complex.I) = α := by
    rw [← hα.2.2, ← hα.2.1]
    simpa using Complex.arg_cos_add_sin_mul_I hα.1
  exact hargα.symm.trans hargθ

end Real

namespace Complex

/-- Equal positive-radius polar exponentials have equal radii. -/
private lemma radius_eq_of_polar_exp_eq
    (r s θ α : ℝ)
    (hr : 0 < r)
    (hs : 0 < s)
    (hEq : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
      (s : ℂ) * Complex.exp (Complex.I * (α : ℂ))) :
    r = s := by
  have hNorm : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ =
      ‖(s : ℂ) * Complex.exp (Complex.I * (α : ℂ))‖ :=
    congrArg (fun z : ℂ => ‖z‖) hEq
  have hAbs : |r| = |s| := by
    simpa [Complex.norm_mul, Complex.norm_real,
      Complex.norm_exp_I_mul_ofReal θ,
      Complex.norm_exp_I_mul_ofReal α] using hNorm
  have hrabs : |r| = r := abs_of_pos hr
  have hsabs : |s| = s := abs_of_pos hs
  calc
    r = |r| := by simpa [hrabs] using hrabs.symm
    _ = |s| := hAbs
    _ = s := hsabs

/-- Equal positive-radius polar exponentials have equal radii and angles differing by an integer multiple of 2π. -/
theorem polar_exp_eq
    (r s θ α : ℝ)
    (hr : 0 < r)
    (hs : 0 < s)
    (hEq : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
      (s : ℂ) * Complex.exp (Complex.I * (α : ℂ))) :
    r = s ∧ ∃ k : ℤ, θ = α + 2 * Real.pi * (k : ℝ) := by
  have hrs : r = s := radius_eq_of_polar_exp_eq r s θ α hr hs hEq
  have hr_ne : (r : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hr)
  have hExpEq : Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (Complex.I * (α : ℂ)) := by
    apply mul_left_cancel₀ hr_ne
    simpa [hrs] using hEq
  refine ⟨hrs, ?_⟩
  rcases (Complex.exp_eq_exp_iff_exists_int).mp hExpEq with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hkIm : θ = α + (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_re, Complex.mul_im, mul_assoc, mul_comm, mul_left_comm,
      add_comm, add_left_comm, add_assoc, two_mul] using congrArg Complex.im hk
  calc
    θ = α + (k : ℝ) * (2 * Real.pi) := hkIm
    _ = α + 2 * Real.pi * (k : ℝ) := by ring

/-- Positive-radius polar representations with angles in (-π, π] have identical coordinates. -/
private lemma polar_coordinates_unique
    {z : ℂ} {r s θ α : ℝ}
    (hr : 0 < r)
    (hs : 0 < s)
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hα : α ∈ Set.Ioc (-Real.pi) Real.pi)
    (hEqR : z = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    (hEqS : z = (s : ℂ) * Complex.exp (Complex.I * (α : ℂ))) :
    r = s ∧ θ = α := by
  have hEqRS : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
      (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := by
    calc
      (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) = z := by
        simpa using hEqR.symm
      _ = (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := hEqS
  rcases polar_exp_eq r s θ α hr hs hEqRS with ⟨hrs, hk⟩
  rcases hk with ⟨k, hkEq⟩
  have hk0 : k = 0 := by
    rcases hθ with ⟨hθ_lower, hθ_upper⟩
    rcases hα with ⟨hα_lower, hα_upper⟩
    have hk_le : α + 2 * Real.pi * (k : ℝ) ≤ Real.pi := by
      simpa [hkEq] using hθ_upper
    have hk_gt : -Real.pi < α + 2 * Real.pi * (k : ℝ) := by
      simpa [hkEq] using hθ_lower
    have hk_lt_one : (k : ℝ) < 1 := by
      nlinarith [hα_lower, hk_le, Real.pi_pos]
    have hneg_one_lt_k : (-1 : ℝ) < (k : ℝ) := by
      nlinarith [hα_upper, hk_gt, Real.pi_pos]
    have hk_lt_one_int : k < 1 := by
      exact_mod_cast hk_lt_one
    have hk_gt_neg_one_int : (-1 : ℤ) < k := by
      exact_mod_cast hneg_one_lt_k
    have hk_nonpos : k ≤ 0 := by
      simpa using (Int.lt_add_one_iff.mp hk_lt_one_int)
    have hk_nonneg : 0 ≤ k := by
      have htmp : (-1 : ℤ) + 1 ≤ k := Int.add_one_le_iff.mpr hk_gt_neg_one_int
      simpa using htmp
    exact le_antisymm hk_nonpos hk_nonneg
  have hθα : θ = α := by
    simpa [hk0] using hkEq
  exact ⟨hrs, hθα⟩

/-- Every nonzero complex number has unique positive-radius polar coordinates with angle in (-π, π]. -/
theorem existsUnique_polar_coordinates_Ioc
    (z : ℂ) (hz : z ≠ 0) :
    ∃! p : ℝ × ℝ,
      0 < p.1 ∧
      p.2 ∈ Set.Ioc (-Real.pi) Real.pi ∧
      z = (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) := by
  let p : ℝ × ℝ := (‖z‖, Complex.arg z)
  have hp_pos : 0 < p.1 := norm_pos_iff.mpr hz
  have hp_mem : p.2 ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc z
  have hp_eq : z = (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) := by
    simpa [p, mul_comm] using (Complex.norm_mul_exp_arg_mul_I z).symm
  refine ⟨p, ?_, ?_⟩
  · exact ⟨hp_pos, hp_mem, hp_eq⟩
  · intro q hq
    rcases hq with ⟨hq_pos, hq_mem, hq_eq⟩
    have hqp : q.1 = p.1 ∧ q.2 = p.2 :=
      polar_coordinates_unique hq_pos hp_pos hq_mem hp_mem hq_eq hp_eq
    rcases hqp with ⟨hqp1, hqp2⟩
    exact Prod.ext hqp1 hqp2

end Complex
