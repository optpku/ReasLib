/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.ODE.Gronwall.Interval
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.Basic

/-!
# Growth from a bound on the logarithmic derivative

Apply the real interval estimate to the restriction of a nonvanishing
holomorphic function to a line segment. No branch of the logarithm is needed.
-/

public section

open Complex Set

theorem Convex.norm_le_mul_exp_of_logDeriv_le {S : Set ℂ} (hc : Convex ℝ S)
    {f : ℂ → ℂ} {K : ℝ} (hd : ∀ z ∈ S, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ S, f z ≠ 0 ∧ ‖logDeriv f z‖ ≤ K)
    {w z : ℂ} (hw : w ∈ S) (hz : z ∈ S) :
    ‖f z‖ ≤ ‖f w‖ * Real.exp (K * ‖z - w‖) := by
  let p (t : ℝ) := w + (t : ℂ) * (z - w)
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p t ∈ S := by
    have h := hc hw hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    rw [Complex.real_smul, Complex.real_smul] at h
    convert h using 1
    unfold p
    push_cast
    ring
  have hdp (t : ℝ) : HasDerivAt p (z - w) t := by
    simpa [p] using ((((hasDerivAt_id' (t : ℂ)).mul_const (z - w)).const_add w).comp_ofReal)
  have hdf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (f ∘ p) (deriv f (p t) * (z - w)) t :=
    (hd _ (hp t ht)).hasDerivAt.comp t (hdp t)
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖deriv f (p t) * (z - w)‖ ≤ K * ‖z - w‖ * ‖(f ∘ p) t‖ + 0 := by
    obtain ⟨hn, hl⟩ := hb _ (hp t ht)
    rw [logDeriv_apply, norm_div, div_le_iff₀ (norm_pos_iff.mpr hn)] at hl
    rw [norm_mul, add_zero, mul_right_comm K, Function.comp_apply]
    exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)
  have h := norm_le_gronwallBound_of_hasDerivAt
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩) hdf le_rfl hbound
  simpa [gronwallBound_ε0, p] using h

/-- The same estimate controls the function and its inverse simultaneously
by traversing the same segment in both directions. -/
theorem Convex.max_norm_inv_le_mul_exp_of_logDeriv_le {S : Set ℂ} (hc : Convex ℝ S)
    {f : ℂ → ℂ} {K : ℝ} (hd : ∀ z ∈ S, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ S, f z ≠ 0 ∧ ‖logDeriv f z‖ ≤ K)
    {w z : ℂ} (hw : w ∈ S) (hz : z ∈ S) :
    max ‖f z‖ ‖(f z)⁻¹‖ ≤ max ‖f w‖ ‖(f w)⁻¹‖ * Real.exp (K * ‖z - w‖) := by
  rw [max_mul_of_nonneg _ _ (Real.exp_pos _).le]
  refine max_le_max (hc.norm_le_mul_exp_of_logDeriv_le hd hb hw hz) ?_
  rw [norm_inv, norm_inv, inv_mul_eq_div, ← one_div,
    div_le_div_iff₀ (norm_pos_iff.mpr (hb z hz).1) (norm_pos_iff.mpr (hb w hw).1),
    one_mul, mul_comm, norm_sub_rev]
  exact hc.norm_le_mul_exp_of_logDeriv_le hd hb hz hw
