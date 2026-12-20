/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Liouville

/-! # Interior derivative bounds on a region of holomorphy -/

public section

open Metric Set

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → F} {U : Set ℂ} {x : ℂ} {r C : ℝ}

/-- The domain of differentiability only needs to contain the closed disc.
Control on its boundary suffices, even for incomplete targets. -/
theorem DifferentiableOn.norm_deriv_le_of_sphere
    (hf : DifferentiableOn ℂ f U) (hr : 0 < r) (h : closedBall x r ⊆ U)
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ C) :
    ‖_root_.deriv f x‖ ≤ C / r :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hf.diffContOnCl_ball h) hb

open Filter Topology in
/-- Cauchy's estimate along any family of circles. Both the radius and the
constant subtracted from the function may vary with the index. -/
theorem DifferentiableOn.norm_deriv_le_of_tendsto_sphere_bound
    {ι : Type*} {l : Filter ι} [l.NeBot] {ρ M : ι → ℝ} {a : ι → F}
    (hf : DifferentiableOn ℂ f U) (hM : Tendsto M l (𝓝 C))
    (hb : ∀ᶠ i in l, 0 < ρ i ∧ closedBall x (ρ i) ⊆ U ∧
      ∀ z ∈ sphere x (ρ i), ‖f z - a i‖ ≤ M i * ρ i) :
    ‖_root_.deriv f x‖ ≤ C := by
  refine ge_of_tendsto hM ?_
  filter_upwards [hb] with i hi
  have h := (hf.sub_const (a i)).norm_deriv_le_of_sphere hi.1 hi.2.1 hi.2.2
  rwa [deriv_sub_const, mul_div_cancel_right₀ _ hi.1.ne'] at h

/-- A uniform bound on a region gives a uniform Cauchy estimate at each point
whose closed disc of radius `r` lies in the region. -/
theorem DifferentiableOn.norm_deriv_le_of_closedBall_subset
    (hf : DifferentiableOn ℂ f U) (hr : 0 < r) (h : closedBall x r ⊆ U)
    (hb : ∀ z ∈ U, ‖f z‖ ≤ C) :
    ‖_root_.deriv f x‖ ≤ C / r :=
  hf.norm_deriv_le_of_sphere hr h fun z hz => hb z (h (sphere_subset_closedBall hz))

open Asymptotics Filter in
/-- Transfer a little-o bound on moving circles of fixed radius to every
fixed derivative at the centres. The function may depend on the index. -/
theorem Asymptotics.IsLittleO.iteratedDeriv_of_sphere
    {ι E : Type*} [Norm E] [CompleteSpace F] {l : Filter ι}
    {M : ι → ℝ} {G : ι → E} (h : M =o[l] G)
    {z : ι → ℂ} {g : ι → ℂ → F} (n : ℕ) (hr : 0 < r)
    (hb : ∀ᶠ i in l, DiffContOnCl ℂ (g i) (ball (z i) r) ∧
      ∀ w ∈ sphere (z i) r, ‖g i w‖ ≤ M i) :
    (fun i ↦ iteratedDeriv n (g i) (z i)) =o[l] G := by
  refine IsBigO.trans_isLittleO (isBigO_iff.mpr ⟨(n.factorial : ℝ) / r ^ n, ?_⟩) h
  filter_upwards [hb] with i hi
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hi.1 hi.2).trans ?_
  rw [div_mul_eq_mul_div, Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)) (by positivity)
