/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.Real.Positive
public import ReasLib.Analysis.Convex.InfimalConvolution
public import ReasLib.Optimization.Proximal.Defs
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

/-!
# The Moreau envelope

For a positive parameter `μ`, the Moreau envelope `M[μ, f]` is the infimal
convolution of `f` with the quadratic kernel `x ↦ ‖x‖² / (2 * μ)`. Every
minimizer of the proximal objective for `μ • f` attains the envelope value.
The envelope preserves convexity. Multiplying it by a positive scalar `λ`
gives the envelope of `λ • f` with parameter `μ / λ`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

universe u

open scoped Pointwise

noncomputable section

variable {E : Type u} [NormedAddCommGroup E]

/-- The quadratic kernel `ω_μ` used in the Moreau envelope for a positive parameter `μ`:
`ω_μ x = (1 / (2 * μ)) ‖x‖²`, viewed in `EReal`. -/
def moreau_quadratic_kernel (μ : PosReal) : E → EReal :=
  fun x ↦ ((((1 / (2 * μ) : ℝ) * ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal)

@[inherit_doc] notation "ω(" μ ")" => moreau_quadratic_kernel μ

-- Proof sketch: unfold `moreau_quadratic_kernel`; the displayed formula is exactly the defining
-- quadratic penalty.
/-- Evaluating `ω(μ)` at `x` gives `(1 / (2 * μ)) ‖x‖²` in `EReal`. -/
@[simp] theorem moreau_quadratic_kernel_apply (μ : PosReal) (x : E) :
    ω(μ) x = ((((1 / (2 * μ) : ℝ) * ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal) :=
  rfl

/-- Scaling the Moreau quadratic kernel with positive parameter `μ` by a positive scalar
`lam` replaces its parameter by `μ / lam`. -/
lemma smul_moreau_quadratic_kernel_eq_moreau_quadratic_kernel_div (μ lam : PosReal) :
    (lam : EReal) • (ω(μ) : E → EReal) = ω(μ / lam) := by
  ext x
  -- Rewrite both kernels to the same explicit quadratic penalty and compare coefficients in `ℝ`.
  rw [Pi.smul_apply, smul_eq_mul, moreau_quadratic_kernel_apply,
    moreau_quadratic_kernel_apply, ← EReal.coe_mul]
  congr 1
  rw [PosReal.coe_div]
  field_simp [show (μ : ℝ) ≠ 0 by exact ne_of_gt (PosReal.coe_pos μ),
    show (lam : ℝ) ≠ 0 by exact ne_of_gt (PosReal.coe_pos lam)]

/-- The Moreau envelope of `f` with positive smoothing parameter `μ` is the
pointwise infimum of the penalized objective `u ↦ f u + (1 / (2 * μ)) ‖x - u‖²`. -/
def moreau_envelope (μ : PosReal) (f : E → EReal) : E → EReal :=
  f □ ω(μ)

/-- Notation for the Moreau envelope with smoothing parameter `μ`. -/
notation "M[" μ ", " f "]" => moreau_envelope μ f

-- Proof sketch: unfold `moreau_envelope` and apply the owner-level formula
-- `infimal_convolution_apply`; the quadratic kernel then expands to the displayed penalty.
/-- Evaluating the Moreau envelope at `x` gives the infimum of its penalized objective over all
points `u`. -/
@[simp] theorem moreau_envelope_apply (μ : PosReal) (f : E → EReal) (x : E) :
    M[μ, f] x =
      ⨅ u : E, f u + ((((1 / (2 * μ) : ℝ) * ‖x - u‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  simp [moreau_envelope, infimal_convolution_apply]

/-- If an extended-real-valued function attains bottom, then every value of its Moreau
envelope is bottom, for any positive parameter. -/
lemma moreau_envelope_eq_bot_of_exists_eq_bot
    {F : Type*} [NormedAddCommGroup F] {f : F → EReal}
    (hbot : ∃ u, f u = ⊥) (μ : PosReal) (x : F) :
    M[μ, f] x = ⊥ := by
  rcases hbot with ⟨u, hu⟩
  -- Evaluate the infimum at the point where the objective already equals `⊥`.
  rw [moreau_envelope_apply]
  refine le_antisymm ?_ bot_le
  calc
    (⨅ v : F, f v + ((((1 / (2 * μ) : ℝ) * ‖x - v‖ ^ (2 : ℕ)) : ℝ) : EReal)) ≤
        f u + ((((1 / (2 * μ) : ℝ) * ‖x - u‖ ^ (2 : ℕ)) : ℝ) : EReal) :=
      iInf_le _ u
    _ = ⊥ := by simp [hu]

/-- Scaling the Moreau envelope of any extended-real-valued function `f` by a positive
scalar `lam` gives the envelope of `lam • f` with parameter `μ / lam`. No properness,
closedness, or convexity assumption on `f` is required; both parameters are positive reals. -/
theorem smul_moreau_envelope_eq_moreau_envelope_scaled_function
    (f : E → EReal) (μ lam : PosReal) :
    (lam : EReal) • M[μ, f] =
      M[μ / lam, (lam : EReal) • f] := by
  -- Stay on the owner-level Moreau-envelope representation `M[μ, f] = f □ ω(μ)`.
  calc
    (lam : EReal) • M[μ, f]
        = (lam : EReal) • (f □ ω(μ)) := by
            rfl
    _ = ((lam : EReal) • f) □ ((lam : EReal) • ω(μ)) :=
          smul_infimal_convolution_eq_infimal_convolution_smul f (ω(μ)) lam
    _ = ((lam : EReal) • f) □ ω(μ / lam) := by
          rw [smul_moreau_quadratic_kernel_eq_moreau_quadratic_kernel_div (E := E)]
    _ = M[μ / lam, (lam : EReal) • f] := by
          rfl

/-- Dividing the scaled proximal objective by `μ` gives exactly the
Moreau penalized objective. -/
lemma scaled_proximal_objective_div_eq_moreau_penalty {f : E → EReal} {μ : PosReal}
    {x v : E} :
    proximal_objective (((μ : EReal) • f)) x v / ((μ : ℝ) : EReal) =
      f v + ((((1 / (2 * μ) : ℝ) * ‖x - v‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  have hμ_nonneg : 0 ≤ ((μ : ℝ) : EReal) := by
    exact_mod_cast μ.2.le
  have hμ_top : ((μ : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
  have hμ_bot : ((μ : ℝ) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
  have hμ_zero : ((μ : ℝ) : EReal) ≠ 0 := by
    exact_mod_cast μ.2.ne'
  -- Divide the scaled objective termwise, then cancel the positive factor `μ` on `f`.
  rw [proximal_objective_apply, Pi.smul_apply, smul_eq_mul,
    EReal.add_div_of_nonneg_right hμ_nonneg]
  rw [mul_comm (((μ : ℝ) : EReal)) (f v), ← EReal.mul_div_right,
    EReal.div_mul_cancel hμ_bot hμ_top hμ_zero]
  -- The remaining quadratic term is the Moreau penalty after rewriting the coefficient.
  have hquad :
      (((((1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ)) : ℝ) : EReal) / ((μ : ℝ) : EReal)) =
        ((((1 / (2 * μ) : ℝ) * ‖x - v‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
    rw [norm_sub_rev, div_eq_mul_inv]
    have hcoeff :
        ((((1 / (2 * μ) : ℝ) * ‖x - v‖ ^ (2 : ℕ)) : ℝ) : EReal) =
          (((μ : ℝ) : EReal)⁻¹ * (((((1 / 2 : ℝ) * ‖x - v‖ ^ (2 : ℕ)) : ℝ) : EReal))) := by
      norm_num [EReal.coe_mul, EReal.coe_inv, EReal.coe_pow]
      rw [mul_assoc]
    rw [hcoeff]
    ac_rfl
  rw [hquad]

/-- Any point of the scaled proximal set minimizes the Moreau
penalized objective. -/
lemma isMinOn_moreau_penalty_of_mem_scaled_prox {f : E → EReal} {μ : PosReal} {x u : E}
    (hu : u ∈ prox[((μ : EReal) • f)] x) :
    IsMinOn (fun v : E ↦ f v + ((((1 / (2 * μ) : ℝ) * ‖x - v‖ ^ (2 : ℕ)) : ℝ) : EReal))
      Set.univ u := by
  rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hu
  rw [isMinOn_univ_iff]
  intro v
  -- Start from the scaled proximal minimizer inequality.
  have huv_scaled :
      proximal_objective (((μ : EReal) • f)) x u ≤ proximal_objective (((μ : EReal) • f)) x v :=
    hu v
  -- Division by the positive parameter preserves the order.
  have huv_div :
      proximal_objective (((μ : EReal) • f)) x u / ((μ : ℝ) : EReal) ≤
        proximal_objective (((μ : EReal) • f)) x v / ((μ : ℝ) : EReal) := by
    exact EReal.monotone_div_right_of_nonneg (by exact_mod_cast μ.2.le) huv_scaled
  -- Rewrite both divided objectives into the Moreau penalized objective.
  rw [scaled_proximal_objective_div_eq_moreau_penalty,
    scaled_proximal_objective_div_eq_moreau_penalty] at huv_div
  exact huv_div

-- Proof sketch: membership in `prox[((μ : EReal) • f)] x` means that `u` minimizes the
-- scaled objective `v ↦ μ * f v + (1 / 2) ‖x - v‖²`. Since `μ` is positive by type, this
-- objective is a positive scalar multiple of the penalized objective in
-- `moreau_envelope_apply`, so the minimizers coincide. Evaluating the infimum at that minimizing
-- point yields the displayed formula.
/-- Any point of the scaled proximal set realizes the Moreau-envelope value as the penalized
objective evaluated at that point. -/
theorem moreau_envelope_eq_of_mem_scaled_prox {f : E → EReal} {μ : PosReal} {x u : E}
    (hu : u ∈ prox[((μ : EReal) • f)] x) :
    M[μ, f] x = f u + ((((1 / (2 * μ) : ℝ) * ‖x - u‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  -- First identify `u` as a minimizer of the Moreau penalized objective.
  have hmin :
      IsMinOn (fun v : E ↦ f v + ((((1 / (2 * μ) : ℝ) * ‖x - v‖ ^ (2 : ℕ)) : ℝ) : EReal))
        Set.univ u :=
    isMinOn_moreau_penalty_of_mem_scaled_prox hu
  -- Then evaluate the infimum at that minimizing point.
  rw [moreau_envelope_apply]
  simpa [iInf_subtype] using IsMinOn.iInf_eq (by simp) hmin

-- Proof sketch: the singleton hypothesis gives `u ∈ prox[((μ : EReal) • f)] x`; then
-- apply `moreau_envelope_eq_of_mem_scaled_prox`.
/-- If the scaled proximal set at `x` is the singleton `{u}`, then the Moreau envelope at `x` is
the value `f u + (1 / (2 * μ)) ‖x - u‖²` of the penalized objective at `u`. -/
theorem moreau_envelope_eq_of_scaled_prox_eq_singleton {f : E → EReal} {μ : PosReal}
    {x u : E} (hprox : prox[((μ : EReal) • f)] x = {u}) :
    M[μ, f] x = f u + ((((1 / (2 * μ) : ℝ) * ‖x - u‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  -- The singleton hypothesis supplies the required proximal-set membership.
  have hu : u ∈ prox[((μ : EReal) • f)] x := by
    simp [hprox]
  exact moreau_envelope_eq_of_mem_scaled_prox hu


section
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f` is convex, then its Moreau envelope with positive parameter `μ` is convex. -/
theorem moreau_envelope_is_convex_of_convex
    (f : E → EReal) (μ : PosReal) (hf_convex : is_convex_function f) :
    is_convex_function (M[μ, f]) := by
  have hnorm_sq : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ (2 : ℕ)) :=
    convexOn_univ_norm.pow (fun x _ ↦ norm_nonneg x) 2
  have hcoeff : 0 ≤ 1 / (2 * (μ : ℝ)) := by
    have hμ : 0 < (μ : ℝ) := μ.2
    positivity
  have hkernel : ConvexOn ℝ Set.univ (fun x : E ↦ (1 / (2 * (μ : ℝ))) * ‖x‖ ^ (2 : ℕ)) := by
    simpa using hnorm_sq.smul hcoeff
  convert! infimal_convolution_is_convex f
      (fun x : E ↦ (1 / (2 * (μ : ℝ))) * ‖x‖ ^ (2 : ℕ)) hf_convex hkernel using 1

end
