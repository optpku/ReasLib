/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong convexity relative to a seminorm

`StrongConvexOnWith` measures the quadratic correction in the convexity
inequality by a seminorm. The module proves preservation under constant
addition and linear pullback, and combines nonnegative weighted objectives
on intersected feasible sets. At a feasible minimizer the objective grows
at least quadratically in the seminorm distance. Specializing to the
ambient norm recovers the corresponding `StrongConvexOn` bound.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapter 2.
-/

public section

noncomputable section

universe u

section Core

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- A function on a convex set `Q` is `μ`-strongly convex with
respect to a seminorm `p` when `μ > 0` and it satisfies the intrinsic strong-convexity inequality
`f (a • x + b • y) ≤ a • f x + b • f y - a * b * (μ / 2) * p (x - y)^2`
for all `x, y ∈ Q` and all nonnegative `a, b` with `a + b = 1`. The tangent-plane inequality is
kept as a companion theorem under an explicit ambient differentiability hypothesis. The stronger
assumption `[Seminorm.IsNorm p]` is imposed only on the later norm-comparison bridge theorems. -/
@[expose] def StrongConvexOnWith
    (p : Seminorm ℝ E) (μ : ℝ) (Q : Set E) (f : E → ℝ) : Prop :=
  Convex ℝ Q ∧
    0 < μ ∧
    ∀ ⦃x⦄, x ∈ Q → ∀ ⦃y⦄, y ∈ Q → ∀ ⦃a b : ℝ⦄,
      0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) ≤
          a • f x + b • f y - a * b * ((μ / 2) * (p (x - y)) ^ (2 : ℕ))

variable {p : Seminorm ℝ E} {μ : ℝ} {Q : Set E} {f : E → ℝ}

/-- Adding a constant to a strongly convex function preserves the feasible set,
seminorm, and strong-convexity modulus. -/
theorem StrongConvexOnWith.const_add
    (hf : StrongConvexOnWith p μ Q f) (c : ℝ) :
    StrongConvexOnWith p μ Q (fun x ↦ c + f x) := by
  refine ⟨hf.1, hf.2.1, ?_⟩
  intro x hx y hy a b ha hb hab
  -- Add the constant to the strong-convexity inequality, then use `a + b = 1` to regroup
  -- the affine combination of the shifted values.
  calc
    c + f (a • x + b • y)
        ≤ c + (a • f x + b • f y - a * b * ((μ / 2) * (p (x - y)) ^ (2 : ℕ))) := by
            exact add_le_add le_rfl (hf.2.2 hx hy ha hb hab)
    _ = a • (c + f x) + b • (c + f y) - a * b * ((μ / 2) * (p (x - y)) ^ (2 : ℕ)) := by
      simp only [smul_eq_mul]
      calc
        c + (a * f x + b * f y - a * b * ((μ / 2) * (p (x - y)) ^ (2 : ℕ)))
            = (a + b) * c + (a * f x + b * f y - a * b * ((μ / 2) * (p (x - y)) ^ (2 : ℕ))) := by
                rw [hab]
                ring
        _ = a * (c + f x) + b * (c + f y) - a * b * ((μ / 2) * (p (x - y)) ^ (2 : ℕ)) := by
              ring

/-- Precomposition with a linear map preserves strong convexity on the preimage of the
feasible set, with the same modulus and the pulled-back seminorm. -/
theorem StrongConvexOnWith.comp_linearMap
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (hf : StrongConvexOnWith p μ Q f) (g : F →ₗ[ℝ] E) :
    StrongConvexOnWith (p.comp g) μ (g ⁻¹' Q) (fun x ↦ f (g x)) := by
  refine ⟨hf.1.linear_preimage g, hf.2.1, ?_⟩
  intro x hx y hy a b ha hb hab
  simpa only [map_add, map_smul, map_sub, Seminorm.comp_apply] using
    hf.2.2 hx hy ha hb hab

/-- Strong convexity with respect to a seminorm implies ordinary convexity on the same feasible
set. -/
-- Proof sketch: drop the nonnegative quadratic correction term in the defining strong-convexity
-- inequality and keep the convexity data already packaged in `StrongConvexOnWith`.
theorem StrongConvexOnWith.convexOn
    (hf : StrongConvexOnWith p μ Q f) :
    ConvexOn ℝ Q f := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  -- The strong-convexity correction term is nonnegative, so dropping it gives Jensen convexity.
  refine (hf.2.2 hx hy ha hb hab).trans ?_
  have hμ_nonneg : 0 ≤ μ := le_of_lt hf.2.1
  have hcorr : 0 ≤ a * b * ((μ / 2) * (p (x - y)) ^ (2 : ℕ)) := by
    positivity
  linarith

/-- Nonnegative weighted sums preserve strong convexity on the intersection of the feasible
sets, with modulus equal to the corresponding weighted sum of moduli. -/
-- Proof sketch: convexity of `Q₁ ∩ Q₂` comes from the two owner hypotheses. On each segment in
-- the intersection, multiply the two strong-convexity inequalities by `α` and `β`, then add.
theorem StrongConvexOnWith.nonneg_combo_inter
    {Q₁ Q₂ : Set E} {f₁ f₂ : E → ℝ} {μ₁ μ₂ α β : ℝ}
    (hf₁ : StrongConvexOnWith p μ₁ Q₁ f₁)
    (hf₂ : StrongConvexOnWith p μ₂ Q₂ f₂)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hμ : 0 < α * μ₁ + β * μ₂) :
    StrongConvexOnWith p (α * μ₁ + β * μ₂) (Q₁ ∩ Q₂) (α • f₁ + β • f₂) := by
  refine ⟨hf₁.1.inter hf₂.1, hμ, ?_⟩
  intro x hx y hy a b ha hb hab
  -- Scale the two owner inequalities by `α` and `β`, then add the resulting estimates.
  have h₁ := hf₁.2.2 hx.1 hy.1 ha hb hab
  have h₂ := hf₂.2.2 hx.2 hy.2 ha hb hab
  have h₁' := mul_le_mul_of_nonneg_left h₁ hα
  have h₂' := mul_le_mul_of_nonneg_left h₂ hβ
  have hadd := add_le_add h₁' h₂'
  calc
    (α • f₁ + β • f₂) (a • x + b • y)
        = α * f₁ (a • x + b • y) + β * f₂ (a • x + b • y) := by
            simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    _ ≤
        α * (a • f₁ x + b • f₁ y - a * b * ((μ₁ / 2) * (p (x - y)) ^ (2 : ℕ))) +
          β * (a • f₂ x + b • f₂ y - a * b * ((μ₂ / 2) * (p (x - y)) ^ (2 : ℕ))) := hadd
    _ = a • (α • f₁ + β • f₂) x + b • (α • f₁ + β • f₂) y -
          a * b * (((α * μ₁ + β * μ₂) / 2) * (p (x - y)) ^ (2 : ℕ)) := by
            simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring

/-- A feasible minimizer of a function that is strongly convex with respect to a
seminorm satisfies the standard quadratic growth bound on the feasible set. -/
-- Proof sketch: apply the strong-convexity inequality on the segment from `xStar` to `x`, use
-- the minimizing property at `xStar`, and optimize the resulting one-variable bound.
theorem StrongConvexOnWith.quadratic_growth_of_isMinOn_of_mem
    (hf : StrongConvexOnWith p μ Q f) {xStar : E}
    (hxStar_mem : xStar ∈ Q) (hxStar : IsMinOn f Q xStar)
    (x : E) (hx : x ∈ Q) :
    f x ≥ f xStar + (μ / 2) * (p (x - xStar)) ^ (2 : ℕ) := by
  let c : ℝ := (μ / 2) * (p (x - xStar)) ^ (2 : ℕ)
  have hμ_nonneg : 0 ≤ μ := le_of_lt hf.2.1
  have hc_nonneg : 0 ≤ c := by
    positivity
  have hxStar_min : ∀ z ∈ Q, f xStar ≤ f z := isMinOn_iff.mp hxStar
  by_cases hc : c = 0
  · -- If the correction term vanishes, the minimizing property already gives the claim.
    have hmin : f xStar ≤ f x := hxStar_min x hx
    simpa [c, hc] using hmin
  · have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (by simpa [eq_comm] using hc)
    by_contra hfx
    have hdiff_nonneg : 0 ≤ f x - f xStar := by
      have hmin : f xStar ≤ f x := hxStar_min x hx
      linarith
    have hlt_fx : f x < f xStar + c := lt_of_not_ge hfx
    have hlt : f x - f xStar < c := by
      linarith
    let t : ℝ := (c - (f x - f xStar)) / (2 * c)
    have ht_pos : 0 < t := by
      dsimp [t]
      have hnum : 0 < c - (f x - f xStar) := by
        linarith
      have hden : 0 < 2 * c := by
        positivity
      exact div_pos hnum hden
    have ht_le : t ≤ 1 := by
      dsimp [t]
      have hden : 0 < 2 * c := by
        positivity
      rw [div_le_one hden]
      linarith
    have ht_nonneg : 0 ≤ t := ht_pos.le
    have h1t_nonneg : 0 ≤ 1 - t := by
      linarith
    let z : E := t • x + (1 - t) • xStar
    have hz : z ∈ Q := hf.1 hx hxStar_mem ht_nonneg h1t_nonneg (by ring)
    have hz_min : f xStar ≤ f z := hxStar_min z hz
    have hstrong := hf.2.2 hx hxStar_mem ht_nonneg h1t_nonneg (by ring)
    have hsegment :
        f xStar ≤ (1 - t) * f xStar + t * f x - t * (1 - t) * c := by
      simpa [z, c, sub_eq_add_neg, mul_assoc, mul_left_comm, mul_comm, add_comm, add_left_comm,
        add_assoc] using
        (le_trans hz_min hstrong)
    have hbound : f x - f xStar ≥ (1 - t) * c := by
      nlinarith [hsegment, ht_pos]
    have hstrict : f x - f xStar < (1 - t) * c := by
      have ht_formula : (1 - t) * c = (c + (f x - f xStar)) / 2 := by
        dsimp [t]
        field_simp [hc_pos.ne']
        ring
      rw [ht_formula]
      nlinarith
    linarith

end Core

section Normed

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {μ : ℝ} {Q : Set E} {f : E → ℝ}

/-- With the ambient norm, `StrongConvexOnWith` is exactly the positive-parameter part of
mathlib's canonical predicate `StrongConvexOn`. -/
-- Proof sketch: unfold `StrongConvexOnWith`, `StrongConvexOn`, and `UniformConvexOn` at the
-- ambient norm, then rearrange the conjunctions.
theorem strongConvexOnWith_normSeminorm_iff :
    StrongConvexOnWith (normSeminorm ℝ E) μ Q f ↔
      0 < μ ∧ StrongConvexOn Q μ f := by
  -- With the ambient norm, the seminorm predicate is definitionally the positive-parameter part of
  -- `StrongConvexOn`.
  constructor
  · intro h
    refine ⟨h.2.1, h.1, ?_⟩
    simpa [StrongConvexOn, UniformConvexOn] using h.2.2
  · rintro ⟨hμ, hconv, hineq⟩
    refine ⟨hconv, hμ, ?_⟩
    simpa [StrongConvexOn, UniformConvexOn] using hineq

/-- If `f` is `μ`-strongly convex on `Q` and `xStar` is a feasible minimizer,
then at every `x ∈ Q`, the value of `f` grows from its minimum by at least
`(μ / 2) * ‖x - xStar‖ ^ 2`. -/
theorem StrongConvexOn.quadratic_growth_of_isMinOn_of_mem
    (hf : StrongConvexOn Q μ f) {xStar : E}
    (hxStar_mem : xStar ∈ Q) (hxStar : IsMinOn f Q xStar)
    (x : E) (hx : x ∈ Q) :
    f x ≥ f xStar + (μ / 2) * ‖x - xStar‖ ^ (2 : ℕ) := by
  by_cases hμ : 0 < μ
  · have hf' : StrongConvexOnWith (normSeminorm ℝ E) μ Q f :=
      strongConvexOnWith_normSeminorm_iff.2 ⟨hμ, hf⟩
    simpa using hf'.quadratic_growth_of_isMinOn_of_mem hxStar_mem hxStar x hx
  · -- A nonpositive modulus gives a nonpositive quadratic correction.
    have hcorr : (μ / 2) * ‖x - xStar‖ ^ (2 : ℕ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hμ) (by norm_num))
        (sq_nonneg _)
    exact (add_le_of_nonpos_right hcorr).trans (isMinOn_iff.mp hxStar x hx)

/-- If `f` is `μ`-strongly convex on the whole real normed space and `xStar` is a
global minimizer of `f`, then every point `x` satisfies the quadratic growth bound
`f x ≥ f xStar + (μ / 2) * ‖x - xStar‖ ^ 2`. -/
theorem StrongConvexOn.quadratic_growth_of_isMinOn
    (hf : StrongConvexOn Set.univ μ f) {xStar : E}
    (hxStar : IsMinOn f Set.univ xStar) (x : E) :
    f x ≥ f xStar + (μ / 2) * ‖x - xStar‖ ^ (2 : ℕ) :=
  hf.quadratic_growth_of_isMinOn_of_mem (Set.mem_univ xStar) hxStar x (Set.mem_univ x)

end Normed
