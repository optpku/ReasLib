/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential
public import Mathlib.Data.EReal.Inv
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set

/-!
# Positive scaling of extended-real subdifferentials

Multiplying an extended-real function by a positive real scalar multiplies
its algebraic subdifferential by the same scalar. The membership criterion
divides the candidate supporting functional by the scalar. The formula
holds at all base points, including points outside the effective domain.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
-/

@[expose] public section

universe u

open scoped Pointwise

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- For a positive real scalar `α`, the affine support inequality for `α f` is equivalent to
the corresponding inequality for `f` after transporting the dual vector by `α⁻¹`. -/
private theorem supportInequality_pos_real_mul_iff
    (f : E → EReal) (α : ℝ) (hα : 0 < α) {x y : E} {g : Module.Dual ℝ E} :
    ((α : EReal) * f y ≥ (α : EReal) * f x + (g (y - x) : EReal)) ↔
      f y ≥ f x + ((((α⁻¹ • g) (y - x) : ℝ) : EReal)) := by
  let αE : EReal := α
  let transported : EReal := (((α⁻¹ • g) (y - x) : ℝ) : EReal)
  have hαE_pos : 0 < αE := by
    simpa [αE] using hα
  have hαE_nonneg : 0 ≤ αE := le_of_lt hαE_pos
  have hαE_ne_bot : αE ≠ ⊥ := by
    simp [αE]
  have hαE_ne_top : αE ≠ ⊤ := by
    simp [αE]
  have hαE_ne_zero : αE ≠ 0 := by
    simpa [αE] using (ne_of_gt hα : α ≠ 0)
  have htransportReal : ((α⁻¹ • g) (y - x)) * α = g (y - x) := by
    -- Evaluate the inverse-scaled dual vector and cancel `α⁻¹ * α` on the real side.
    rw [LinearMap.smul_apply, map_sub, smul_eq_mul]
    calc
      α⁻¹ * (g y - g x) * α = (α⁻¹ * α) * g y - (α⁻¹ * α) * g x := by ring
      _ = g y - g x := by
        simp [inv_mul_cancel₀ (ne_of_gt hα)]
  have htransport : transported * αE = (g (y - x) : EReal) := by
    -- Lift the real cancellation identity to `EReal`.
    dsimp [transported, αE]
    change ((((α⁻¹ • g) (y - x)) * α : ℝ) : EReal) = (g (y - x) : EReal)
    exact congrArg (fun r : ℝ ↦ (r : EReal)) htransportReal
  constructor
  · intro h
    -- Rewrite the scaled inequality as a right-multiplied inequality and divide by `α`.
    have hscaled : (f x + transported) * αE ≤ αE * f y := by
      calc
        (f x + transported) * αE = f x * αE + transported * αE := by
          exact EReal.right_distrib_of_nonneg_of_ne_top hαE_nonneg hαE_ne_top _ _
        _ = αE * f x + (g (y - x) : EReal) := by
          rw [htransport, mul_comm]
        _ ≤ αE * f y := by
          simpa [αE, ge_iff_le] using h
    have hdiv : f x + transported ≤ (αE * f y) / αE := by
      exact (EReal.le_div_iff_mul_le hαE_pos hαE_ne_top).2 hscaled
    have hcancel : (αE * f y) / αE = f y := by
      have hcancel' : f y * αE / ((1 : EReal) * αE) = f y / (1 : EReal) :=
        EReal.mul_div_mul_cancel hαE_ne_bot hαE_ne_top hαE_ne_zero
      simpa [mul_comm, one_mul, div_one] using hcancel'
    simpa [transported, ge_iff_le, hcancel] using hdiv
  · intro h
    -- Multiply the unscaled inequality by `α` and simplify the transported dual term.
    have hscaled : (f x + transported) * αE ≤ f y * αE := by
      exact mul_le_mul_of_nonneg_right (by simpa [transported, ge_iff_le] using h) hαE_nonneg
    have hrewritten : αE * f x + (g (y - x) : EReal) ≤ αE * f y := by
      calc
        αE * f x + (g (y - x) : EReal) = f x * αE + transported * αE := by
          rw [mul_comm αE (f x), ← htransport]
        _ = (f x + transported) * αE := by
          symm
          exact EReal.right_distrib_of_nonneg_of_ne_top hαE_nonneg hαE_ne_top _ _
        _ ≤ f y * αE := hscaled
        _ = αE * f y := by
          rw [mul_comm]
    simpa [αE, ge_iff_le] using hrewritten

-- Proof sketch: rewrite both sides using `mem_subdifferential` and `is_subgradient_at`; the
-- domain clause is transported by `effective_domain_pos_real_mul`, and the supporting inequality
-- is equivalent after dividing by the positive scalar `α`.
/-- For a positive real scalar `α`, membership in the subdifferential of `α f` is equivalent
to membership in the subdifferential of `f` after inverse scalar transport of the dual vector. -/
theorem mem_subdifferential_pos_real_mul_iff
    (f : E → EReal) (α : ℝ) (hα : 0 < α) (x : E) (g : Module.Dual ℝ E) :
    g ∈ ∂ (((α : EReal) • f))(x) ↔ α⁻¹ • g ∈ ∂ f(x) := by
  change g ∈ subdifferential (fun y ↦ (α : EReal) * f y) x ↔ α⁻¹ • g ∈ ∂ f(x)
  rw [mem_subdifferential, mem_subdifferential]
  rw [is_subgradient_at_iff_forall_mem_effective_domain,
    is_subgradient_at_iff_forall_mem_effective_domain]
  constructor
  · rintro ⟨hx, hg⟩
    refine ⟨?_, ?_⟩
    · -- Transport the base-point domain condition through positive scaling.
      simpa [effective_domain_pos_real_mul f α hα] using hx
    · intro y hy
      have hyScaled : y ∈ effective_domain (fun z ↦ (α : EReal) * f z) := by
        simpa [effective_domain_pos_real_mul f α hα] using hy
      -- Rewrite the scaled support inequality in the unscaled owner form.
      exact (supportInequality_pos_real_mul_iff f α hα).1 (hg y hyScaled)
  · rintro ⟨hx, hg⟩
    refine ⟨?_, ?_⟩
    · -- The same domain transport closes the reverse implication.
      simpa [effective_domain_pos_real_mul f α hα] using hx
    · intro y hy
      have hyUnscaled : y ∈ effective_domain f := by
        simpa [effective_domain_pos_real_mul f α hα] using hy
      -- Push the owner-level inequality forward by multiplying through by `α`.
      exact (supportInequality_pos_real_mul_iff f α hα).2 (hg y hyUnscaled)

-- Proof sketch: extensionality on `g`; rewrite membership in the scaled set with the canonical
-- pointwise-scalar lemma `Set.mem_smul_set_iff_inv_smul_mem₀`, then apply the owner-level
-- equivalence `mem_subdifferential_pos_real_mul_iff`. No extra domain/properness assumptions are
-- needed in the public theorem because positive scaling preserves the effective domain, so both
-- sides are empty whenever `x ∉ effective_domain f`.
/-- For `α > 0`, scaling an extended-real-valued function `f` by `α` scales its algebraic
subdifferential at every point `x` by the same scalar. No convexity or properness assumption is
needed: outside the effective domain both subdifferentials are empty. -/
theorem subdifferential_pos_real_mul (f : E → EReal) (α : ℝ) (hα : 0 < α) (x : E) :
    ∂ (((α : EReal) • f))(x) = α • ∂ f(x) := by
  ext g
  -- Rewrite pointwise scalar-set membership into the inverse-scaled owner predicate.
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (ne_of_gt hα)]
  -- The private owner-level equivalence matches the function-side pointwise scaling exactly.
  simpa [Pi.smul_apply, smul_eq_mul] using mem_subdifferential_pos_real_mul_iff f α hα x g

end
