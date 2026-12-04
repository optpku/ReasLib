/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Siyuan Shao, Weiran Shi, Yunxi Duan, Zaiwen Wen
-/

module

public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Data.EReal.Supremum

/-!
# Positive-scalar Fenchel conjugate identities

Positive scaling of an extended-real-valued function rescales its conjugate and its dual
argument. Combining this with inverse scaling of the primal argument leaves the dual argument
unchanged. The corresponding identities also hold for primal conjugates on real inner product
spaces.
-/

universe u

@[expose] public section

section Dual

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-! Rescaling an algebraic dual vector by the reciprocal of a positive scalar. -/
lemma erealDualPairing_eq_posMul_invSmulPairing
    (α : ℝ) (hα : 0 < α) (y : Module.Dual ℝ E) (x : E) :
    (y x : EReal) = (α : EReal) * ((((1 / α) • y) x : ℝ) : EReal) := by
  symm
  calc
    (α : EReal) * ((((1 / α) • y) x : ℝ) : EReal)
        = ((α * (((1 / α) • y) x : ℝ) : ℝ) : EReal) := by
            rw [← EReal.coe_mul]
    _ = (y x : EReal) := by
          congr 1
          simp [LinearMap.smul_apply, smul_eq_mul, one_div, hα.ne']

/-! Evaluation of a dual vector on a scaled vector factors through the scalar. -/
lemma erealDualPairing_smul_eq_posMulPairing
    (α : ℝ) (y : Module.Dual ℝ E) (x : E) :
    (y (α • x) : EReal) = (α : EReal) * (y x : EReal) := by
  calc
    (y (α • x) : EReal) = ((α * y x : ℝ) : EReal) := by
        congr 1
        rw [y.map_smul, smul_eq_mul]
    _ = (α : EReal) * (y x : EReal) := by
          rw [EReal.coe_mul]

/-! Inverse scalar reparametrization preserves the range of an `EReal`-valued function. -/
lemma range_comp_invSmul (α : ℝ) (hα0 : α ≠ 0) (ψ : E → EReal) :
    Set.range (fun x : E ↦ ψ ((1 / α) • x)) = Set.range ψ := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(1 / α) • x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨α • x, ?_⟩
    have hInv : (1 / α) • (α • x) = x := by
      simpa [one_div, smul_smul] using (inv_smul_smul₀ hα0 x)
    simpa [one_div] using congrArg ψ hInv

/-- Scaling an extended-real-valued function by a strictly positive real scalar scales its
Fenchel conjugate by the same scalar and rescales the dual argument by the reciprocal. -/
theorem conjugate_function_pos_real_mul
    (f : E → EReal) (α : ℝ) (hα : 0 < α) :
    conjugate_function (fun x ↦ (α : EReal) * f x) =
      fun y ↦ (α : EReal) * conjugate_function f ((1 / α) • y) := by
  funext y
  rw [conjugate_function_apply, conjugate_function_apply]
  -- Rewrite each Fenchel integrand into a positive scalar times the original conjugate integrand.
  have hIntegrand :
      (fun x : E ↦ (y x : EReal) - (α : EReal) * f x) =
        fun x : E ↦ (α : EReal) * (((((1 / α) • y) x : ℝ) : EReal) - f x) := by
    funext x
    calc
      (y x : EReal) - (α : EReal) * f x
          = (α : EReal) * ((((1 / α) • y) x : ℝ) : EReal) - (α : EReal) * f x := by
              apply congrArg (fun z : EReal ↦ z - (α : EReal) * f x)
              symm
              rw [← EReal.coe_mul]
              congr 1
              simp [LinearMap.smul_apply, smul_eq_mul, one_div, hα.ne']
      _ = (α : EReal) * (((((1 / α) • y) x : ℝ) : EReal) - f x) := by
            exact (EReal.mul_sub_of_nonneg_of_ne_top
              (by exact_mod_cast hα.le) (EReal.coe_ne_top α)).symm
  -- Pull the positive scalar through the supremum using the reusable order-isomorphism lemma.
  rw [hIntegrand, erealPosMul_sSup_range α hα]

/-- For a strictly positive real scalar `α`, the Fenchel conjugate of
`x ↦ α * f ((1 / α) • x)` is `y ↦ α * conjugate_function f y`. -/
theorem conjugate_function_pos_real_precomp_inv_smul
    (f : E → EReal) (α : ℝ) (hα : 0 < α) :
    conjugate_function (fun x ↦ (α : EReal) * f ((1 / α) • x)) =
      fun y ↦ (α : EReal) * conjugate_function f y := by
  funext y
  rw [conjugate_function_apply, conjugate_function_apply]
  -- Change variables on the indexing set first, then normalize the pairing.
  have hSurj : Function.Surjective (fun x : E ↦ (1 / α) • x) := by
    intro x
    refine ⟨α • x, ?_⟩
    simpa [one_div] using inv_smul_smul₀ hα.ne' x
  have hRange :
      Set.range (fun x : E ↦ (y x : EReal) - (α : EReal) * f ((1 / α) • x)) =
        Set.range (fun u : E ↦ (y (α • u) : EReal) - (α : EReal) * f u) := by
    calc
      Set.range (fun x : E ↦ (y x : EReal) - (α : EReal) * f ((1 / α) • x))
          = Set.range
              (fun x : E ↦ ((fun u : E ↦ (y (α • u) : EReal) - (α : EReal) * f u)
                ((1 / α) • x))) := by
                  congr 1
                  funext x
                  simp [one_div, smul_inv_smul₀ hα.ne']
      _ = Set.range (fun u : E ↦ (y (α • u) : EReal) - (α : EReal) * f u) := by
            simpa only [Function.comp_def] using
              (hSurj.range_comp
                (fun u : E ↦ (y (α • u) : EReal) - (α : EReal) * f u))
  have hIntegrand :
      (fun u : E ↦ (y (α • u) : EReal) - (α : EReal) * f u) =
        fun u : E ↦ (α : EReal) * ((y u : EReal) - f u) := by
    funext u
    calc
      (y (α • u) : EReal) - (α : EReal) * f u
          = (α : EReal) * (y u : EReal) - (α : EReal) * f u := by
              congr 1
              rw [y.map_smul, smul_eq_mul, EReal.coe_mul]
      _ = (α : EReal) * ((y u : EReal) - f u) := by
            exact (EReal.mul_sub_of_nonneg_of_ne_top
              (by exact_mod_cast hα.le) (EReal.coe_ne_top α)).symm
  -- After the substitution, the same positive-scalar supremum factorization finishes the proof.
  rw [hRange, hIntegrand, erealPosMul_sSup_range α hα]

/-! The two positive-scaling identities for Fenchel conjugates as one conjunction. -/
theorem conjugate_function_pos_real_scaling
    (f : E → EReal) (α : ℝ) (hα : 0 < α) :
    (conjugate_function (fun x ↦ (α : EReal) * f x) =
        fun y ↦ (α : EReal) * conjugate_function f ((1 / α) • y)) ∧
      (conjugate_function (fun x ↦ (α : EReal) * f ((1 / α) • x)) =
        fun y ↦ (α : EReal) * conjugate_function f y) := by
  constructor
  · exact conjugate_function_pos_real_mul f α hα
  · exact conjugate_function_pos_real_precomp_inv_smul f α hα

end Dual

section Primal

open InnerProductSpace (toDualMap)
open scoped Pointwise

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a real inner product space, scaling a function by a strictly positive real scalar
scales its primal Fenchel conjugate and rescales the conjugate argument by the reciprocal. -/
theorem conjugate_function_primal_pos_real_mul
    (f : E → EReal) (α : ℝ) (hα : 0 < α) :
    conjugate_function_primal ((α : EReal) • f) =
      fun y ↦ (α : EReal) * conjugate_function_primal f ((1 / α) • y) := by
  funext y
  simpa [conjugate_function_primal_apply, Pi.smul_apply, smul_eq_mul] using!
    congrFun (conjugate_function_pos_real_mul f α hα) (toDualMap ℝ E y)

/-- On a real inner product space, the primal Fenchel conjugate of
`x ↦ α * f ((1 / α) • x)`, for `α > 0`, is `y ↦ α * conjugate_function_primal f y`. -/
theorem conjugate_function_primal_pos_real_precomp_inv_smul
    (f : E → EReal) (α : ℝ) (hα : 0 < α) :
    conjugate_function_primal (fun x ↦ (α : EReal) * f ((1 / α) • x)) =
      fun y ↦ (α : EReal) * conjugate_function_primal f y := by
  funext y
  simpa [conjugate_function_primal_apply] using
    congrFun (conjugate_function_pos_real_precomp_inv_smul f α hα) (toDualMap ℝ E y)

end Primal
