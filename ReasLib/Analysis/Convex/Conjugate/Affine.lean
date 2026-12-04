/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen, Siyuan Shao, Yunxi Duan
-/

module

public import ReasLib.Analysis.Convex.Conjugate
public import Mathlib.Tactic.Ring

/-!
# Fenchel conjugation under affine changes

An affine change of primal variables transports the dual argument by the inverse
dual map and adds a real correction. The coordinate formulas cover translations,
linear tilts, constants, and normalization by the value at a base point. The
conjugate of a real affine function is a shifted indicator of the singleton
containing its slope.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 12, 13, 21, and 23.
-/

@[expose] public section

universe u v

variable {V : Type u} {E : Type v}
variable [AddCommGroup V] [Module ℝ V]
variable [AddCommGroup E] [Module ℝ E]

/-- The Fenchel integrand of an affine precomposition and affine perturbation equals the
integrand at the inverse dual transport plus the finite correction `y a - c - b a`. -/
private lemma affineChangeIntegrand_eq_core_addConstant
    (f : E → EReal) (A : V ≃ₗ[ℝ] E) (a : V) (b y : Module.Dual ℝ V) (c : ℝ) (x : V) :
    (y x : EReal) - (f (A (x - a)) + (b x : EReal) + (c : EReal)) =
      (((A.dualMap.symm (y - b)) (A (x - a)) : ℝ) : EReal) - f (A (x - a)) +
        ((y a - c - b a : ℝ) : EReal) := by
  let z : E := A (x - a)
  have hPairing :
      (A.dualMap.symm (y - b)) z + (y a - c - b a) = y x - b x - c := by
    -- Evaluate the inverse-transpose term on `z = A (x - a)` and simplify the real arithmetic.
    calc
      (A.dualMap.symm (y - b)) z + (y a - c - b a)
          = ((y - b) (x - a)) + (y a - c - b a) := by
              rw [LinearEquiv.dualMap_symm, LinearEquiv.dualMap_apply]
              simp [z]
      _ = (y (x - a) - b (x - a)) + (y a - c - b a) := by
            rfl
      _ = ((y x - y a) - (b x - b a)) + (y a - c - b a) := by
            rw [show y (x - a) = y x - y a by simp]
            rw [show b (x - a) = b x - b a by simp]
      _ = y x - b x - c := by
            ring
  have hCast :
      (((A.dualMap.symm (y - b)) z : ℝ) : EReal) + ((y a - c - b a : ℝ) : EReal) =
        ((y x - b x - c : ℝ) : EReal) := by
    -- Package the real identity into a single `EReal` cast.
    rw [← EReal.coe_add]
    exact congrArg (fun t : ℝ ↦ (t : EReal)) hPairing
  -- Isolate the only non-finite term `f z`, then use the casted real identity above.
  calc
    (y x : EReal) - (f z + (b x : EReal) + (c : EReal))
        = (((y x - b x - c : ℝ) : EReal)) - f z := by
            calc
              (y x : EReal) - (f z + (b x : EReal) + (c : EReal))
                  = (y x : EReal) - (f z + ((b x + c : ℝ) : EReal)) := by
                      rw [add_assoc, ← EReal.coe_add]
              _ = ((y x : EReal) - ((b x + c : ℝ) : EReal)) - f z := by
                    have hneg :
                        -(f z + ((b x + c : ℝ) : EReal)) =
                          -f z - ((b x + c : ℝ) : EReal) := by
                      rw [EReal.neg_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))]
                    rw [sub_eq_add_neg, hneg]
                    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
                    simp [add_assoc, add_comm]
              _ = (((y x - b x - c : ℝ) : EReal)) - f z := by
                    rw [← EReal.coe_sub]
                    congr 1
                    ring
    _ = (((A.dualMap.symm (y - b)) z : ℝ) : EReal) - f z + ((y a - c - b a : ℝ) : EReal) := by
          calc
            (((y x - b x - c : ℝ) : EReal)) - f z
                = ((((A.dualMap.symm (y - b)) z : ℝ) : EReal) +
                    ((y a - c - b a : ℝ) : EReal)) - f z := by
                      rw [hCast]
            _ = (((A.dualMap.symm (y - b)) z : ℝ) : EReal) - f z +
                  ((y a - c - b a : ℝ) : EReal) := by
                    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- The Fenchel conjugate of an affine precomposition and affine perturbation is the conjugate
at the inverse dual transport, shifted by `y a - c - b a`. -/
theorem conjugate_function_affine_change_of_variables
    (f : E → EReal) (A : V ≃ₗ[ℝ] E) (a : V) (b : Module.Dual ℝ V) (c : ℝ) :
    conjugate_function (fun x : V ↦ f (A (x - a)) + (b x : EReal) + (c : EReal)) =
      fun y ↦
        conjugate_function f (A.dualMap.symm (y - b)) +
          ((y a - c - b a : ℝ) : EReal) := by
  funext y
  let K : ℝ := y a - c - b a
  let core : E → EReal := fun z ↦ ((A.dualMap.symm (y - b) z : ℝ) : EReal) - f z
  -- Expand both conjugates into indexed suprema so the substitution acts on the index.
  rw [conjugate_function_apply, conjugate_function_apply, sSup_range, sSup_range]
  have hIntegrand :
      (fun x : V ↦ (y x : EReal) - (f (A (x - a)) + (b x : EReal) + (c : EReal))) =
        fun x : V ↦ core (A (x - a)) + (K : EReal) := by
    -- Normalize each integrand to the change-of-variables core plus the affine constant.
    funext x
    simpa [core, K] using affineChangeIntegrand_eq_core_addConstant f A a b y c x
  -- Transport the supremum along `x ↦ A (x - a)` and then extract the constant `K`.
  rw [hIntegrand]
  rw [show (⨆ x : V, core (A (x - a)) + (K : EReal)) =
      ⨆ z : E, core z + (K : EReal) from
    Equiv.iSup_comp (g := fun z ↦ core z + (K : EReal))
      ((Equiv.subRight a).trans A.toEquiv)]
  rw [iSup_addRightEReal K core]

/-- Evaluating the Fenchel conjugate of an affine precomposition and affine perturbation at a
dual vector gives the conjugate at the inverse dual transport plus `y a - c - b a`. -/
@[simp] theorem conjugate_function_affine_change_of_variables_apply
    (f : E → EReal) (A : V ≃ₗ[ℝ] E) (a : V) (b y : Module.Dual ℝ V) (c : ℝ) :
    conjugate_function (fun x : V ↦ f (A (x - a)) + (b x : EReal) + (c : EReal)) y =
      conjugate_function f (A.dualMap.symm (y - b)) +
        ((y a - c - b a : ℝ) : EReal) := by
  simpa using congrArg (fun g : Module.Dual ℝ V → EReal ↦ g y)
    (conjugate_function_affine_change_of_variables f A a b c)
