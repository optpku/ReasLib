/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Translation
public import ReasLib.Data.EReal.Infimum

/-!
# The convex bifunction adjoint

`Bifunction.adjoint` takes the extended-real infimum of a bifunction
after subtracting the decision-variable pairing and adding the
parameter pairing. Both pairings use the algebraic duals.

Translating the parameter by `u` subtracts its pairing with the
parameter dual variable from the adjoint value. Subtracting a
linear tilt in the decision variable adds the tilt to the
decision dual argument of the adjoint.
-/

@[expose] public section

namespace Bifunction

variable {U X : Type*} [AddCommGroup U] [Module ℝ U] [AddCommMonoid X] [Module ℝ X]

/-- The infimum defining the convex bifunction adjoint, evaluated on a pair of dual vectors. -/
noncomputable def adjoint (F : U → X → EReal) (q : Module.Dual ℝ X) (p : Module.Dual ℝ U) :
    EReal :=
  ⨅ z : U × X, F z.1 z.2 - q z.2 + p z.1

private theorem sub_sub_add_shift (t : EReal) (a b c d : ℝ) :
    t - a - b + c = (t - ((a + b : ℝ) : EReal) + ((d + c : ℝ) : EReal)) - d := by
  induction t using EReal.rec with
  | bot => simp
  | top => simp only [EReal.top_sub_coe, EReal.top_add_coe]
  | coe t => norm_cast; ring

/-- The adjoint integrand of a translated and tilted bifunction, after changing
the translated variable back to its original coordinate. -/
theorem adjointIntegrand_translateTilt (F : U → X → EReal) (u v : U) (y : X)
    (ℓ q : Module.Dual ℝ X) (p : Module.Dual ℝ U) :
    translateTilt F u ℓ v y - q y + p v =
      (F (u + v) y - ((ℓ + q) y : EReal) + p (u + v)) - p u := by
  rw [translateTilt, LinearMap.add_apply, map_add]
  exact sub_sub_add_shift _ _ _ _ _

/-- Translating the first argument shifts the dual value by the pairing with that
translation. Tilting the second argument translates its dual argument. -/
theorem adjoint_translateTilt (F : U → X → EReal) (u : U)
    (ℓ q : Module.Dual ℝ X) (p : Module.Dual ℝ U) :
    adjoint (translateTilt F u ℓ) q p = adjoint F (ℓ + q) p - p u := by
  let val : U × X → EReal := fun z => F z.1 z.2 - (ℓ + q) z.2 + p z.1
  let e : U × X ≃ U × X := (Equiv.addLeft u).prodCongr (Equiv.refl X)
  calc
    adjoint (translateTilt F u ℓ) q p =
        ⨅ z : U × X, (val (e z) - (p u : EReal)) := by
      apply iInf_congr
      rintro ⟨v, y⟩
      exact adjointIntegrand_translateTilt F u v y ℓ q p
    _ = ⨅ z : U × X, (val z - (p u : EReal)) :=
      e.iInf_comp (g := fun z => val z - (p u : EReal))
    _ = adjoint F (ℓ + q) p - p u := by
      simpa only [adjoint, val, sub_eq_add_neg, EReal.coe_neg] using
        (iInf_add_real_eq val (-p u)).symm

end Bifunction
