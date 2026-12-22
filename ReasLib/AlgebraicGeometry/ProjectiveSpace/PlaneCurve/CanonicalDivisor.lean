/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.PlaneCurve.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.FunctionField.Meromorphic
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.OpenSubset
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derivation.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ClassGroup
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.OrderOfVanishing.MeromorphicSection
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.MeromorphicSection
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials.Stalk

/-!
# The divisor of the canonical rational differential on a normalized plane curve

The standard coordinates determine a rational differential on the normalization.
Its generic stalk extends to a global meromorphic differential, whose intrinsic
orders of vanishing define a Weil divisor.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.PlaneCurve

/-- The inverse-image structure sheaf map of the structure morphism of `C`. -/
abbrev abstractCurveStructureSheafHom {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] :=
  RingedSpace.Hom.inverseImageStructureSheafHomComm
    (abstractCurve d F hF).hom.toShHom

/-- `abstractCurveStructureSheafHom` is the inverse-image structure map of `C ⟶ Spec k`. -/
theorem abstractCurveStructureSheafHom_eq {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] :
    abstractCurveStructureSheafHom d F hF =
      RingedSpace.Hom.inverseImageStructureSheafHomComm
        (abstractCurve d F hF).hom.toShHom := rfl

end AlgebraicGeometry.ProjectiveSpace.PlaneCurve
