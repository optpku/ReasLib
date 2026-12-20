/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Local

/-!
# Local criteria for unramified morphisms

This file characterizes unramifiedness at a point using the residue-field fibre, stalks of
relative differentials, the cotangent space, and the induced extension of residue fields.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S) (x : X)

/-- The local residue criterion asserting equality of the extended maximal ideal with the
maximal ideal of the source stalk and that the induced residue-field extension is finite and
separable. -/
def MaximalIdealResidueFieldUnramifiedAtCriterion : Prop :=
  Ideal.map (CommRingCat.Hom.hom (f.stalkMap x))
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x))) =
    IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
    FiniteDimensional (S.residueField (f x)) (X.residueField x) ∧
    Algebra.IsSeparable (S.residueField (f x)) (X.residueField x)

/-- The maximal-ideal and residue-field criterion is the conjunction of maximal-ideal equality,
finite-dimensionality, and separability of the induced residue-field extension. -/
theorem maximalIdealResidueFieldUnramifiedAtCriterion_iff :
    MaximalIdealResidueFieldUnramifiedAtCriterion f x ↔
      Ideal.map (CommRingCat.Hom.hom (f.stalkMap x))
          (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x))) =
        IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
        FiniteDimensional (S.residueField (f x)) (X.residueField x) ∧
        Algebra.IsSeparable (S.residueField (f x)) (X.residueField x) :=
  Iff.rfl

namespace Scheme.Hom

end Scheme.Hom

end AlgebraicGeometry
