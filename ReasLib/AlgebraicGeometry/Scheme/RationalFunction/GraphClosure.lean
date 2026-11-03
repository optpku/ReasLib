/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.Divisor
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.MorphismProperties
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.RelativeRepresentability
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField.Units
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Section
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RationalFunctionGraph

variable {S : Scheme.{u}} (X : Over S) (U : X.left.Opens) (s : Γ(X.left, U)ˣ)

/-- The affine-line morphism whose coordinate is the section `s` on `U`. -/
noncomputable def affineMap :
    U.toScheme ⟶ ProjectiveLine.affineLine (ULift.{u} ℤ) :=
  AffineSpace.homOfVector (specULiftZIsTerminal.from U.toScheme)
    (fun _ ↦ U.topIso.inv (s : Γ(X.left, U)))

/-- The morphism from `U` to the integral projective line obtained through its `X`-chart. -/
noncomputable def integralSection :
    U.toScheme ⟶ ProjectiveLine.scheme (ULift.{u} ℤ) :=
  affineMap X U s ≫
    (ProjectiveSpace.CoordinateChart.iso (R := ULift.{u} ℤ) 1 0).inv ≫
    (ProjectiveLine.chartX (ULift.{u} ℤ)).ι

/-- The morphism from `U` to the relative projective line whose affine coordinate is `s`. -/
noncomputable def sectionMap : U.toScheme ⟶ ProjectiveSpace 1 S :=
  pullback.lift (U.ι ≫ X.hom)
    (integralSection X U s) (Subsingleton.elim _ _)

end AlgebraicGeometry.RationalFunctionGraph
