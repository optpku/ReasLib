/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.Divisor
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.RelativeRepresentability
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField.Units
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Restrict
public import ReasLib.CategoryTheory.Limits.Shapes.Pullback.Graph
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary

/-!
# Projective-line maps from units on open subschemes

A unit in the ring of sections over an open subscheme of a scheme over `S` gives a morphism
into the affine line over the integers. Composing with the standard affine chart gives a
morphism into the projective line over the integers. Together with the structure morphism
to `S`, this defines `RationalFunctionGraph.sectionMap` into the relative projective line
`ProjectiveSpace 1 S`.
-/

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
