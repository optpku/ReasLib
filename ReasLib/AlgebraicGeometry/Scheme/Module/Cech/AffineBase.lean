/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import ReasLib.Algebra.Homology.HomologicalComplex.Flat
public import ReasLib.Algebra.Homology.HomologicalComplex.KFlat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Sections
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.Coefficients
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Cover
public import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
# Čech cochains over an affine base

For a morphism `f : X ⟶ Spec A` and a family of opens of `X`,
`rowOverSpecFunctor` forms an integer-graded Čech complex of `A`-modules from a
module over the inverse-image structure sheaf. The scalar action on the Čech
sections uses the identification of the global sections of `Spec A` with `A`.
`rowOverSpec` applies this construction to an `𝒪_X`-module by restricting its
scalars along `f`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleCech

variable {A : Type u} [CommRing A] {X : _root_.AlgebraicGeometry.Scheme.{u}}

/-- The integer-graded, `A`-linear Čech-row functor on modules over
`f⁻¹𝒪_(Spec A)`. -/
abbrev rowOverSpecFunctor (f : X ⟶ Spec (CommRingCat.of A)) {ι : Type u}
    (U : ι → X.Opens) :
    (relativeSpace f.toShHom).Modules ⥤ CochainComplex (ModuleCat.{u} A) ℤ :=
  RingedSpace.ModuleCech.extended (relativeSpace f.toShHom) U ⋙
    ((RingedSpace.moduleSectionsRestrictionFunctor.{u, u, u}
      (relativeSpaceMap f.toShHom) ⊤).mapHomologicalComplex
      (ComplexShape.up ℤ)) ⋙
    ((ModuleCat.restrictScalars.{u, u, u}
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv).hom).mapHomologicalComplex
      (ComplexShape.up ℤ))

/-- The integer-graded Čech row of a module on `X`, regarded as a complex of `A`-modules
through a morphism `f : X ⟶ Spec A`. -/
abbrev rowOverSpec (f : X ⟶ Spec (CommRingCat.of A)) {ι : Type u}
    (U : ι → X.Opens) (F : X.Modules) : CochainComplex (ModuleCat.{u} A) ℤ :=
  (rowOverSpecFunctor f U).obj (SheafOfModules.relativeModule F f.toShHom)

end AlgebraicGeometry.Scheme.ModuleCech
