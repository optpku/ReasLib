/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.GradedObject
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Presentation

/-!
# Twisting comparisons for relative projective spectra

This file packages the comparison between relative projective-spectrum presentations whose
graded algebras differ by integral tensor powers of an invertible module.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {S X Y : Scheme.{u}} {p : X ⟶ S} {p' : Y ⟶ S}

/-- The pullback of a degree-`n` relative-Proj twist along a scheme isomorphism. -/
abbrev pulledBackTwistPiece
    (P' : RelativeProjPresentation p') (iso : X ≅ Y) (n : ℤ) : X.Modules :=
  (Scheme.Modules.pullback iso.hom).obj (P'.twist n)

/-- Sections of a pulled-back relative-Proj twist on an object of the source site. -/
abbrev pulledBackTwistSection
    (P' : RelativeProjPresentation p') (iso : X ≅ Y) (n : ℤ) (U : (Opens X)ᵒᵖ) :=
  (pulledBackTwistPiece P' iso n).val.obj U

/-- Sections of a pulled-back relative-Proj twist over the inverse image of a base open. -/
abbrev pulledBackTwistOpenSections
    (P' : RelativeProjPresentation p') (iso : X ≅ Y) (n : ℤ) (V : Opens S) :
    AddCommGrpCat :=
  RingedSpace.moduleSectionsOnOpen (pulledBackTwistPiece P' iso n) (p ⁻¹ᵁ V)

namespace RelativeProjPresentationTwist

end RelativeProjPresentationTwist

namespace RelativeProjPresentationTwistComparison

/-- The pulled-back twist family viewed as an integer-graded object. -/
abbrev pulledBackTwistGraded
    {P' : RelativeProjPresentation p'} (iso : X ≅ Y) :
    CategoryTheory.GradedObject ℤ X.Modules :=
  fun n ↦ pulledBackTwistPiece P' iso n

end RelativeProjPresentationTwistComparison

end AlgebraicGeometry.Scheme.Hom
