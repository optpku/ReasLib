/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Rows.Naturality
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Augmentation
public import ReasLib.Algebra.Homology.HomologicalComplex.CanonicalRows
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Support
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology
public import ReasLib.Algebra.Homology.HomologicalComplex.DifferentialRescale
public import Mathlib.CategoryTheory.Center.Linear
public import ReasLib.Algebra.Homology.HomologicalComplex.DoubleComplex.PreservesHomology
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Pages

/-!
# Functorial row homology of Cartan--Eilenberg resolutions

The rows of a Cartan--Eilenberg resolution have injective cycles and boundaries.  Consequently,
every additive functor preserves their homology even when it does not preserve arbitrary
homology.  This file packages that comparison and identifies the second page-one complex with
the mapped injective resolution of the source homology object, including its sign rescaling.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomologicalComplex₂

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable {K : CochainComplex.Plus A}

/-- The chosen homology resolution after applying an additive functor termwise. -/
abbrev Row.resolutionComplex
    (I : CartanEilenbergResolution K) (F : A ⥤ B) [F.Additive] (q : ℤ) :
    CochainComplex B ℤ :=
  (F.mapHomologicalComplex (up ℤ)).obj (I.homologyResolution q).cochainComplex

namespace Second.PageOne

end Second.PageOne

namespace Second.PageTwo

end Second.PageTwo

end CochainComplex.CartanEilenbergResolution
