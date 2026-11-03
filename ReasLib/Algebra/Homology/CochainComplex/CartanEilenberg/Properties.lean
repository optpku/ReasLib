/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Computations
public import ReasLib.Algebra.Homology.HomologicalComplex.CanonicalRows
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Support

@[expose] public section

/-!
# Properties of Cartan--Eilenberg Resolutions

This module exposes the boundedness, exactness, injectivity, and support
properties of the columns of a Cartan--Eilenberg resolution.
-/

open CategoryTheory Limits HomologicalComplex₂

noncomputable section

universe v u

namespace CochainComplex.CartanEilenbergResolution

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K : CochainComplex.Plus A}

end CochainComplex.CartanEilenbergResolution
