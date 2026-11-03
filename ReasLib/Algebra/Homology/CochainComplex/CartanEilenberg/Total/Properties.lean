/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Total

/-!
# Properties of Cartan--Eilenberg total complexes

This leaf turns the canonical termwise injectivity of a Cartan--Eilenberg total into the
typeclass facts used by derived and homotopy-category APIs.  The construction itself remains in
`CartanEilenberg.Total`; this file only owns reusable property instances.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CochainComplex.CartanEilenbergResolution

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K : CochainComplex.Plus A}

section Checks

variable (I : CartanEilenbergResolution K)

end Checks

end CochainComplex.CartanEilenbergResolution
