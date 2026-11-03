/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Field.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GlobalSections.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization

/-!
# Global sections of algebraic spaces over a field

The ring `Γ(X, 𝒪_X)` of an algebraic space over `Spec k` carries a canonical
`k`-algebra structure, obtained by lifting the atlas structure morphism through
the presentation equalizer.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {k : Type u} [Field k] (X : AlgebraicSpace (Spec (of k)))

end AlgebraicGeometry.AlgebraicSpace

