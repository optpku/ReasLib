/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.CategoryTheory.Whiskering
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf

/-!
# The site of locally Noetherian schemes over a base

For a base scheme `S`, locally Noetherian schemes over `S` form a full subcategory of
`Over S`. Each standard Grothendieck topology on `Over S` restricts along the
inclusion to this subcategory. Set-valued presheaves restrict by precomposition
with the opposite of the inclusion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty CategoryTheory.Limits

namespace AlgebraicGeometry

end AlgebraicGeometry

open AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry.Scheme.Over

/-- Locally Noetherian schemes over a base scheme `S`. -/
def locallyNoetherian (S : Scheme.{u}) : ObjectProperty (Over S) :=
  fun X ↦ IsLocallyNoetherian X.left

end AlgebraicGeometry.Scheme.Over

namespace AlgebraicGeometry

end AlgebraicGeometry

namespace AlgebraicGeometry.StandardTopology

open Scheme.Over

/-- The standard Grothendieck topology restricted to locally Noetherian
schemes over `S`. -/
abbrev locallyNoetherianTopology (τ : StandardTopology) (S : Scheme.{u}) :
    GrothendieckTopology (locallyNoetherian S).FullSubcategory :=
  (locallyNoetherian S).ι.restrictedTopology (τ.overTopology S)

/-- Restriction of a set-valued presheaf on `Over S` along the inclusion of
locally Noetherian schemes over `S`. -/
def restrictPresheaf (S : Scheme.{u}) :
    ((Over S)ᵒᵖ ⥤ Type (u + 1)) ⥤
      ((locallyNoetherian S).FullSubcategoryᵒᵖ ⥤ Type (u + 1)) :=
  (Functor.whiskeringLeft _ _ _).obj (locallyNoetherian S).ι.op

end AlgebraicGeometry.StandardTopology
