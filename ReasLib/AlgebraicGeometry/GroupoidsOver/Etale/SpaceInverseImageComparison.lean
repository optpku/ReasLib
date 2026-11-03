/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Topos
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.SpacePushforward

/-!
# Inverse-image comparison for algebraic-space legs

A 2-commutative triangle of categories fibred in groupoids with algebraic-space
legs induces a comparison of small étale inverse images. It is the adjunct of
the restricted unit, transported along the 2-cell and the big/small pushforward
identification.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open FiberedCategoryOver.Groupoids
open AlgebraicGeometry.AlgebraicSpace
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

variable {X : GroupoidsOver S}
variable {U V : AlgebraicSpace S} (a : U ⟶ V)

variable [HasWeakSheafify X.etaleTopology (Type (u + 1))]

end AlgebraicGeometry.GroupoidsOver
