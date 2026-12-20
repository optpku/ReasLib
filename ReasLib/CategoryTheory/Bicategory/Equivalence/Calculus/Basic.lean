/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Bicategory.Equivalence.Calculus.Equality
import Mathlib.Tactic.CrossRefAttribute

/-!
# Basic bicategorical equivalence calculus

This leaf owns operations intrinsic to one bicategorical equivalence: canonical
adjointification, reversal, and passage to the bicategory of adjunctions.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

namespace Bicategory.Equivalence

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {x y : B}

/-- Canonically adjust a candidate unit so that it is compatible with a supplied invertible
counit. This is the unit-preserving counterpart to mathlib's `Bicategory.adjointifyCounit`,
obtained by applying that construction to the reversed pair. -/
@[stacks 0040 "adjointify the unit of bicategorical quasi-inverse data"]
def adjointifyUnit {f : x ⟶ y} {g : y ⟶ x}
    (η : 𝟙 x ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 y) :
    𝟙 x ≅ f ≫ g :=
  (Bicategory.adjointifyCounit ε.symm η.symm).symm

namespace Implementation

end Implementation

/-- The adjunction underlying a bicategorical equivalence. This forgets only that its unit and
counit are invertible; the `1`-morphisms and coherence cells are unchanged. -/
@[stacks 0040 "underlying adjunction of a bicategorical equivalence"]
def toAdjunction (e : x ≌ y) : e.hom ⊣ e.inv where
  unit := e.unit.hom
  counit := e.counit.hom
  left_triangle := e.left_triangle_hom
  right_triangle := e.right_triangle_hom

/-- Regard a bicategorical equivalence as a `1`-morphism in the bicategory of adjunctions.

This is the canonical comparison layer for pseudofunctoriality of equivalences: a general
pseudofunctor preserves identity and composition only up to invertible mate transformations,
which are precisely the `2`-isomorphisms of `Bicategory.Adj`. -/
@[stacks 0040 "adjunction-bicategory morphism of a bicategorical equivalence"]
def toAdjHom (e : x ≌ y) :
    Bicategory.Adj.mk x ⟶ Bicategory.Adj.mk y :=
  ⟨e.toAdjunction⟩

end Bicategory.Equivalence

end CategoryTheory
