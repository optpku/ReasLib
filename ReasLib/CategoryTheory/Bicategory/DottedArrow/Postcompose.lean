/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Construction
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Postcompose

/-!
# Postcomposing dotted arrows

A dotted arrow over a pseudopullback cone comes with invertible 2-cells comparing its composites
with the legs of the cone and the original cospan. When a square on the right is specified by an
invertible 2-cell, the dotted arrow can be composed with the top edge of that square. This module
constructs the two comparison isomorphisms for the resulting outer rectangle by whiskering the
original comparisons and using the associator and the 2-cell of the square.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

namespace DottedArrow

section Postcompose

variable {T X' Y' X Y : B} {y : T ⟶ Y'} {p : X' ⟶ Y'}
variable {S : Bicategory.PseudoPullbackCone y p}
variable {q : X' ⟶ X} {g : Y' ⟶ Y} {f : X ⟶ Y}

section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/-- The upper-left comparison of a postcomposed dotted arrow. -/
private def postcomposeLeftIso (A : DottedArrow S) :
    S.fst ≫ (A.arrow ≫ q) ≅ S.snd ≫ q :=
  (α_ S.fst A.arrow q).symm ≪≫ whiskerRightIso A.left q

/-- The lower-right comparison of a postcomposed dotted arrow. -/
private def postcomposeRightIso (φ : p ≫ g ≅ q ≫ f) (A : DottedArrow S) :
    y ≫ g ≅ (A.arrow ≫ q) ≫ f :=
  whiskerRightIso A.right g ≪≫ α_ A.arrow p g ≪≫
    whiskerLeftIso A.arrow φ ≪≫ (α_ A.arrow q f).symm

/- Proof strategy: expand `postcomposeLeftIso`, `postcomposeRightIso`, and
`Bicategory.PseudoPullbackCone.postcompose`; rewrite the central part with `A.comm`, then use
associator naturality, `Bicategory.whisker_exchange_assoc`, and bicategorical coherence to match
the two explicit outer-rectangle composites. -/

end Implementation

end

/- The concrete postcomposition functor is preferable to a bare existential equivalence:
`Functor.IsEquivalence` is mathlib's canonical property and yields a bundled equivalence through
`Functor.asEquivalence`. No stronger ambient pullback assumption is introduced: local
groupoidality is exactly the source's `(2,1)` hypothesis, and finality is imposed only on the
specified right square. -/

/- Proof strategy: apply `Bicategory.isBiterminal_iff_existsUnique_hom₂` to the pith of the right square. For an
outer dotted arrow, its right triangle defines a square over `f, g`; the unique morphism to the
final square reconstructs a source dotted arrow, and local groupoidality makes both comparison
`2`-cells invertible. The same uniqueness descends morphisms and proves full faithfulness; the
reconstruction proves essential surjectivity, which `Functor.IsEquivalence.mk` packages into the
claimed instance. -/

end Postcompose

end DottedArrow

end CategoryTheory
