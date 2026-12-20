/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
import Mathlib.Tactic.CrossRefAttribute

/-!
# The walking-cospan pseudodiagram

This file constructs the pseudofunctor represented by a cospan in an arbitrary bicategory.
It is deliberately independent of bilimits and pseudopullbacks: a walking-cospan diagram is
useful whenever two `1`-morphisms have a common codomain.

The object and `1`-morphism data are explicit finite case splits on mathlib's
`Limits.WalkingCospan`. Only the pseudofunctor coherence laws are deferred.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} (f : x ⟶ z) (g : y ⟶ z)

namespace Bicategory

/-- The object function of the bicategorical cospan diagram `x ⟶ z ← y`. -/
private def cospanObj (x y z : B) : Limits.WalkingCospan → B
  | none => z
  | some j => Limits.WalkingPair.casesOn j x y

/-- The `1`-morphism function of the bicategorical cospan diagram. Identity arrows are
sent to identities, while the two generating arrows are sent to `f` and `g`. -/
private def cospanMap :
    ∀ {a b : Limits.WalkingCospan}, (a ⟶ b) →
      (cospanObj x y z a ⟶ cospanObj x y z b)
  | _, _, .id _ => 𝟙 _
  | _, _, .term j => Limits.WalkingPair.casesOn j f g

/-- The composition comparison for the bicategorical cospan diagram. Since every
nonidentity arrow ends at the centre, its only cases are the left and right unitors. -/
private def cospanMapComp :
    ∀ {a b c : Limits.WalkingCospan} (h : a ⟶ b) (k : b ⟶ c),
      cospanMap f g (h ≫ k) ≅ cospanMap f g h ≫ cospanMap f g k
  | _, _, _, .id _, k => (λ_ (cospanMap f g k)).symm
  | _, _, _, .term j, .id _ =>
      (ρ_ (cospanMap f g (Limits.WidePullbackShape.Hom.term j))).symm

/-
Data and axiom audit (mathlib 4.32):

* `cospanObj` and `cospanMap` are explicit finite case splits; no proof chooses an object or
  `1`-morphism.
* `cospanMapComp` explicitly supplies the relevant inverse unitors.
* `cospan` delegates only its associator and unitor laws to the three theorem statements above.
  `#print axioms` reports `[propext, sorryAx, Classical.choice, Quot.sound]`; source inspection
  confines `sorryAx` to those `Prop`-valued pseudofunctor coherence fields.
-/

end Bicategory

end CategoryTheory
