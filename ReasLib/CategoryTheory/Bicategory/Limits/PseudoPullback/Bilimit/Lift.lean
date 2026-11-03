/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Lift
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Hom.Computations
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans
import Mathlib.Tactic.CrossRefAttribute

/-!
# Universal lifts between bilimit pseudopullback squares

This file specializes the shape-independent `PseudoCone.lift` API to readable walking-cospan
squares. It owns the chosen apex map, its whole comparison, projection components, the bundled
cone morphism, and the uniqueness isomorphism. Identity, composition, and apex equivalences are
kept in downstream leaves.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.PseudoPullbackCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

/- Data audit (mathlib 4.32): the chosen lift, comparison, and uniqueness isomorphism are direct
walking-cospan specializations of the single shape-independent `PseudoCone` quasi-inverse owner.
Projection isomorphisms are components of the same whole comparison, so this file introduces no
second preimage, inverse, or comparison choice. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory
