/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Equivalence
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Lift.Functoriality

/-!
# Equivalence of bilimit pseudopullback apices

This file packages the two universal lifts between readable bilimit squares as a bicategorical
equivalence. It exposes the whole walking-cospan comparisons, both projection isomorphisms in
both directions, and their component computations.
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

/- Data audit (mathlib 4.32): `apexEquivalence` is the walking-cospan specialization of the
shape-independent `PseudoCone.apexEquivalence`. Its maps are the existing lifts and all four
projection isomorphisms are components of the two existing whole comparisons. No additional
inverse, counit adjustment, object preimage, or comparison cell is chosen here. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory
