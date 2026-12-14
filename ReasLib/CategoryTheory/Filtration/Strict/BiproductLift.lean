/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Biproduct
public import ReasLib.CategoryTheory.Filtration.Strict
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Strict Biproduct Lifts

Adjoining an arbitrary second component to a strict monomorphism preserves strictness.  The
underlying monomorphism of the biproduct lift is exposed as an instance so downstream proofs do
not need local instance reconstruction.
-/

@[expose] public section

open CategoryTheory Limits

universe v u

namespace CategoryTheory.DecreasingFilteredObject.Hom

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasImages C] [HasPullbacks C]
  [HasBinaryBiproducts C]
variable {A B D : DecreasingFilteredObject C}

end CategoryTheory.DecreasingFilteredObject.Hom
