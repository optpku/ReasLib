/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplexCategory.DeltaLastIter
public import Mathlib.AlgebraicTopology.SimplicialObject.DeltaZeroIter
public import Mathlib.AlgebraicTopology.SimplicialObject.Op

/-!
# Iterated final faces and degeneracies of simplicial objects

This file is the final-vertex counterpart of Mathlib's `DeltaZeroIter`.  The definitions are
owned at the simplicial-object level, with bridges to the order-reversal functor and the
augmented naturality API needed by contraction constructions.
-/

@[expose] public section

open Simplicial Opposite

namespace CategoryTheory.SimplicialObject

variable {C : Type*} [Category* C] (X : SimplicialObject C)

/-- If `n + i = m`, the morphism `X _⦋m⦌ ⟶ X _⦋n⦌` obtained by iterating the final face
map `i` times. -/
@[stacks 08ND "iterated final face map"]
def δLastIter {n m : ℕ} (i : ℕ) (hi : n + i = m) :
    X _⦋m⦌ ⟶ X _⦋n⦌ :=
  X.map (SimplexCategory.δLastIter i hi).op

/-- If `n + i = m`, the morphism `X _⦋n⦌ ⟶ X _⦋m⦌` obtained by iterating the final
degeneracy map `i` times. -/
@[stacks 08ND "iterated final degeneracy map"]
def σLastIter {n m : ℕ} (i : ℕ) (hi : n + i = m) :
    X _⦋n⦌ ⟶ X _⦋m⦌ :=
  X.map (SimplexCategory.σLastIter i hi).op

namespace Augmented

variable (Y : Augmented C)

end Augmented

end CategoryTheory.SimplicialObject
