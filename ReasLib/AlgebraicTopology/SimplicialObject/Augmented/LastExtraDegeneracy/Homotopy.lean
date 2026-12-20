/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.LastExtraDegeneracy
public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv

/-!
# Simplicial contractions from last extra degeneracies

A last extra degeneracy supplies an explicit section of the augmentation.  Its defining face and
degeneracy relations make the augmentation-section composite simplicially homotopic to the
identity.  This file packages those two maps as the canonical ReasLib `HomotopyEquiv`; downstream
resolution constructions should specialize this owner rather than rebuild the equivalence.

@stack 08ND
-/

@[expose] public section

open CategoryTheory
open Opposite
open scoped Simplicial

universe u v

namespace CategoryTheory.SimplicialObject.Augmented.LastExtraDegeneracy

variable {C : Type u} [Category.{v} C]
variable {X : SimplicialObject.Augmented C}

namespace homotopy

/-- The degree-`n`, vertex-`i` operator of the contraction induced by a last extra degeneracy.
It first removes the final vertices after `i`, applies the last extra degeneracy in degree `i`,
and then restores those final vertices. -/
@[stacks 08ND "homotopy operator from a last extra degeneracy"]
def h (ed : LastExtraDegeneracy X) {n : ℕ} (i : Fin (n + 1)) :
    X.left _⦋n⦌ ⟶ X.left _⦋n + 1⦌ :=
  X.left.δLastIter i.rev.val i.add_rev_cast ≫ ed.s i.val ≫
    X.left.σLastIter i.succ.rev.val i.succ.add_rev_cast

end homotopy

end CategoryTheory.SimplicialObject.Augmented.LastExtraDegeneracy
