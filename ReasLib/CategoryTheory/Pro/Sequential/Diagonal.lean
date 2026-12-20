/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import ReasLib.CategoryTheory.Pro.HomColimit
public import ReasLib.CategoryTheory.Pro.Sequential.Realization

/-!
# Diagonalization of sequential pro-systems

This file constructs a diagonal inverse system from an inverse sequence of sequential
pro-morphism representatives and compares its Hom-colimit with the corresponding iterated
Hom-colimit.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.Pro.SequentialHom

variable {C : Type u} [Category.{v} C]

/-- The stage selected in the `k`-th row by successively applying the first `k`
reindexing functions, starting at `k + 1`. -/
def diagonalIndex {M : ℕ → ℕᵒᵖ ⥤ C}
    (r : ∀ k, Pro.SequentialHom (M (k + 1)) (M k)) (k : ℕ) : ℕ :=
  (List.range k).foldl (fun n i ↦ (r i).reindex n) (k + 1)

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end CategoryTheory.Pro.SequentialHom
