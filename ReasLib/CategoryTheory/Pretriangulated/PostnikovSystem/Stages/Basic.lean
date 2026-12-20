/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Recursive
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Indexed Objects of Finite Postnikov Systems

This leaf exposes the auxiliary-object family and its comparisons to the
underlying finite row, together with their recursive computations.
-/

@[expose] public section

open CategoryTheory.ComposableArrows
open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.PostnikovSystem

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]
variable {n : ℕ} {X : ComposableArrows D n}

/-- The auxiliary object at a stage of a Postnikov system. -/
@[reducible, stacks 0D7Z]
def Y {n : ℕ} {X : ComposableArrows D n} (P : PostnikovSystem X) (i : Fin (n + 1)) : D :=
  match n, X, P, i with
  | 0, _, P, _ => P.head
  | _ + 1, _, P, ⟨0, _⟩ => P.head
  | _ + 1, _, P, ⟨i + 1, hi⟩ => P.tail.Y ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- A Postnikov system evaluates to its auxiliary object at a finite index. -/
instance instCoeFun : CoeFun (PostnikovSystem X) (fun _ ↦ Fin (n + 1) → D) where
  coe P := P.Y

/-- The comparison morphism from the auxiliary object to the corresponding row object. -/
@[stacks 0D7Z]
def toX {n : ℕ} {X : ComposableArrows D n} (P : PostnikovSystem X) (i : Fin (n + 1)) :
    P i ⟶ X.obj i :=
  match n, X, P, i with
  | 0, _, P, ⟨0, _⟩ => P.headToX
  | _ + 1, _, P, ⟨0, _⟩ => P.headToX
  | _ + 1, _, P, ⟨i + 1, hi⟩ => P.tail.toX ⟨i, Nat.lt_of_succ_lt_succ hi⟩

end CategoryTheory.PostnikovSystem
