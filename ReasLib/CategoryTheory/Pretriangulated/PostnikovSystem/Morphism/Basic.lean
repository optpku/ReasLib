/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Stages.Maps
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Morphisms of Finite Postnikov Systems

This file defines compatible maps between finite Postnikov systems and their
identity, composition, extensionality, and componentwise commutation API.
-/

open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory

section

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]

/-- A morphism of Postnikov systems over a morphism of their finite rows. It records stagewise
maps on auxiliary objects and their compatibility with all three maps in every stage triangle. -/
@[stacks 0D7Z "morphism of Postnikov systems"]
structure PostnikovSystem.Morphism {n : ℕ} {X X' : ComposableArrows D n}
    (P : PostnikovSystem X) (P' : PostnikovSystem X') (φ : X ⟶ X') where
  /-- The stagewise map between auxiliary objects. -/
  yMap (i : Fin (n + 1)) : P i ⟶ P' i
  /-- Compatibility with the maps from auxiliary objects to row objects. -/
  comm_toX (i : Fin (n + 1)) : CommSq (P.toX i) (yMap i) (φ.app i) (P'.toX i)
  /-- Compatibility with the second maps of stage triangles. -/
  comm_toNext (i : Fin n) :
    CommSq (P.toNext i) (φ.app i.castSucc) (yMap i.succ) (P'.toNext i)
  /-- Compatibility with the connecting maps of stage triangles. -/
  comm_connecting (i : Fin n) :
    CommSq (P.connecting i) (yMap i.succ) ((yMap i.castSucc)⟦(1 : ℤ)⟧') (P'.connecting i)

namespace PostnikovSystem.Morphism

variable {n : ℕ} {X X' : ComposableArrows D n}
variable {P : PostnikovSystem X} {P' : PostnikovSystem X'} {φ : X ⟶ X'}

/-- Construct a morphism of Postnikov systems from its auxiliary-object maps and the three
families of stagewise commutativity equalities. -/
@[stacks 0D7Z]
def homMk (yMap : ∀ i : Fin (n + 1), P i ⟶ P' i)
    (comm_toX : ∀ i, P.toX i ≫ φ.app i = yMap i ≫ P'.toX i)
    (comm_toNext : ∀ i, P.toNext i ≫ yMap i.succ = φ.app i.castSucc ≫ P'.toNext i)
    (comm_connecting : ∀ i, P.connecting i ≫ (yMap i.castSucc)⟦(1 : ℤ)⟧' =
      yMap i.succ ≫ P'.connecting i) :
    PostnikovSystem.Morphism P P' φ where
  yMap := yMap
  comm_toX i := ⟨comm_toX i⟩
  comm_toNext i := ⟨comm_toNext i⟩
  comm_connecting i := ⟨comm_connecting i⟩

end PostnikovSystem.Morphism

end

end CategoryTheory
