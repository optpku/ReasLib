/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Iso.Explicit
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Morphism.Basic

/-!
# Levelwise Isomorphisms of Postnikov-System Morphisms

This file defines levelwise invertibility of the auxiliary-object components and exposes
their explicit isomorphisms. Stage-triangle and finite-row consequences live in separate
leaves.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

noncomputable section

universe v u

namespace CategoryTheory.PostnikovSystem.Morphism

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ m : ℤ, Functor.Additive (shiftFunctor D m)] [Pretriangulated D]

/-- A morphism of Postnikov systems is levelwise invertible when each map on auxiliary objects is
an isomorphism. -/
@[stacks 0D83 "levelwise isomorphism of Postnikov systems"]
def IsLevelwiseIso {n : ℕ} {X X' : ComposableArrows D n} {P : PostnikovSystem X}
    {P' : PostnikovSystem X'} {φ : X ⟶ X'} (ψ : PostnikovSystem.Morphism P P' φ) : Prop :=
  ∀ i : Fin (n + 1), IsIso (ψ.yMap i)

namespace IsLevelwiseIso

/-- The canonical isomorphism carried by an auxiliary-object component of a levelwise
isomorphism. -/
@[stacks 0D83 "component isomorphism of a levelwise Postnikov-system isomorphism"]
noncomputable def yIso {n : ℕ} {X X' : ComposableArrows D n} {P : PostnikovSystem X}
    {P' : PostnikovSystem X'} {φ : X ⟶ X'} {ψ : PostnikovSystem.Morphism P P' φ}
    (hψ : ψ.IsLevelwiseIso) (i : Fin (n + 1)) : P i ≅ P' i :=
  (hψ i).toIso

end IsLevelwiseIso

end CategoryTheory.PostnikovSystem.Morphism
