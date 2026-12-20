/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.DeltaFunctor.Definition
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Morphisms of Delta Functors

This file equips pretriangulated delta functors with the morphisms that
preserve their connecting maps. The resulting category and faithful
forgetful functor provide the neutral API used by transport and composition.
-/

open CategoryTheory.Pretriangulated

universe vA uA vD uD

namespace CategoryTheory.DeltaFunctor

variable {A : Type uA} {D : Type uD} [Category.{vA} A] [Abelian A]
  [Category.{vD} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A morphism of pretriangulated delta functors is a natural transformation
of the underlying functors that commutes with every connecting morphism. -/
@[ext, stacks 0150 "morphism of delta functors"]
structure Hom (F G : DeltaFunctor A D) where
  /-- The natural transformation between the underlying functors. -/
  app : F.toFunctor ⟶ G.toFunctor
  /-- Compatibility with the connecting morphism of every short exact
  sequence. -/
  comm ⦃S : ShortComplex A⦄ (hS : S.ShortExact) :
    CommSq (app.app S.X₃) (F.δ hS) (G.δ hS)
      ((app.app S.X₁)⟦(1 : ℤ)⟧')

namespace Hom

end Hom

end CategoryTheory.DeltaFunctor
