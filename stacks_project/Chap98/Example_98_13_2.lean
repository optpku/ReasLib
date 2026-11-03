/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.OpennessOfVersality.Counterexample.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.OpennessOfVersality.Counterexample
import StacksCheckRecall

/-!
# A category fibred in groupoids satisfying Artin axioms [0]–[4] but not [5]
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor
open AlgebraicGeometry.ArtinVersalityCounterexample
open AlgebraicGeometry.GroupoidsOver
open Functor.Fiber
open scoped AlgebraicGeometry

universe u

/- Example 98.13.2: the annihilator covering condition fails openness of versality. -/

variable (k : Type u) [Field k]

#check (AlgebraicGeometry.ArtinVersalityCounterexample.isCovered_iff k :
  ∀ (T : Over (baseScheme k)),
    IsCovered k T ↔
      ∃ 𝒰 : T.left.AffineOpenCover.{u},
        ∀ j : 𝒰.I₀, HasF (AlgebraicGeometry.Spec.preimage (𝒰.f j ≫ T.hom)).hom)

