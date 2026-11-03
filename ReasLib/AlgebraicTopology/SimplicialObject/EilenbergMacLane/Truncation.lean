/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject
public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Functor

/-!
# Truncation of Eilenberg-MacLane simplicial objects

This file compares the canonical Dold-Kan model `K(B, k)` with the truncated simplicial object
concentrated in degree `k`, both objectwise and functorially in `B`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex
open scoped Simplicial

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.eilenbergMacLane.truncation

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A]
  [HasFiniteCoproducts A]

end CategoryTheory.SimplicialObject.eilenbergMacLane.truncation

namespace CategoryTheory.SimplicialObject.eilenbergMacLane

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A]
  [HasFiniteCoproducts A]

end CategoryTheory.SimplicialObject.eilenbergMacLane
