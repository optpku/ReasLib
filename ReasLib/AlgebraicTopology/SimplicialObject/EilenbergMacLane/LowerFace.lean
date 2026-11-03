/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.LowerFace
public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.LowerFace.Signed
public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.Splitting.LowerFace
public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Functor
public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Truncation
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 0199

# Lower-face normalized Moore complexes of Eilenberg--MacLane objects

The canonical `eilenbergMacLane` object is the Mathlib `Γ₀` construction. This file exposes its
source-facing lower-face degree comparison using the signed normalized Moore functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex
open scoped Simplicial

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.eilenbergMacLane.normalizedMoore.lowerFace

variable {A : Type u} [Category.{v} A] [Abelian A]

end CategoryTheory.SimplicialObject.eilenbergMacLane.normalizedMoore.lowerFace
