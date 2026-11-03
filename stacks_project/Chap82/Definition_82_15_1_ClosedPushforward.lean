/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.LocallyFinsupp
public import stacks_project.Chap66.Lemma_66_12_3
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.Basic

/-!
# Closed-immersion pushforward of cycles on algebraic spaces

The inclusion of a closed subspace induces a weight-1 pushforward of
locally finite cycles by summing coefficients along the fibre of the map on
points. This realises `(i)_*` on cycle groups of a fixed relative dimension.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Function Set

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The inclusion of a closed subspace is a closed immersion. -/
instance ClosedSubspace.instIsClosedImmersion {S : Scheme.{u}} {X : AlgebraicSpace S}
    (W : ClosedSubspace X) : IsClosedImmersion W.ι :=
  W.isClosedImmersion

namespace Hom

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
variable (f : X ⟶ B) [LocallyOfFiniteType f] (δ : Points B → ℤ)

end Hom

end AlgebraicGeometry.AlgebraicSpace

