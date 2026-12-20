/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Topology.Sets.OpenCover
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.ClosedImmersion
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.OpenRestriction

/-!
# Target locality of closed immersions

Closed immersions of locally ringed spaces may be restricted to target opens and detected on an
open cover. The predicate `OnOpen f U` records a closed-immersion restriction of `f` over the
open `U`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace

universe u v

namespace AlgebraicGeometry.LocallyRingedSpace.IsClosedImmersion

variable {X Z : LocallyRingedSpace.{u}}

/-- A morphism is a closed immersion over a target open when its restriction to the inverse-image
open can be represented by a closed-immersion restriction morphism. -/
@[stacks 01HL "closed immersion over a target open"]
def OnOpen (f : Z ⟶ X) (U : Opens X) : Prop :=
  ∃ fU : Z.restrict (f.preimageOpen U).isOpenEmbedding ⟶
      X.restrict U.isOpenEmbedding,
    f.IsOpenRestriction (f.preimageOpen U) U fU ∧ IsClosedImmersion fU

end AlgebraicGeometry.LocallyRingedSpace.IsClosedImmersion
