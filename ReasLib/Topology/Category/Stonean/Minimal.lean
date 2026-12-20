/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.Category.Stonean.Lift
public import ReasLib.Topology.Maps.Minimal

/-!
# Minimal Stonean covers

This module bundles a Stonean cover together with its minimal-surjectivity condition.  The bundle
keeps the cover map, its domain, and its minimality proof coherent, while comparison maps remain
the canonical `CompHaus.lift` maps supplied by projectivity.
-/

@[expose] public section

universe u

open CategoryTheory Function

namespace CompHaus

/-- A Stonean cover of a compact Hausdorff space that is minimal among closed subspaces of its
source still mapping onto the base. -/
@[stacks 090D "minimal Stonean covers"]
structure MinimalStoneanCover (X : CompHaus.{u}) where
  /-- The Stonean covering space. -/
  space : Stonean.{u}
  /-- The map from the covering space to the base. -/
  π : space.compHaus ⟶ X
  /-- The cover is minimal as a surjection. -/
  minimal : IsMinimalSurjective π

namespace MinimalStoneanCover

variable {X : CompHaus.{u}}

/-- The canonical comparison lift between two minimal Stonean covers of the same base. -/
@[stacks 090D "comparison lift of minimal Stonean covers"]
noncomputable def lift (A B : MinimalStoneanCover X) :
    A.space.compHaus ⟶ B.space.compHaus :=
  CompHaus.liftOfSurjective A.π B.π B.minimal.surjective

end MinimalStoneanCover

end CompHaus
