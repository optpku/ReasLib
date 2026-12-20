/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Sheaves.Functors
public import ReasLib.Topology.Opens.Subspace
public import ReasLib.Topology.Sheaves.Pullback.Composition

/-!
# Gluing sheaves along an open family

This module owns descent data for sheaves on the members of an arbitrary indexed family of open
subsets.  The coefficient category is arbitrary.  A covering hypothesis is deliberately absent
from `Gluing`: it belongs to realization and descent-equivalence results, rather than to the
local compatibility datum itself.

The restriction functors below use `IsOpenEmbedding.sheafPullback`, the generic sheaf-restriction
construction.  This keeps the owner independent of the concrete pullback API for `Type`-valued
sheaves.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open TopologicalSpace.Opens
open TopCat.Opens.Subspace

noncomputable section

universe u v w z

namespace TopCat.Sheaf.OpenCover

variable {X : TopCat.{u}} {C : Type v} [Category.{u} C]
variable {ι : Type w} {U : ι → Opens X}

/-- Restriction of `C`-valued sheaves from the ambient space to an open subset. -/
abbrev restrictToOpen (U : Opens X) :
    TopCat.Sheaf C X ⥤ TopCat.Sheaf C (space U) :=
  U.isOpenEmbedding.sheafPullback C

namespace Gluing

end Gluing

namespace Gluing


end Gluing

namespace Gluing

/-- The chart opens of an open family: an open `V` of the subspace `U i` is sent to its image in
the ambient space. -/
abbrev chartOpen (U : ι → Opens X) (p : Σ i, Opens (space (U i))) : Opens X :=
  (U p.1).isOpenEmbedding.functor.obj p.2

/-- For an open cover, the chart opens of all members form a basis of the ambient topology: an
ambient open `W` around `x ∈ U i` contains the chart open `W ∩ U i`. -/
theorem isBasis_range_chartOpen (U : ι → Opens X) (hU : IsOpenCover U) :
    Opens.IsBasis (Set.range (chartOpen U)) := by
  rw [Opens.isBasis_iff_nbhd]
  intro W x hx
  have hxU : x ∈ iSup U := by
    rw [show iSup U = ⊤ from hU]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxU
  refine ⟨chartOpen U ⟨i, (Opens.map (U i).inclusion').obj W⟩, ⟨_, rfl⟩, ?_, ?_⟩
  · rw [chartOpen, TopologicalSpace.Opens.functor_map_eq_inf]
    exact ⟨hx, hi⟩
  · rw [chartOpen, TopologicalSpace.Opens.functor_map_eq_inf]
    exact inf_le_left

end Gluing

end TopCat.Sheaf.OpenCover

end
