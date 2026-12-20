/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Geometry.RingedSpace.PresheafedSpace.Gluing
public import Mathlib.Topology.Sets.OpenCover
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.OpenImmersion
public import ReasLib.CategoryTheory.GlueData
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Mapping properties of glued locally ringed spaces

Mathlib's `LocallyRingedSpace.GlueData` owns the glued object, its open charts, and their
overlaps. The generic categorical layer owns the outgoing mapping property; this file supplies
canonical chart-preimage descent data and the complementary incoming mapping property for
arbitrary literal source opens. The canonical chart-preimage construction is a normalized
subclass of incoming data, not a claim that every chosen source cover is definitionally that
cover. Chart maps reuse the canonical open-immersion restriction API.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.GlueData

variable (D : LocallyRingedSpace.GlueData.{u})

/-- Incoming descent data for a morphism to a glued locally ringed space. -/
@[stacks 01JB "incoming descent"]
structure IncomingDescent (Y : LocallyRingedSpace.{u}) where
  /-- The source open mapping to the `i`-th chart. -/
  V : D.J → Opens Y
  /-- The source opens cover the source. -/
  isOpenCover : IsOpenCover V
  /-- The local map to the corresponding chart. -/
  g (i : D.J) : Y.restrict (V i).isOpenEmbedding ⟶ D.U i
  /-- The comparison from a source-chart intersection to the corresponding overlap. -/
  overlap (i j : D.J) :
    pullback (Y.ofRestrict (V i).isOpenEmbedding)
      (Y.ofRestrict (V j).isOpenEmbedding) ⟶ D.V (i, j)
  /-- The source-chart intersection is the inverse image of the overlap in the `i`-th chart. -/
  overlap_isPullback (i j : D.J) :
    IsPullback (overlap i j)
      (pullback.fst (Y.ofRestrict (V i).isOpenEmbedding)
        (Y.ofRestrict (V j).isOpenEmbedding)) (D.f i j) (g i)
  /-- The two local chart maps agree through the overlap transition. -/
  overlap_compat (i j : D.J) :
    CommSq (overlap i j ≫ D.t i j)
      (pullback.snd (Y.ofRestrict (V i).isOpenEmbedding)
        (Y.ofRestrict (V j).isOpenEmbedding)) (D.f j i) (g j)

/-- The inverse image in `Y` of the `i`-th chart of a glued locally ringed space. -/
@[stacks 01JB "inverse image of a gluing chart"]
def chartPreimage {Y : LocallyRingedSpace.{u}} (h : Y ⟶ D.glued) (i : D.J) : Opens Y :=
  (Opens.map h.base).obj (D.ι i).opensRange

/-- The composite from an inverse-image chart of `Y` to the glued space has image in the
corresponding target chart. -/
@[stacks 01JB "gluing-chart preimage range"]
theorem chartPreimage_range_subset {Y : LocallyRingedSpace.{u}}
    (h : Y ⟶ D.glued) (i : D.J) :
    Set.range
        ((Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding ≫ h).base) ⊆
      Set.range (D.ι i).base := by
  rintro _ ⟨x, rfl⟩
  exact x.property

/-- The canonical restriction of a morphism into a glued space to the inverse image of one
target chart. -/
@[stacks 01JB "restriction to a gluing chart"]
noncomputable def chartPreimageMap {Y : LocallyRingedSpace.{u}}
    (h : Y ⟶ D.glued) (i : D.J) :
    Y.restrict (D.chartPreimage h i).isOpenEmbedding ⟶ D.U i :=
  h.restrictToOpenImmersion (D.chartPreimage h i) (D.ι i)
    (D.chartPreimage_range_subset h i)

namespace IncomingDescent

variable {D : LocallyRingedSpace.GlueData.{u}} {Y : LocallyRingedSpace.{u}}

/-- The inclusion of one source open of an incoming descent datum. -/
@[stacks 01JB "incoming descent source inclusion"]
abbrev sourceInclusion (S : D.IncomingDescent Y) (i : D.J) :
    Y.restrict (S.V i).isOpenEmbedding ⟶ Y :=
  Y.ofRestrict (S.V i).isOpenEmbedding

/-- A global morphism is induced by incoming descent data when its restriction to every source
open is the prescribed local chart map followed by the target chart inclusion. -/
@[stacks 01JB "incoming descent induced morphism"]
def IsInducedBy (S : D.IncomingDescent Y) (h : Y ⟶ D.glued) : Prop :=
  ∀ i, S.sourceInclusion i ≫ h = S.g i ≫ D.ι i

end IncomingDescent

end AlgebraicGeometry.LocallyRingedSpace.GlueData
