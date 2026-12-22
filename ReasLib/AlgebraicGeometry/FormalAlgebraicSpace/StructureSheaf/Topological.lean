/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Order
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Topology.Category.TopCommRingCat
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.StructureSheaf

/-!
# Inverse-limit topology on stage global-section rings

The stage-limit ring carries the topology induced by its projections to the
discrete stage rings. Affine étale sections of topological-ring sheaves can be
compared with their underlying ring-valued sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Topology

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

variable {S : Scheme.{u}}

/-- Carrier of the inverse-limit ring of stage global sections of a diagram of
schemes over `S`. -/
def StageLimitCarrier {Λ : Type u} [Preorder Λ] (D : Λ ⥤ Over S) : Type u :=
  (stageLimitRing D : Type u)

/-- The inverse-limit carrier inherits the ring structure of `stageLimitRing`. -/
instance instRingStageLimitCarrier {Λ : Type u} [Preorder Λ] (D : Λ ⥤ Over S) :
    Ring (StageLimitCarrier D) :=
  inferInstanceAs (Ring (stageLimitRing D : Type u))

/-- Projection from the inverse-limit carrier onto the stage `i` ring. -/
def stageLimitTopRing_π {Λ : Type u} [Preorder Λ] (D : Λ ⥤ Over S) (i : Λ) :
    StageLimitCarrier D →+* (stageGlobalSectionsFunctor D).obj (op i) :=
  (stageLimitRing_π D i).hom

/-- Inverse-limit topology on `StageLimitCarrier D`: the infimum of the
topologies induced by the stage projections from the discrete topology on each
stage ring. -/
@[reducible] def stageLimitTopology {Λ : Type u} [Preorder Λ] (D : Λ ⥤ Over S) :
    TopologicalSpace (StageLimitCarrier D) :=
  ⨅ i : Λ, TopologicalSpace.induced (stageLimitTopRing_π D i)
    (⊥ : TopologicalSpace ((stageGlobalSectionsFunctor D).obj (op i)))

/-- The topology on `StageLimitCarrier D` is the inverse-limit topology. -/
instance instTopologicalSpaceStageLimitCarrier {Λ : Type u} [Preorder Λ]
    (D : Λ ⥤ Over S) : TopologicalSpace (StageLimitCarrier D) :=
  stageLimitTopology D

end AlgebraicGeometry.FormalAlgebraicSpace
