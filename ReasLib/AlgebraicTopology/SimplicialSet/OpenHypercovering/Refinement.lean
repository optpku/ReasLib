/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialSet.OpenHypercovering.Definition

/-!
# Refinements of open hypercoverings

A selected refinement consists of a simplicial map from the finer index set to the coarser one,
together with the corresponding pointwise inclusions of opens.  This module owns composition, the
resulting category, and the forgetful index functor.  Keeping this structure outside the core
definition module makes the category instance opt-in for consumers that use refinements.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u v

namespace SSet.OpenHypercovering

variable {X : Type u} [TopologicalSpace X]

/-- A selected refinement of open hypercoverings.  The source `K` is the finer hypercovering and
the target `H` is the coarser one. -/
@[stacks 01H1 "selected open-hypercovering refinement"]
structure Refinement (K H : OpenHypercovering.{u, v} X) where
  /-- The simplicial map selecting the coarse index attached to each fine index. -/
  indexMap : K.I ⟶ H.I
  /-- The open attached to a fine index is contained in the selected coarse open. -/
  le {Delta : SimplexCategoryᵒᵖ} (i : K.I.obj Delta) :
    K.family.openAt i ≤ H.family.openAt (indexMap.app Delta i)

/-- Build a selected refinement from its simplicial index map and componentwise inclusions. -/
@[stacks 01H1 "open-hypercovering refinement constructor"]
def Refinement.ofIndexMap {K H : OpenHypercovering.{u, v} X}
    (indexMap : K.I ⟶ H.I)
    (h : ∀ ⦃Delta : SimplexCategoryᵒᵖ⦄ (i : K.I.obj Delta),
      K.family.openAt i ≤ H.family.openAt (indexMap.app Delta i)) :
    Refinement K H where
  indexMap := indexMap
  le := fun {Delta} i => h (Delta := Delta) i

namespace Refinement.indexMap

end Refinement.indexMap

/-- `K.Refines H` means that the opens of `K` map into the opens of `H` along a simplicial
map of index sets.  Thus `K` is the finer open hypercovering. -/
@[stacks 01H1 "open-hypercovering refinement relation"]
def Refines (K H : OpenHypercovering.{u, v} X) : Prop :=
  ∃ f : K.I ⟶ H.I,
    ∀ ⦃Delta : SimplexCategoryᵒᵖ⦄ (i : K.I.obj Delta),
      K.family.openAt i ≤ H.family.openAt (f.app Delta i)

end SSet.OpenHypercovering
