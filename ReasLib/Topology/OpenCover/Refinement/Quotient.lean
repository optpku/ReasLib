/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Quotient
public import ReasLib.Topology.OpenCover.Refinement
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The open-cover refinement category

This module identifies parallel selected refinements while retaining every indexed open cover as
an object.  The quotient is therefore on morphisms only.  A coefficient-valued Čech construction
descends to this category after proving that its maps are independent of the selected refinement.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace TopologicalSpace.OpenCover

variable {X : Type u} [TopologicalSpace X]

/-- Any two selected refinements between the same indexed open covers represent the same
refinement direction. -/
@[stacks 09UZ "independence of the selected open-cover refinement"]
def selectionRel (X : Type u) [TopologicalSpace X] :
    HomRel (OpenCover.{v} X) :=
  fun _ _ _ _ ↦ True

/-- The category of indexed open covers with parallel selected refinements identified.  Its
objects remain indexed open covers; only hom-sets are quotiented. -/
@[stacks 09UZ "indexed open-cover refinement category"]
abbrev RefinementCategory (X : Type u) [TopologicalSpace X] :=
  CategoryTheory.Quotient (selectionRel.{v} X)

/-- The canonical functor from selected refinements to refinement classes. -/
@[stacks 09UZ "quotient functor for indexed open-cover refinements"]
def refinementQuotient (X : Type u) [TopologicalSpace X] :
    OpenCover.{v} X ⥤ RefinementCategory.{v} X :=
  CategoryTheory.Quotient.functor (selectionRel.{v} X)

/-- An indexed open cover regarded as an object of the refinement category. -/
abbrev refinementObject (𝒰 : OpenCover.{v} X) : RefinementCategory.{v} X :=
  (refinementQuotient X).obj 𝒰

/-- A selected refinement regarded as a morphism in the refinement category. -/
abbrev refinementMap {𝒰 𝒱 : OpenCover.{v} X} (r : Refinement 𝒰 𝒱) :
    refinementObject 𝒰 ⟶ refinementObject 𝒱 :=
  (refinementQuotient X).map r

end TopologicalSpace.OpenCover

