/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Topology.Sets.OpenCover
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Indexed open covers and refinements

This module bundles an indexed open cover together with its covering condition.  A morphism
`𝒰 ⟶ 𝒱` records that `𝒱` refines `𝒰`; this orientation is chosen so that refinement maps on
Čech complexes and cohomology are covariant.

The raw refinement category deliberately remembers the selected index map.  Quotienting different
selections belongs in a later coefficient-sensitive layer, after proving that they induce the same
map on cohomology.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe v u u'

namespace TopologicalSpace

/-- The opposite of the full subcategory of formal coproducts of opens whose indexed family
covers the ambient space. -/
@[stacks 09UZ "indexed open cover"]
abbrev OpenCover.{w, z} (X : Type z) [TopologicalSpace X] :=
  (ObjectProperty.FullSubcategory
    (fun K : FormalCoproduct.{w} (Opens X) ↦ IsOpenCover K.obj))ᵒᵖ

namespace OpenCover

variable {X : Type u} {Y : Type u'} [TopologicalSpace X] [TopologicalSpace Y]

/-- The index type carried by an indexed open cover. -/
abbrev index (𝒰 : OpenCover.{v} X) : Type v := 𝒰.unop.obj.I

/-- The indexed family of opens carried by an indexed open cover. -/
abbrev obj (𝒰 : OpenCover.{v} X) : 𝒰.index → Opens X := 𝒰.unop.obj.obj

/-- The covering condition carried by an indexed open cover. -/
abbrev isCover (𝒰 : OpenCover.{v} X) : IsOpenCover 𝒰.obj := 𝒰.unop.property

/-- The formal coproduct underlying an indexed open cover. -/
abbrev toFormalCoproduct (𝒰 : OpenCover.{v} X) : FormalCoproduct.{v} (Opens X) :=
  𝒰.unop.obj

/-- An indexed open cover coerces to its underlying family of opens. -/
instance instCoeFun : CoeFun (OpenCover.{v} X) fun 𝒰 ↦ 𝒰.index → Opens X where
  coe 𝒰 := 𝒰.obj

/-- Bundle an explicit indexed family satisfying `IsOpenCover`. -/
def ofFamily {I : Type v} (U : I → Opens X) (hU : IsOpenCover U) : OpenCover.{v} X where
  unop := ⟨⟨I, U⟩, hU⟩

/-- Pull an indexed open cover back along a continuous map. -/
def comap (𝒰 : OpenCover.{v} Y) (f : C(X, Y)) : OpenCover.{v} X where
  unop := ⟨⟨𝒰.index, fun i ↦ (𝒰 i).comap f⟩, 𝒰.isCover.comap f⟩

/-- A morphism from `𝒰` to `𝒱` is the canonical full-subcategory morphism in the opposite
category, and therefore records that `𝒱` refines `𝒰`. -/
@[stacks 09UZ "refinement of indexed open covers"]
abbrev Refinement (𝒰 𝒱 : OpenCover.{v} X) := 𝒰 ⟶ 𝒱

namespace Refinement

variable {𝒰 𝒱 𝒲 𝒵 : OpenCover.{v} X}

/-- The selected index map of a canonical open-cover refinement. -/
abbrev indexMap (r : Refinement 𝒰 𝒱) : 𝒱.index → 𝒰.index := r.unop.hom.f

/-- The componentwise containment carried by a canonical open-cover refinement. -/
abbrev le (r : Refinement 𝒰 𝒱) (j : 𝒱.index) : 𝒱 j ≤ 𝒰 (r.indexMap j) :=
  leOfHom (r.unop.hom.φ j)

/-- Build a canonical open-cover refinement from an index map and componentwise containments. -/
def ofIndexMap (indexMap : 𝒱.index → 𝒰.index)
    (h : ∀ j, 𝒱 j ≤ 𝒰 (indexMap j)) : Refinement 𝒰 𝒱 :=
  Opposite.op (ObjectProperty.homMk
    { f := indexMap, φ := fun j ↦ homOfLE (h j) })

/-- The identity refinement as an explicit operation on canonical open covers. -/
def id (𝒰 : OpenCover.{v} X) : Refinement 𝒰 𝒰 := 𝟙 𝒰

/-- Composition of canonical open-cover refinements as an explicit operation. -/
def comp (r : Refinement 𝒰 𝒱) (s : Refinement 𝒱 𝒲) : Refinement 𝒰 𝒲 := r ≫ s

end Refinement

namespace inter

end inter

namespace Refinement

variable {𝒰 𝒱 𝒲 𝒵 : OpenCover.{v} X}

end Refinement

namespace Refinement

variable {𝒰 𝒱 𝒲 : OpenCover.{v} X}

/-- A selected refinement induces the corresponding reverse morphism of formal coproducts of
opens. -/
def toFormalCoproductHom (r : Refinement 𝒰 𝒱) :
    𝒱.toFormalCoproduct ⟶ 𝒰.toFormalCoproduct := r.unop.hom

end Refinement

end OpenCover

end TopologicalSpace
