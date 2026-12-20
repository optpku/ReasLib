/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import ReasLib.Topology.Category.LCCat.Objects
public import ReasLib.Topology.Category.TopCat.Limits.Compact
public import ReasLib.CategoryTheory.Sites.Family.BaseChange
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Quasi-compact covering families in `LCCat`

The covering condition is a predicate on the canonical fixed-target family owner
`SemiRepresentableFamily.Over X`.  Indexed arrows are retained only as an input presentation;
composition and base change are expressed directly on that owner.
-/

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MorphismProperty
open Set Topology

universe u v w

namespace CategoryTheory.SemiRepresentableFamily.Over

variable {X : LCCat.{u}}

/-- Definition 21.31.2 (09X0): a fixed-target family in `LCCat` is a qc covering if every
point has a neighborhood contained in finitely many images of compact source subsets. -/
@[stacks 09X0]
def IsQuasiCompactCovering (𝒰 : Over X) : Prop :=
  ∀ x : X.obj, ∃ s : Finset 𝒰.index, ∃ E : ∀ i : s, Set ((𝒰.obj i.1).left.obj),
    (∀ i : s, IsCompact (E i)) ∧ (⋃ i : s, (𝒰.obj i.1).hom '' E i) ∈ 𝓝 x

namespace IsQuasiCompactCovering

end IsQuasiCompactCovering

end CategoryTheory.SemiRepresentableFamily.Over

namespace LCCat

/-- Lemma 21.31.9: the morphism property of proper maps in `LCCat`. -/
@[stacks 0EZI "proper morphisms in LC"]
abbrev proper : MorphismProperty LCCat.{u} :=
  fun _ _ f ↦ IsProperMap f.hom

end LCCat

end
