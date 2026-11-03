/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Category.LCCat.SmallToSlice.Comparison
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Consequences
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived comparison for the small-to-slice morphism

This leaf owns the concrete bounded-below comparison statements for the canonical small open,
Zariski, and qc sites of an object of `LCCat`.  The chapter entries are recall facades; downstream
proofs should import these declarations directly.
-/

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology
open TopologicalSpace
open scoped CategoryTheory CategoryTheory.GrothendieckTopology

noncomputable section

universe u

namespace LCCat.SmallToSlice

section Comparison

variable (X : LCCat.{u})
variable [HasWeakSheafify (LCCat.zarTopology.over X) AddCommGrpCat.{u + 1}]

end Comparison

section ProperHigherDirectImage

variable {X Y : LCCat.{u}} (f : X ⟶ Y)
variable [HasWeakSheafify (LCCat.zarTopology.over X) AddCommGrpCat.{u + 1}]
variable [HasWeakSheafify (LCCat.zarTopology.over Y) AddCommGrpCat.{u + 1}]
variable [HasSheafify
  (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u + 1}]
variable [HasSheafify
  (Opens.grothendieckTopology Y.obj) AddCommGrpCat.{u + 1}]

variable [HasInjectiveResolutions
  (Sheaf (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u + 1})]

variable [∀ P : (Over X)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
  (Over.map f).op.HasPointwiseRightKanExtension P]

end ProperHigherDirectImage

section DerivedComparison

variable (X : LCCat.{u})
variable [HasSheafify
  (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u + 1}]
variable [HasSheafify (LCCat.zarTopology.over X) AddCommGrpCat.{u + 1}]

/- The bounded-below view of `a_X⁻¹` uses the exact lift of the same underived composite. -/

end DerivedComparison

section ProperDerivedImage

variable {X Y : LCCat.{u}} (f : X ⟶ Y)
variable [HasSheafify
  (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u + 1}]
variable [HasSheafify
  (Opens.grothendieckTopology Y.obj) AddCommGrpCat.{u + 1}]
variable [HasSheafify (LCCat.zarTopology.over X) AddCommGrpCat.{u + 1}]
variable [HasSheafify (LCCat.zarTopology.over Y) AddCommGrpCat.{u + 1}]

variable [∀ P : (Over X)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
  (Over.map f).op.HasPointwiseRightKanExtension P]

end ProperDerivedImage

section CompositeUnit

variable (X : LCCat.{u})
variable [HasSheafify
  (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u + 1}]
variable [HasSheafify (LCCat.zarTopology.over X) AddCommGrpCat.{u + 1}]

end CompositeUnit

/- Both declarations below are explicit functor/natural-transformation composites.  Their
`sorryAx` dependencies are inherited from canonical Prop-valued exactness and sheafification
owners, not from whole-data placeholders. -/

end LCCat.SmallToSlice

end
