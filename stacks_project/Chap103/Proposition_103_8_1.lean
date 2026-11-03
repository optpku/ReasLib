/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.FlatBaseChange.Properties
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.FlatBaseChange.Pullback
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.FlatBaseChange.Comparison
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback
public import stacks_project.Chap96.Lemma_96_12_4
public import stacks_project.Chap103.Lemma_103_7_2
public import stacks_project.Chap103.Lemma_103_7_3
public import stacks_project.Chap104.Definition_104_5_1_LQCohFbc
public import stacks_project.Chap103.Proposition_103_8_1_FppfSheaf
import StacksCheckRecall

/-! # Locally quasi-coherent modules with flat base change

The seven stability and topology-comparison assertions for algebraic stacks.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.GroupoidsOver CategoryTheory.ObjectProperty
open scoped Bicategory

universe u v w

/- Proposition 103.8.1 (4)(a): higher direct images agree after restricting the
actual enlarged fppf higher direct image to the enlarged étale category. -/

/- Proposition 103.8.1 (1): locally quasi-coherent modules with flat base change
are fppf sheaves. -/

/- Proposition 103.8.1 (2): both ambient module categories contain the indicated
weak Serre subcategory. -/

/- Proposition 103.8.1 (3): arbitrary pullback preserves the subcategory. -/

/- Proposition 103.8.1 (4)(a): total direct images agree on degree-zero inputs,
using actual derived direct image and derived topology restriction. -/

/- Proposition 103.8.1 (4)(b): higher direct images remain in the enlarged
locally quasi-coherent flat-base-change class. -/

/- Proposition 103.8.1 (5): colimits exist and agree with both ambient colimits. -/

section Colimits

variable {S : Scheme.{u}} (X : GroupoidsOver S) 
  (J : Type v) [Category.{w} J] [HasColimitsOfShape J AddCommGrpCat.{u}]

end Colimits

/- Proposition 103.8.1 (6): the ambient tensor product remains in the subcategory. -/

/- Proposition 103.8.1 (7): internal Hom from any finitely presented module
into a module in the subcategory remains in the subcategory. -/

