/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import ReasLib.CategoryTheory.Sites.Cohomology.Derived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Global boundary maps

The connecting morphism of a short exact sequence of additive sheaves is a concrete map on
global sections.  This leaf owns that map independently of any ringed-space or square-zero
specialization; those specializations only supply a scalar action on its target.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasSheafify J AddCommGrpCat.{w}]
variable [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]
variable [HasExt.{w} (Sheaf J AddCommGrpCat.{w})]

end CategoryTheory.ShortComplex.ShortExact
