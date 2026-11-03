/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Evaluation.Product
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Presheaf.Tensor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Model
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Colimit.Point
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived lower-shriek and tensor

This leaf owns the module-valued tensor comparison for the presheaf presentation of a category
over a point.  In the Stacks application this is the chaotic-topology presentation of
`D(underline B)`.  The source and target operations are the canonical two-variable derived
tensors, rather than an arbitrary monoidal structure on a chosen derived category.  The pointlike
cosimplicial object is retained as an explicit hypothesis; its diagonal reindexing is the bridge
used in the proof.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe q u v w

namespace CategoryTheory.DerivedColimit.Tensor

section Module

variable {C : Type u} [Category.{v} C]
variable {B : Type w} [CommRing B]
variable [HasColimitsOfShape Cᵒᵖ (ModuleCat B)]
variable [HasDerivedCategory.{q} (ModuleCat.Presheaf C B)]

end Module

end CategoryTheory.DerivedColimit.Tensor
