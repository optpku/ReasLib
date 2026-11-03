/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Cochain
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.ExtendNat.Homology
public import ReasLib.Algebra.Homology.Embedding.Functor
public import Mathlib.CategoryTheory.Abelian.RightDerived

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe w

namespace ActualResolutionComparison
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w} D]
variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

end ActualResolutionComparison
