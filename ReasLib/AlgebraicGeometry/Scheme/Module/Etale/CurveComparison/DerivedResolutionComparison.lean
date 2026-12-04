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

/-!
# Bounded-below right-derived functor comparisons

This module reexports the construction of maps into right-derived values from
maps of bounded-below cochain complexes, and the comparison from the right
derived functor of a composite to the composite of the right derived functors.
It also exposes the homology comparison for extending natural-number-indexed
cochain complexes to integer degrees.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe w

namespace ActualResolutionComparison
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w} D]
variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

end ActualResolutionComparison
