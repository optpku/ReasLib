/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.Order.WithBotTop
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension.KrullDimension
public import stacks_project.Chap51.Lemma_51_4_1
public import stacks_project.Chap51.Lemma_51_4_6
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.DerivedCategory
open CategoryTheory.DerivedCategory.LocalCohomology

universe u

namespace Ideal.LocalCohomology

/- Lemma 51.4.7 (1): local cohomology with support in `V(I)` of an arbitrary finite module
vanishes in every degree strictly above the Krull dimension of its support. -/

/- Lemma 51.4.7 (2): for a nontrivial ring, the local-cohomological dimension of a finitely
generated ideal is at most the Krull dimension of the ambient ring. The all-ring bound is
truncated below by `-1`, since the zero ring has Krull dimension `-∞` in the right-hand side
convention while local-cohomological dimension is bounded below by `-1`. -/

/- The unrestricted all-ring form of the dimension estimate. -/

end Ideal.LocalCohomology
