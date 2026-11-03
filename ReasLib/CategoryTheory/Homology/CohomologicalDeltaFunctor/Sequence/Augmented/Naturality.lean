/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Category

public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Sequence.Augmented
public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Sequence.Naturality
public import ReasLib.CategoryTheory.ComposableArrows.ZeroPrecomp.Map
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Naturality of Augmented Cohomological Windows

The standard low-degree sequence beginning at the zero object is natural in
maps of short exact complexes and in morphisms of cohomological delta
functors.  Both actions are obtained from functorial zero precomposition.
-/

open CategoryTheory.ComposableArrows
open CategoryTheory.Limits
open scoped ZeroObject

noncomputable section

universe vA uA vB uB

namespace CategoryTheory.CohomologicalDeltaFunctor.augmentedWindow

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B] [HasZeroObject B]

end CategoryTheory.CohomologicalDeltaFunctor.augmentedWindow
