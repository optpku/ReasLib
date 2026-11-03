/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Sequence.Augmented.Naturality
public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Sequence.Functoriality
public import ReasLib.CategoryTheory.ComposableArrows.ZeroPrecomp.Functor
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Functorial Augmented Cohomological Windows

Augmented low-degree windows form a functor on short exact complexes and
vary functorially with the cohomological delta functor.
-/

open CategoryTheory.ComposableArrows
open CategoryTheory.Limits

noncomputable section

universe vA uA vB uB

namespace CategoryTheory.CohomologicalDeltaFunctor.augmentedWindow

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B]

variable [HasZeroObject B]

end CategoryTheory.CohomologicalDeltaFunctor.augmentedWindow
