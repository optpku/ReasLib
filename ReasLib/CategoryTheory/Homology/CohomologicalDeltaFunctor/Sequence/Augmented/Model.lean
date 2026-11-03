/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Sequence.Augmented.Naturality
public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Sequence.Model.Computation
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Model Maps of Augmented Cohomological Windows

This leaf records the tail and component computations for the action of a
delta-functor morphism on the augmented low-degree exact window.
-/

open CategoryTheory.ComposableArrows
open CategoryTheory.Limits
open scoped ZeroObject

noncomputable section

universe vA uA vB uB

namespace CategoryTheory.CohomologicalDeltaFunctor.augmentedWindow

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B] [HasZeroObject B]
variable {F G : CohomologicalDeltaFunctor A B} 
variable {S : ShortComplex A} (hS : S.ShortExact)

end CategoryTheory.CohomologicalDeltaFunctor.augmentedWindow
