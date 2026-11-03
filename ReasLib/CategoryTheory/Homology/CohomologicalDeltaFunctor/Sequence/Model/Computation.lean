/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Sequence
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Components of Exact-Window Model Maps

This leaf exposes the six components of the map of exact windows induced by
a morphism of cohomological delta functors.  Downstream code can use these
statements without unfolding `ComposableArrows.homMk₅`.
-/

universe vA uA vB uB

namespace CategoryTheory.CohomologicalDeltaFunctor.exactWindowMap

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B]
variable {F G : CohomologicalDeltaFunctor A B} (τ : Hom F G)
variable {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ)

end CategoryTheory.CohomologicalDeltaFunctor.exactWindowMap
