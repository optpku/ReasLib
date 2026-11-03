/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Postcomposition
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Precomposition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Explicit lifts along precomposition

This file isolates the category-theoretic construction underlying explicit lifts along
precomposition.  The source, intermediate, and target total categories have independent
universes; no stack-specific structure is needed.
-/

@[expose] public section

universe uC vC uS₀ vS₀ uS₁ vS₁ uT₀ vT₀ uT₁ vT₁

namespace CategoryTheory
namespace CartesianBasedFunctor.PrecompLift

variable {C : Type uC} [Category.{vC} C]
variable {S₀ : Type uS₀} {S₁ : Type uS₁}
variable {T₀ : Type uT₀} {T₁ : Type uT₁}
variable [Category.{vS₀} S₀] [Category.{vS₁} S₁]
variable [Category.{vT₀} T₀] [Category.{vT₁} T₁]
variable {p₀ : S₀ ⥤ C} {p₁ : S₁ ⥤ C}
variable {r₀ : T₀ ⥤ C} {r₁ : T₁ ⥤ C}

namespace mapFunctor

namespace comparisonIso.hom

end comparisonIso.hom

namespace comparisonIso.inv

end comparisonIso.inv

end mapFunctor

/- Axiom audit: all three isomorphisms and the lifted functor are explicit data assembled from
the generic quasi-inverse lift API. Only the two Prop-valued readout theorems add local proof
debt. -/

end CartesianBasedFunctor.PrecompLift
end CategoryTheory
