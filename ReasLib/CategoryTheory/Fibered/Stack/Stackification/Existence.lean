/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Criteria
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.Canonical
import Mathlib.Tactic.CrossRefAttribute

/-!
# Existence and uniqueness of stackifications

The universe-polymorphic owner returns a cartesian based functor from an arbitrary fibred source
to a possibly universe-enlarged stack. Uniqueness is stated once for heterogeneous cartesian
comparisons, so fixed-universe and bundled clients can specialize the same API.
-/

@[expose] public section

universe u v uX vX
universe uS₀ vS₀ uS₁ vS₁ uS₂ vS₂

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
namespace Functor.IsFibered.Stackification

/- Data audit: `presentation` uses the actual canonical target and comparison.
`ofExists` remains an explicit conversion from a caller-supplied existence witness. -/

end Functor.IsFibered.Stackification

namespace CartesianBasedFunctor.IsStackification

variable {J : GrothendieckTopology C}

variable {S₀ : Type uS₀} {S₁ : Type uS₁} {S₂ : Type uS₂}
variable [Category.{vS₀} S₀] [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₀ : S₀ ⥤ C} {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C}
variable [p₀.IsFibered] [p₁.IsFibered] [p₂.IsFibered]

/- Data audit: `Functor.IsFibered.Stackification.presentation` uses the actual
canonical target and comparison. `ComparisonChoice.of` and `ComparisonChoice.ofLiftChoice`
package supplied data, and `ComparisonChoice.ofExists` eliminates an explicitly supplied
existence witness. The unconditional `comparisonChoice` and `ComparisonChoice.comparisonIso`
no longer use separate comparison factories: their functor and isomorphism data are exactly the
fields of the canonical heterogeneous lift owner `IsStackification.liftChoice` and
`IsStackification.LiftChoice.comparisonIso` (`0435`/`04W9`). Those owners still select from
admitted lift existence/uniqueness statements; their actual construction is RL-0881, on which
RL-0843 depends. Only the equivalence proof `LiftChoice.isEquivalence` is Prop proof debt here. -/

end CartesianBasedFunctor.IsStackification

end CategoryTheory
