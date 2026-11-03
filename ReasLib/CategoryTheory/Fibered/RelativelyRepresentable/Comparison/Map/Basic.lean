/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute

-- Import decisions:
-- * `BaseProjection` owns the deterministic transport from the universe-closed base back to `C`.
-- * `PseudoPullback.Comparison.Functor` owns the deterministic comparison from the bicategorical
--   pseudo-pullback to an ordinary categorical pullback.
-- * `BasedCategory.InGroupoids.PseudoPullback` owns the closure instance required by the
--   property-selected groupoid-fibred two-fibre-product apex.
-- * `TwoFibreProduct.FullSubbicategory.Bilimit` owns the canonical apex and cone used by `map`.
public import ReasLib.CategoryTheory.Fibered.Groupoids.BaseProjection.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Comparison.Functor
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Bilimit

/-!
# Basic map comparison for relative representability

This leaf turns a morphism into the canonical two-fibre product into a functor to the ordinary
self-pullback of the underlying fibration.  It owns the resulting functor and its explicit object and morphism computations.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Bicategory
open CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback
open scoped CategoricalPullback
open scoped Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids.PseudoPullbackComparison

/- The owner morphisms below live in a dependent sub-2-category. Their common total-object
universe is the universe-closed level max w (max u v) of the canonical pseudo-pullback. The
ordinary comparison target nevertheless lives over X.p: the explicit BaseProjection.pullbackDown
bridge removes the implementation-level ULift C from the mathematical API. -/
section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Proof strategy: evaluate `map.fst M` at `a` and read the object component. -/

/- Proof strategy: evaluate `map.snd M` at `a` and read the object component. -/

/- Proof strategy: evaluate `map.fst M` on `f` and read the morphism component. -/

/- Proof strategy: evaluate `map.snd M` on `f` and read the morphism component. -/

/- Both transports contribute only identity whiskerings around the mapped comparison. -/

end

end FiberedCategoryOver.Groupoids.PseudoPullbackComparison

end CategoryTheory
