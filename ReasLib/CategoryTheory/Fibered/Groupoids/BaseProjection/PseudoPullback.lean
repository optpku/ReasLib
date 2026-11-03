/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

-- Import decisions:
-- * `CategoricalPullback.Diagonal.Basic` owns common-base postcomposition.
-- * `CategoricalPullback.Equivalences.Legs` owns transport along the two leg isomorphisms.
-- * `Groupoids.Base` owns the universe-closed identity fibration and its canonical
--   base projection.
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Diagonal.Basic
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Equivalences.Legs
public import ReasLib.CategoryTheory.Fibered.Groupoids.Base

/-!
# Base-projection pseudo-pullback comparison

This leaf removes the universe-closed identity-fibration base from the self-pullback of a
groupoid-fibred category. It is independent of relative representability and of any
pseudo-pullback cone comparison that later uses it.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback
open scoped CategoricalPullback

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids
namespace BaseProjection

/- Notation decision: no notation is introduced. The direction encoded by pullbackDown is
important at its use sites and should remain visible. -/

/- Proof strategy: evaluate `pullbackDown_fst X` at `x` and read the object component. -/

/- Proof strategy: evaluate `pullbackDown_snd X` at `x` and read the object component. -/

/- Both structural-map formulas are computed directly from the explicit cospan maps. -/

/- Proof strategy: evaluate `pullbackDown_fst X` on `f` and read the map component. -/

/- Proof strategy: evaluate `pullbackDown_snd X` on `f` and read the map component. -/

/- The inverse postcomposes the structural isomorphism with the explicit `baseSection`.
Both composites have identity components on the two legs; the structural-map calculations
above prove their compatibility without using the deferred base-change property instances. -/

end BaseProjection
end FiberedCategoryOver.Groupoids

end CategoryTheory
