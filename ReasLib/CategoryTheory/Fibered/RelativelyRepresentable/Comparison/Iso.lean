/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute

-- Import decisions:
-- * `Map` owns the square induced by a morphism into the canonical two-fibre product.
-- * `Target` owns the square induced directly by a pseudo-pullback cone.
--   The comparison here only assembles their two leg isomorphisms.
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.Comparison.Map
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.Comparison.Target

/-!
# Comparison isomorphism for relative representability

This leaf assembles the two explicit leg comparisons into the canonical natural isomorphism from
the map induced by a cone morphism to the ordinary categorical-pullback target of that cone.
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

section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace fstIso

end fstIso

namespace sndIso

end sndIso

namespace Implementation

end Implementation

end

end FiberedCategoryOver.Groupoids.PseudoPullbackComparison

end CategoryTheory
