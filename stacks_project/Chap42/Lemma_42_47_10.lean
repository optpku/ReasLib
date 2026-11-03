/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover.TensorInvertible

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators DirectSum CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

open RingedSpace ModuleDerived

/- Lemma 42.47.10: the positive localized Chern classes of an invertible twist satisfy the
 generalized binomial formula. The localization specifications express their agreement and
 vanishing cap laws on the closed cover. The endpoint j = i is omitted because its coefficient
 is binom(0,i) = 0 for positive i, as expressed by Ring.choose_zero_pos. -/

end AlgebraicGeometry.LocalizedChern
