/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived

/-!
# K-injective total right derived functors

This module re-exports the K-injective specialization of total right derived
functors for additive functors out of Grothendieck abelian categories. It also
exposes the cochain comparison maps and the descent of cochain comparisons
through the homotopy quotient to use the right derived functor's universal
property.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w wB uA uB vA vB

namespace CategoryTheory.Functor.RightDerived.KInjective

end CategoryTheory.Functor.RightDerived.KInjective
