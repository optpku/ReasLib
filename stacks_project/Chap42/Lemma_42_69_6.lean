/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowGroup.FirstChern.DenominatorProduct
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.MeromorphicSection.ComponentRestriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.MeromorphicSection.Denominator.Product.Exact

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.DenominatorProduct

open MeromorphicSection

/- Lemma 42.69.6 (1): the denominator-product inclusion gives the first short exact
sequence. -/

/- Lemma 42.69.6 (2): the regular meromorphic section induces a denominator-product
morphism `Iℱ ⟶ ℱ ⊗ ℒ`. -/

/- Lemma 42.69.6 (3): an explicit denominator-product section morphism gives the
second short exact sequence. -/

/- Lemma 42.69.6 (4): both coherent quotient sheaves are supported in relative
`δ`-dimension at most `k`. -/

/- Lemma 42.69.6 (5): the section restricts to a regular meromorphic section on
every irreducible component of relative `δ`-dimension `k + 1`. -/

/- Lemma 42.69.6 (6): the difference of the associated cycles of `Q₂` and `Q₁`
is the multiplicity-weighted sum of the componentwise divisors. -/

/- Lemma 42.69.6 (7): in the Chow group, the quotient-cycle difference is the
first Chern class of `ℒ` capped with the degree-`k + 1` associated cycle of `ℱ`. -/

end AlgebraicGeometry.Scheme.Modules.DenominatorProduct
