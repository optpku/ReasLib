/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.Ideal.Over
public import ReasLib.RingTheory.Localization.Away.Iterated
public import ReasLib.RingTheory.MvPolynomial.Localization

@[expose] public section

/-!
# Quotient charts after iterated coefficient localizations

This leaf owns the presentation-independent quotient chart obtained by first
localizing a multivariate polynomial coefficient ring away from `f` and then
away from the image of `g`.  Mathlib already provides the general fact that
localization commutes with quotienting; the declarations here package its
canonical coefficient-polynomial specialization and the direct final chart.
-/

universe u v

namespace MvPolynomial.Localization.Iterated

variable {σ : Type u} {R : Type v} [CommRing R]

attribute [local instance] MvPolynomial.algebraMvPolynomial

end MvPolynomial.Localization.Iterated
