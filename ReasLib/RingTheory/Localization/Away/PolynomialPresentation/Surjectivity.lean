/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Localization.Away.PolynomialPresentation
public import ReasLib.RingTheory.AbsolutelyIntegrallyClosed

/-!
# Polynomial presentations of localizations and absolute integral closure

This module re-exports constructions for presenting localizations of polynomial
rings by adjoining a root, including explicit inverses for the denominators.
It also re-exports the property that every monic polynomial over an absolutely
integrally closed ring splits.
-/

namespace Localization.Away.PolynomialPresentation

open Polynomial

universe u v

noncomputable section

end
end Localization.Away.PolynomialPresentation
