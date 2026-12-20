/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Iterated
public import ReasLib.Algebra.Module.LocalizedModule.Equiv
public import ReasLib.Algebra.Module.LocalizedModule.Iterated
public import ReasLib.Algebra.Module.LocalizedModule.Units
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical Product Comparison for Iterated Principal Localizations

This leaf upgrades the certificate-based comparison in
`LocalizedModule.Away.Iterated` to the canonical equivalence between the
correctly based iterated localization and localization away from a product.

@stack 051T
-/

@[expose] public section

universe u v

noncomputable section

namespace LocalizedModule.Away.Iterated

variable {R : Type u} [CommSemiring R]

/-- Reindex a principal localized module along an equality of its
distinguished denominators. -/
@[stacks 051T "principal localized module denominator transport"]
noncomputable def denominatorEquiv {a b : R} (M : Type v)
    [AddCommMonoid M] [Module R M] (h : a = b) :
    LocalizedModule.Away a M ≃ₗ[R] LocalizedModule.Away b M :=
  h.rec (LinearEquiv.refl R (LocalizedModule.Away a M))

end LocalizedModule.Away.Iterated
