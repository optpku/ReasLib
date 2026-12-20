/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak

/-!
# Finite presentation detected by prime localizations

This leaf owns the finite family of prime localizations which detects equality, together with
the flat finite-presentation descent criteria for polynomial modules and finite-type algebras.

@stack 053A
@stack 053B
@stack 05GS
-/

@[expose] public section

open scoped TensorProduct

-- Local instance justification (instance diamond): use the polynomial right-factor action in
-- the iterated tensor product occurring in the localized module statement.
attribute [local instance] Algebra.TensorProduct.rightAlgebra

universe u v w

namespace PrimeLocalization

/-- A finite family of prime localizations of `R` detects equality when the diagonal map from
`R` to their dependent product is injective. -/
@[stacks 05GS "prime localizations detecting equality"]
def DetectsEquality (R : Type u) [CommRing R] : Prop :=
  ∃ s : Finset (PrimeSpectrum R),
    Function.Injective
      (fun r : R ↦ fun p : s ↦ algebraMap R (Localization.AtPrime p.1.asIdeal) r)

namespace DetectsEquality

end DetectsEquality

end PrimeLocalization

namespace Module.FinitePresentation

end Module.FinitePresentation

namespace Algebra.FinitePresentation

end Algebra.FinitePresentation
