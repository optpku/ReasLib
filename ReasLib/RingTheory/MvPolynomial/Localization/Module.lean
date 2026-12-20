/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Localization.Module

@[expose] public section

/-!
# Modules over Coefficient-Localized Multivariate Polynomial Rings

This leaf transports the canonical module structure on a localized module over
`Localization.Away (MvPolynomial.C f)` to the normalized polynomial chart
`MvPolynomial σ (Localization.Away f)`.  The resulting scalar actions are
named, rather than global instances: the localized-module carrier can have
other legitimate scalar presentations.

@stack 051T
-/

universe u v w

namespace MvPolynomial.Localization

variable {σ : Type u} {A : Type v} [CommRing A]
variable {N : Type w} [AddCommMonoid N] [Module (MvPolynomial σ A) N]

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Tag `051T`: the action of the coefficient-localized polynomial ring on
the localization of a polynomial module away from `C f`. -/
@[reducible, stacks 051T "coefficient polynomial localized module action"]
noncomputable def awayCModule (f : A) :
    Module (MvPolynomial σ (Localization.Away f))
      (LocalizedModule.Away (MvPolynomial.C (σ := σ) f) N) :=
  Module.compHom (LocalizedModule.Away (MvPolynomial.C (σ := σ) f) N)
    (awayCAlgEquiv (σ := σ) f).symm.toRingHom

/-- Tag `051T`: the `Localization.Away f`-action on a coefficient-away
localized polynomial module, induced directly by the canonical localization
map along `MvPolynomial.C`. -/
@[reducible, stacks 051T "coefficient polynomial localized base module action"]
noncomputable def awayCBaseModule (f : A) :
    Module (Localization.Away f)
      (LocalizedModule.Away (MvPolynomial.C (σ := σ) f) N) :=
  Module.compHom (LocalizedModule.Away (MvPolynomial.C (σ := σ) f) N)
    (Localization.awayMap (MvPolynomial.C (σ := σ) : A →+* MvPolynomial σ A) f)

end MvPolynomial.Localization

/-! The coefficient-away module actions are canonical for this normalized
presentation, but the same localized-module carrier also has other useful
scalar descriptions.  Enable this scope only when the normalized chart is the
intended presentation. -/

section

open scoped MvPolynomial.Localization

variable {σ : Type u} {A : Type v} [CommRing A]
variable {N : Type w} [AddCommMonoid N] [Module (MvPolynomial σ A) N]
variable (f : A)

attribute [local instance] MvPolynomial.algebraMvPolynomial

end
