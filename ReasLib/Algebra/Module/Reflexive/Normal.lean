/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import ReasLib.Algebra.Module.Reflexive.GenericFiber
public import ReasLib.RingTheory.Normal.Ring

/-!
# Reflexive modules over normal domains

This leaf owns the height-one localization intersection and the resulting characterizations of
finite reflexive modules over Noetherian normal domains.

@stack 0AVB
@stack 0AVC
@stack 0BM4
-/

@[expose] public section

open Module
open LocalizedModule (liftOfLE mkLinearMap)
open scoped nonZeroDivisors

universe u v

namespace Module

/-- The intersection of the height-one localizations of a module inside its generic
localization. -/
@[stacks 0AVB "height-one localization intersection", stacks 0AVC "height-one localization intersection"]
noncomputable abbrev heightOneLocalizationIntersection
    (R : Type u) (M : Type v)
    [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] :
    Submodule R (LocalizedModule R⁰ M) :=
  ⨅ p : { p : PrimeSpectrum R // p.asIdeal.height = 1 },
    LinearMap.range
      (liftOfLE p.1.asIdeal.primeCompl R⁰
        (Ideal.primeCompl_le_nonZeroDivisors p.1.asIdeal))

end Module

namespace Module.IsReflexive

end Module.IsReflexive

namespace Module.Dual

end Module.Dual

namespace integralClosure

end integralClosure
