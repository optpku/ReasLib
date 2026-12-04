/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Inseparable
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Going down and localization imports

This module re-exports going down for prime ideals and localization at the powers
of a single element. It also re-exports topological inseparability and the
construction of the Gaussian integers.
-/

@[expose] public section

noncomputable section

open PrimeSpectrum Localization

universe u

namespace GoingUpDown.Localization

end GoingUpDown.Localization
