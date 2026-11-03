/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Smooth.AdicCompletion
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Kaehler.Retraction

/-!
# Completions of Formally Smooth Retractions

This leaf records the finite-free conormal form of the formal-power-series
description of the completion of a formally smooth algebra retraction.
-/

@[expose] public section

open scoped TensorProduct

namespace Algebra.FormallySmooth.Retraction

universe u v

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Algebra.FormallySmooth.Retraction
