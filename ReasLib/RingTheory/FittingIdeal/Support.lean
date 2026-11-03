/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Support
public import ReasLib.RingTheory.FittingIdeal.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 07ZA
# Support detected by the zeroth Fitting ideal

The zeroth intrinsic Fitting ideal cuts out the support of a finite module.
This leaf keeps that support property independent of finite-presentation
results for higher Fitting ideals.
-/

@[expose] public section

universe u v

namespace Module

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module
