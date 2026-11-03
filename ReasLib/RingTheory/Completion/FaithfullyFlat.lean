/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Completion.Flat
public import ReasLib.RingTheory.Ideal.Quotient.PrimeSpectrum
public import ReasLib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Faithful flatness of adic completion

The main theorem is stated with the intrinsic Jacobson-radical hypothesis;
the complete-local-ring form is an immediate reusable specialization.

@stack 00MC
-/

universe u

open IsLocalRing

namespace AdicCompletion

end AdicCompletion

