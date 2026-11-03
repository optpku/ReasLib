/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.HilbertSamuel.Degree
public import ReasLib.RingTheory.Ideal.HilbertSamuel.Finiteness
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hilbert--Samuel Polynomials and Finite-Colength Submodules

@stack 00KB

This file contains the reusable polynomial-growth consequences of replacing a
finite module by a finite-colength submodule.
-/

@[expose] public section

open Filter

universe u v

namespace Ideal.HilbertSamuel

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

end Ideal.HilbertSamuel
