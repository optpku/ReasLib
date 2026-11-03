/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Zero
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Multiplicity

/-!
# Multiplicity of Zero-First-Differential Two-Periodic Complexes

This file identifies the finite homology and multiplicity of a two-periodic endomorphism
complex whose first differential is zero.
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism

variable {R : Type u} [Ring R] {M : ModuleCat.{v} R}

end CategoryTheory.TwoPeriodicEndomorphism
