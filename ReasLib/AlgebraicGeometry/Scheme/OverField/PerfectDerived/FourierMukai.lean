/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.FourierMukai
public import ReasLib.AlgebraicGeometry.Scheme.OverField.PerfectDerived

/-!
# Fourier–Mukai transforms over a field

This module re-exports scheme-level Fourier–Mukai material alongside perfect
derived categories over a field and the API for proper morphisms. The
geometric setup is a kernel on the product, with pullback from one factor,
derived tensor with the kernel, and derived pushforward to the other factor.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.SchemeOverField.PerfectDerived

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField.PerfectDerived

end AlgebraicGeometry.SchemeOverField.PerfectDerived

end
