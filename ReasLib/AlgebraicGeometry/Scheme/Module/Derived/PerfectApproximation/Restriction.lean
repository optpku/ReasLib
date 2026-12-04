/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PerfectApproximation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback

/-!
# Perfect approximation and restriction to opens

This module gathers the support and cohomology interfaces used for perfect
approximation, together with pullback of derived modules with quasi-coherent
cohomology. The pullback imports include restriction along open immersions
on the unbounded, bounded-above, bounded-below, and bounded derived
categories.
-/

@[expose] public section

open CategoryTheory
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.HasPerfectApproximation

end AlgebraicGeometry.Scheme.HasPerfectApproximation
