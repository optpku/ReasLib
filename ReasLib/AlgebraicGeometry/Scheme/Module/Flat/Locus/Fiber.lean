/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.EtaleNeighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Descent

/-!
# Fibers, étale neighborhoods, and flatness descent

This module re-exports scheme fibers and the tools for working with relative
flatness and finite presentation on elementary étale neighborhoods. The
descent imports supply fpqc covers and flat morphisms for relating flatness
after pullback to flatness on the original scheme.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
