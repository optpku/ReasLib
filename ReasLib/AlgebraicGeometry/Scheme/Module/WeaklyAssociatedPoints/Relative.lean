/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints

/-!
# Scheme fibers and weakly associated points

This module brings together scheme-theoretic fibers and the weakly associated point
interface for scheme modules. The fiber over a point is formed by base change to
its residue field.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules
