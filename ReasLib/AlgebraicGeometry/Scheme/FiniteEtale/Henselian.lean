/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Henselian

/-!
# Finite étale covers, proper morphisms, and henselian rings

This module re-exports the category of finite étale covers and its pullback
functors. It also provides access to scheme fibers, proper morphisms, and
henselian rings, the ingredients for comparing covers of schemes over
henselian local rings with covers of their closed fibers.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
