/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.Affine
import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak.Restriction

/-!
# Pushforwards and weakly associated points

This module re-exports the stalkwise theory of weakly associated points of scheme
modules and the quasi-coherent pushforward along quasi-compact, quasi-separated
morphisms. It also exposes the theory of finite morphisms of schemes.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules
