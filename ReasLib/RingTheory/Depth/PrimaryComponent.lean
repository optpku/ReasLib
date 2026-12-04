/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import ReasLib.RingTheory.Module.Support.FiniteLength
public import ReasLib.RingTheory.Depth

/-!
# Primary components, module support, and depth

This module re-exports primary components, which collect the elements
annihilated by powers of a given ideal. It also brings together the
interfaces for module support and length and for depth with respect to an
ideal, including depth at the maximal ideal of a local ring.
-/

@[expose] public section

universe u v

open IsLocalRing
open scoped ENat

namespace Module

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

end Module
