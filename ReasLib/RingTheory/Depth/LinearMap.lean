/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Depth.Exact
public import ReasLib.Algebra.Module.Finite.Kernel
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Depth bounds for linear maps

This leaf packages the kernel and range forms of the depth lemma for a
single linear map.  It lets homological arguments use a concrete map without
rebuilding its short exact kernel--image row or installing proof-local
finiteness instances.

@stack 00LX
@stack 00LI
@stack 0AV5
-/

@[expose] public section

open scoped ENat

universe u v w

namespace LinearMap

section DepthBounds

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M : Type v} {N : Type w}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

end DepthBounds

section Surjective

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M : Type v} {N : Type w}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

end Surjective

section Hom

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
variable {N : Type w} [AddCommGroup N] [Module R N] [Module.Finite R N]

end Hom

end LinearMap
