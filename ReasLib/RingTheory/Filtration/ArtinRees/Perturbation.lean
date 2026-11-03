/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Filtration.ArtinRees.LinearMap
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Perturbing exact complexes under Artin-Rees bounds

@stack 07VE

Sufficiently high-order perturbations preserve an Artin-Rees bound, and over a finite module with
the ideal in the Jacobson radical they preserve exactness.
-/

open scoped Pointwise
open LinearMap

universe u v w x

variable {A : Type u} [CommRing A]
variable {L : Type v} [AddCommGroup L] [Module A L]
variable {M : Type w} [AddCommGroup M] [Module A M]
variable {N : Type x} [AddCommGroup N] [Module A N]
variable {I : Ideal A} {c : ℕ}
variable {f f' : L →ₗ[A] M} {g g' : M →ₗ[A] N}

namespace LinearMap.IsArtinReesBound

end LinearMap.IsArtinReesBound

namespace Function.Exact

end Function.Exact

section Source

variable [hA : IsNoetherianRing A]
variable [hL : Module.Finite A L] [hM : Module.Finite A M] [hN : Module.Finite A N]

end Source
