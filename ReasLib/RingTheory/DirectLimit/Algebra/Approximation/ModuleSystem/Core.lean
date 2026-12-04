/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.BaseChange.Bijective
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Foundations for module systems over directed ring approximations

This module brings together directed approximations of commutative-ring homomorphisms
and the tensor product tools for extending scalars along the stage maps. It also
re-exports finite presentation for modules and the canonical comparison maps for
base change of the ring approximation.
-/

@[expose] public section

open scoped TensorProduct

universe u v x y

noncomputable section

namespace Ring.DirectLimit.Algebra.Approximation

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {f : R →+* S}

/-
The ring approximation and the module system are intentionally separate.  The
former carries only the directed ring data; this structure adds the module
maps and their base-change laws without imposing finite type hypotheses.
-/

namespace ModuleSystem

variable {M : Type x} [AddCommGroup M] [_root_.Module S M]

end ModuleSystem

end Ring.DirectLimit.Algebra.Approximation
