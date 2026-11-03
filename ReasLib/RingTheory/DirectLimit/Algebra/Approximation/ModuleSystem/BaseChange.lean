/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.ModuleSystem.Core
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change for directed module systems

This leaf is the neutral owner of the tensor maps and linear equivalences
attached to a directed module system.  The finite-type approximation API is a
thin compatibility layer in `Approximation.Module.BaseChange`.
-/

@[expose] public section

open scoped TensorProduct

universe u v x y

noncomputable section

namespace Ring.DirectLimit.Algebra.Approximation

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace ModuleSystem

/-
The algebra and restriction-of-scalars instances below are selected by the
particular transition or stage.  They are therefore kept local rather than
registered globally; these named maps are the reusable interface for callers.
-/

variable {f : R →+* S} {M : Type x} [AddCommGroup M] [_root_.Module S M]

end ModuleSystem

end Ring.DirectLimit.Algebra.Approximation
