/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Module
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Support under scalar extension

This leaf owns the support formula for the canonical tensor-product base
change.  The ambient algebra map is the only structural input; chapter files
should use this owner instead of carrying a numbered theorem name.

@stack 0BUR
-/

@[expose] public section

universe u v w

open PrimeSpectrum
open scoped TensorProduct

namespace Module

variable {R : Type u} {R' : Type v} {M : Type w}
variable [CommRing R] [CommRing R'] [Algebra R R']
variable [AddCommGroup M] [Module R M] [Module.Finite R M]

end Module
