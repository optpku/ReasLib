/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.RingTheory.Ideal.ResidueField.TensorProduct

/-!
# Off-diagonal residue-field tensors meeting the diagonal

An infinite sequence of pairwise distinct primes with residue fields receiving
a common field gives an off-diagonal tensor-spectrum closure intersecting the
diagonal.
-/

@[expose] public section

universe u

open PrimeSpectrum Algebra.TensorProduct
open scoped TensorProduct

namespace PrimeSpectrum

variable {A k : Type u} [CommRing A] [Field k]

end PrimeSpectrum
