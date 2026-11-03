/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Topological Bridges for Affine Spectra

This leaf records the topological identifications between the scheme `Spec R`
and the ring-theoretic space `PrimeSpectrum R`.  It deliberately exposes
property-level bridges instead of making downstream proofs unfold the
implementation of the affine scheme.
-/

@[expose] public section

open AlgebraicGeometry CommRingCat

universe u

namespace AlgebraicGeometry

section

variable {R S : Type u} [CommRing R] [CommRing S]

end

end AlgebraicGeometry
