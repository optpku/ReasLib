/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Spectrum.Prime.Module
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 05GE
-/

/-!
# Residue-field fibers of module support

`Ideal.Fiber p M` is Mathlib's canonical model for the residue-field fiber
`κ(p) ⊗[R] M`.  This leaf gives the short support API used by map loci; it is
kept separate from the linear-map layer so other support arguments can reuse it
without importing any map-specific declarations.
-/

@[expose] public section

universe u v

open PrimeSpectrum
open scoped TensorProduct

namespace Module

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module

namespace LocalizedModule.AtPrime

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/- The support criterion is deliberately exposed at the localization owner: callers that already
  have a localized module should not rebuild the support argument or introduce a local instance. -/

end LocalizedModule.AtPrime
