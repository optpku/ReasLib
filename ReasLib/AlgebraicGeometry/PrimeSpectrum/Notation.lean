/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute
import ReasLib.Tactic.StacksAttribute

/-!
# Textbook notation for prime spectra
-/

@[expose] public section

namespace PrimeSpectrum

universe u

variable {R : Type u} [CommSemiring R]

/-- Textbook notation for the basic open of `Spec(R)` on which `f` does not vanish. -/
scoped[PrimeSpectrum] notation "D(" f ")" => basicOpen f

/-- Textbook notation for the zero locus in `Spec(R)` of a set of elements. -/
scoped[PrimeSpectrum] notation "V(" T ")" => zeroLocus T

add_to_stacks 00DZ PrimeSpectrum.mem_zeroLocus
add_to_stacks 00DZ PrimeSpectrum.mem_basicOpen

end PrimeSpectrum
