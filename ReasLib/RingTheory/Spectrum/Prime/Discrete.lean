/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.LocallyNilpotent

@[expose] public section

/-!
# Discrete prime spectra from the Jacobson radical

This leaf packages the exact criterion relating a discrete prime spectrum to a
finite maximal spectrum and a locally nilpotent Jacobson radical.  The
topological and Krull-dimension consequences are explicit theorems rather than
global instances: their hypotheses are data of a particular argument and
cannot be inferred by typeclass search.
-/

universe u

namespace PrimeSpectrum

variable {R : Type u} [CommRing R]

/-! ### The finite-Jacobson criterion -/

namespace Jacobson

end Jacobson

end PrimeSpectrum

namespace MaximalSpectrum

variable {R : Type u} [CommRing R]

/-! ### The localization-product equivalence -/

namespace Jacobson

end Jacobson

end MaximalSpectrum
