/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.HilbertSamuel.Dimension
public import ReasLib.RingTheory.Ideal.OfDefinition.ZeroLocus

/-!
# One-dimensional local rings

This leaf exposes the source conditions for dimension one as a reusable Hilbert--Samuel API.  The
dimension and degree owners remain in `Ideal.HilbertSamuel.Dimension`; the source-facing zero-locus,
radical, and ideal-of-definition clauses are kept as direct propositions rather than wrapper
definitions.

@stack 00KK
-/

@[expose] public section

universe u

open Ideal PrimeSpectrum IsLocalRing

namespace Ideal.HilbertSamuel

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

end Ideal.HilbertSamuel

end
