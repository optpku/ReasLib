/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Catenary.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Prime chains in catenary spectra

`IsCatenaryRing` remains the ring-level owner.  This leaf exposes the
prime-interval views used by commutative-algebra arguments, without storing a
second catenary structure or a private prime/irreducible-closed equivalence.
-/

universe u

open Set Order

namespace IsCatenaryRing

variable {R : Type u} [CommRing R] [IsCatenaryRing R]

/- Proof strategy: transport the interval to irreducible closed subsets using
`PrimeSpectrum.pointsEquivIrreducibleCloseds`, then use the finite-codimension
field of `TopologicalSpace.CatenarySpace` and the flag bound. -/

/- Proof strategy: transport both maximal chains to the irreducible-closed
interval and apply `CatenarySpace.maximalIrreducibleClosedChainsHaveLength`. -/

end IsCatenaryRing

