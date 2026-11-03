/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor amplitude under derived scalar extension

@stack 066L
@stack 068S
@stack 0DJF
@stack 0H75
@stack 0DJG

This leaf states scalar-extension stability using an explicit ring homomorphism. Keeping the map
explicit makes the API independent of downstream `Algebra` instances and tensor notation.
The rings share a universe because the current standard-universe `HasTorAmplitudeIn` surface does
not accept the universe-raised target produced by cross-universe scalar extension.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CategoryTheory.DerivedCategory

variable {R S : Type u} [CommRing R] [CommRing S]

/- Proof strategy: identify every `S`-linear tensor test of the scalar extension with the
corresponding `R`-linear tensor test by derived-tensor associativity, then reuse the original
homological support bound. -/

/- Proof strategy: base-change each degree-zero tensor test along `σ`; faithful flatness
reflects zero homology modules, so the vanishing outside `[a, b]` descends to `R`. -/

/- Proof strategy: use the scalar-tower comparison between the two restricted derived tensor
tests; ascent follows from `HasTorAmplitudeIn.extension`, and descent follows from
`HasTorAmplitudeIn.of_faithfullyFlat`. -/

/- Proof strategy: choose an interval witnessing `hK`, preserve that interval with
`HasTorAmplitudeIn.extension`, and repackage it as finite Tor dimension. -/

/- Proof strategy: the reverse implication is scalar-extension stability.  For the forward,
identify `S` with the quotient by `RingHom.ker σ` and use the finite nilpotence filtration to
reflect vanishing of each tensor-test homology module. -/

/- Proof strategy: transport a witnessing interval in each direction using
`HasTorAmplitudeIn.extension_iff_of_surjective_of_nilpotent_ker`. -/

end CategoryTheory.DerivedCategory
