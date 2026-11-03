/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.TorAmplitude
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Derived
public import ReasLib.RingTheory.RingHom.Perfect.Basic
public import ReasLib.RingTheory.RingHom.Syntomic.LocalCompleteIntersection

/-!
# Tor amplitude of naive cotangent objects

This leaf relates the canonical map-first naive cotangent object to perfect,
local-complete-intersection, and syntomic ring homomorphisms. Tor amplitude is expressed through
the generic monoidal derived-category object property, so the statements do not install a local
derived-category instance or depend on an ambient `Algebra` instance.

Mathlib's monoidal structure on `ModuleCat.{w} R` currently requires `R : Type w`.  The canonical
self-presentation of a map `A → B` lives in module universe `max u v`, so the target ring is placed
in `Type (max u v)` below.  This is an actual upstream monoidal-universe boundary, not a local
instance that should be reconstructed in this leaf.

@stack 0FV0
@stack 0FJT
@stack 0FJV
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.DerivedCategory.DerivedTensor

universe u v

namespace RingHom.NaiveCotangent

variable {A : Type u} {B : Type (max u v)} [CommRing A] [CommRing B]

/- Proof strategy: choose local complete-intersection polynomial presentations of `f`; their
two-term conormal-to-differentials complexes have finite projective terms, hence give a perfect
model for the canonical naive cotangent object.  Descend the local models through the existing
perfect-object localization criterion. -/

/- Proof strategy: use the same local two-term finite-projective models; tensoring such a complex
has homology only in degrees `-1` and `0`, and Tor amplitude is detected after localization. -/

/- Proof strategy: pair `isPerfect_of_lci hf` with `hasTorAmplitudeIn_of_lci hf`. -/

/- Proof strategy: extract the local-complete-intersection component of `hf` and apply
`isPerfect_of_lci`. -/

/- Proof strategy: extract the local-complete-intersection component of `hf` and apply
`hasTorAmplitudeIn_of_lci`. -/

/- Proof strategy: pair `isPerfect_of_syntomic hf` with `hasTorAmplitudeIn_of_syntomic hf`. -/

end RingHom.NaiveCotangent

namespace RingHom.IsPerfectRingMap.NaiveCotangent

variable {A : Type u} {B : Type (max u v)} [CommRing A] [CommRing B]
variable [IsNoetherianRing A] [IsNoetherianRing B]

/- Proof strategy: use perfectness to obtain a pseudo-coherent finite presentation of the map.
The Tor-amplitude bound makes the conormal module projective after localization; apply the
Noetherian cotangent criterion for local complete intersections and descend from the local
presentations. -/

/- Proof strategy: obtain `f.IsLocalCompleteIntersection` from
`lci_of_hasTorAmplitudeIn hperfect hTor`, then apply `RingHom.NaiveCotangent.isPerfect_of_lci`. -/

/- Proof strategy: the reverse implication is projection to the Tor-amplitude conjunct; the
forward implication pairs `isPerfect_of_hasTorAmplitudeIn hperfect` with the original bound. -/

/- Proof strategy: use `lci_of_hasTorAmplitudeIn hperfect` in the forward direction and
`RingHom.NaiveCotangent.hasTorAmplitudeIn_of_lci` in the reverse direction. -/

/- Proof strategy: compose `hasTorAmplitudeIn_iff_isPerfect_and hperfect` symmetrically with
`hasTorAmplitudeIn_iff_lci hperfect`. -/

end RingHom.IsPerfectRingMap.NaiveCotangent

namespace RingHom.Flat.NaiveCotangent

variable {A : Type u} {B : Type (max u v)} [CommRing A] [CommRing B]

/- Proof strategy: finite presentation gives pseudo-coherence of the naive cotangent object;
combine it with the finite Tor-amplitude interval and the pseudo-coherent-plus-finite-Tor
criterion for perfect derived objects. -/

/- Proof strategy: prove the LCI condition with `lci_of_hasTorAmplitudeIn hflat hfp hTor`, then
combine it with the supplied flatness and finite-presentation hypotheses using the canonical
characterization of syntomic maps. -/

/- Proof strategy: use a finite presentation of `f`.  Flatness identifies the derived and
underived cotangent base-change models, while the Tor-amplitude bound makes the conormal module
projective; apply the presentation criterion for local complete intersections. -/

/- Proof strategy: the reverse implication is projection; the forward implication pairs
`isPerfect_of_hasTorAmplitudeIn hflat hfp` with the assumed Tor-amplitude bound. -/

/- Proof strategy: use `syntomic_of_hasTorAmplitudeIn hflat hfp` forward and
`RingHom.NaiveCotangent.hasTorAmplitudeIn_of_syntomic` backward. -/

/- Proof strategy: use `lci_of_hasTorAmplitudeIn hflat hfp` forward and
`RingHom.NaiveCotangent.hasTorAmplitudeIn_of_lci` backward. -/

/- Proof strategy: compose `hasTorAmplitudeIn_iff_isPerfect_and hflat hfp` symmetrically with
`hasTorAmplitudeIn_iff_syntomic hflat hfp`. -/

/- Proof strategy: compose `hasTorAmplitudeIn_iff_isPerfect_and hflat hfp` symmetrically with
`hasTorAmplitudeIn_iff_lci hflat hfp`. -/

end RingHom.Flat.NaiveCotangent
