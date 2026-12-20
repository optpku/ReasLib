/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.ReesAlgebra.BlowupChart

/-!
# Functorial maps of affine blowup charts

A ring map carrying one ideal into another induces a map of affine blowup charts
once the distinguished center elements are compatible.  This file contains only
that functorial interface; tensor-product base change lives in `BaseChange`.
-/

@[expose] public section

noncomputable section

open HomogeneousLocalization
open scoped AffineBlowupChart

universe u v w

namespace AffineBlowupChart

variable {R : Type u} [CommRing R]

/-- The image of an element of a source center in a compatible target center. -/
@[stacks 0BIP "functorial center element"]
def mapElement {S : Type v} [CommRing S] (f : R →+* S)
    (I : Ideal R) (J : Ideal S) {hIJ : I ≤ Ideal.comap f J} (a : I) : J :=
  ⟨f a, hIJ a.property⟩

namespace map

end map

/-- The image of a numerator in `I ^ n` under a compatible ring map. -/
@[stacks 0BIP "functorial power numerator"]
def mapPowerElement
    {S : Type v} [CommRing S] (f : R →+* S)
    (I : Ideal R) (J : Ideal S) {hIJ : I ≤ Ideal.comap f J}
    (n : ℕ) (x : ↥(I ^ n)) : ↥(J ^ n) :=
  ⟨f x.1, (Ideal.pow_right_mono hIJ n).trans (J.le_comap_pow f n) x.2⟩

end AffineBlowupChart
