/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.Map
public import ReasLib.RingTheory.Ideal.PowerTorsion

/-!
# Base change of affine blowup charts

The comparison map is constructed explicitly from the graded Rees-algebra map
and the tensor-product universal property.  Its API does not expose a chosen
witness.
-/

@[expose] public section

noncomputable section

open scoped AffineBlowupChart TensorProduct

universe u v

namespace AffineBlowupChart

variable {R : Type u} [CommRing R]

namespace tensorMap

end tensorMap

namespace tensorQuotientMap

end tensorQuotientMap

namespace BaseChange

/-- The image of a center element in its extension along an algebra map. -/
@[stacks 0BIP "affine blowup chart extended center element"]
def element {S : Type v} [CommRing S] [Algebra R S]
    (I : Ideal R) (a : I) : Ideal.map (algebraMap R S) I :=
  mapElement (algebraMap R S) I _ (hIJ := Ideal.le_comap_map) a

/-- The image of a numerator in a power of the center ideal after base change. -/
@[stacks 0BIP "affine blowup chart extended power numerator"]
def powerElement {S : Type v} [CommRing S] [Algebra R S]
    (I : Ideal R) (n : ℕ) (x : ↥(I ^ n)) :
    ↥((Ideal.map (algebraMap R S) I) ^ n) :=
  mapPowerElement (algebraMap R S) I _ (hIJ := Ideal.le_comap_map) n x

/-- The target chart after extending `I` and its distinguished element to `S`. -/
@[stacks 0BIP "affine blowup chart base-change target"]
abbrev Target
    {S : Type v} [CommRing S] [Algebra R S] (I : Ideal R) (a : I) :=
  affineBlowupChart (Ideal.map (algebraMap R S) I) (element I a)

namespace tensorMap

end tensorMap

namespace quotientMap

end quotientMap

end BaseChange

end AffineBlowupChart
