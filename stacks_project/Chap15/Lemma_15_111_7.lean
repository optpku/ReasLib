/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Invariant.FixedPoints.TensorProduct
public import ReasLib.RingTheory.Invariant.TensorProduct.Flat
public import ReasLib.RingTheory.Invariant.TensorProduct.ShiftPower
public import ReasLib.RingTheory.RingHom.ShiftPower.Spectrum

/-!
# Lemma 15.111.7

@stack 0BRH
-/

@[expose] public section

open FixedPoints.Tensor
open scoped Algebra.TensorProduct.RightAction

universe u v w

/-
Lemma 15.111.7 (current Stacks numbering: Lemma 15.112.7, tag `0BRH`): Let `G` be a finite
group acting on a commutative ring `R`, let `A` be a commutative algebra over `R^G`, and write
`A ⊗[R^G] R` for the base change with its right-factor action.  The canonical map
`A ⟶ (A ⊗[R^G] R)^G` is an isomorphism when `R^G ⟶ A` is flat; it is integral in general; it
induces a homeomorphism on prime spectra; and it induces purely inseparable residue-field maps.

The source-facing map is `FixedPoints.Tensor.fixedPointsMap`.  The four conclusions use the
generic tensor and shift-power owners directly, so downstream files can import those owners
without depending on this chapter file.
-/

section

variable {R : Type u} {G : Type v} {A : Type w}
variable [CommRing R] [Group G] [Finite G] [MulSemiringAction G R]
variable [CommRing A] [Algebra (FixedPoints.subring R G) A]

section

variable [Module.Flat (FixedPoints.subring R G) A]

/- Lemma 15.111.7 (1): flatness identifies the canonical map with the fixed tensor equalizer. -/

end

/- Lemma 15.111.7 (2): the canonical fixed-point tensor map is integral. -/

/- Lemma 15.111.7 (3): the induced map on prime spectra is a homeomorphism. -/

/- Lemma 15.111.7 (4): residue-field maps induced by the canonical map are purely inseparable. -/

end
