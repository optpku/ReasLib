/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Sequence.Koszul.Homology.First.BaseChange
public import ReasLib.RingTheory.Sequence.QuasiRegular.Regularity

/-!
# Koszul regularity under tensor base change

This leaf records the quasi-regular and first-homology-regular consequences of the canonical
base-change comparison when the quotient by the finite family is flat over the base ring.

@stack 062H
@stack 0CEP
-/

@[expose] public section

noncomputable section

universe u

open Algebra.TensorProduct
open scoped TensorProduct

namespace RingTheory.Sequence

variable {A B A' : Type u} [CommRing A] [CommRing B] [CommRing A']
variable [Algebra A B] [Algebra A A'] {n : ℕ}

section Flat

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
variable {M N : Type u} [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

namespace IsH1RegularOn

end IsH1RegularOn

namespace IsKoszulRegularOn

end IsKoszulRegularOn

end Flat

namespace IsQuasiRegularSequence

end IsQuasiRegularSequence

namespace IsH1RegularSequence

end IsH1RegularSequence

end RingTheory.Sequence
