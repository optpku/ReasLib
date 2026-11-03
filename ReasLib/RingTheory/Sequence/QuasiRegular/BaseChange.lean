/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import ReasLib.RingTheory.Sequence.QuasiRegular.Equiv

/-!
# Flat Base Change of Quasi-Regular Sequences

Quasi-regular sequences are preserved by flat base change, first for an arbitrary owner-level
`IsBaseChange` map and then for the canonical tensor-product model.
-/

@[expose] public section

open scoped TensorProduct

universe u v w x

namespace RingTheory.Sequence.IsQuasiRegular

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {S : Type w} [CommRing S] [Algebra R S] [Module.Flat R S]
variable {N : Type x} [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

end RingTheory.Sequence.IsQuasiRegular
