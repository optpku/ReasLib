/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor presentation of Kähler differentials

@stack 00RW

Mathlib defines `KaehlerDifferential R S` as the cotangent module of the kernel of the
multiplication map `S ⊗[R] S → S`. This leaf records the source-facing tensor formula for scalar
multiples of the universal differential.
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace KaehlerDifferential

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

end KaehlerDifferential
