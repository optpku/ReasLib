/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Sequence.Koszul.Regularity
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ideal identities from H₁-regular quotient generators

This leaf records ideal-theoretic consequences of finite `H₁`-regular families in quotient
rings.

@stack 0666
-/

@[expose] public section

noncomputable section

universe u

namespace Ideal

open RingTheory.Sequence

variable {A : Type u} [CommRing A]

end Ideal
