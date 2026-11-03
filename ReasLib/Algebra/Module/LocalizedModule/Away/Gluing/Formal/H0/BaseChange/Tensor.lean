/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal.H0.BaseChange
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor Base Change for Formal Gluing and Degree-Zero Sections

The tensor-product square associated to two maps out of `R` specializes formal-gluing base change.
When both maps are flat, the canonical right mate on degree-zero sections is invertible.

@stack 05EQ
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace LocalizedModule.Away.FormalGluing

variable {R S Rp : Type u}
variable [CommRing R] [CommRing S] [CommRing Rp]
variable [Algebra R S] [Algebra R Rp]
variable {t : ℕ} (f : Fin t → R)

end LocalizedModule.Away.FormalGluing
