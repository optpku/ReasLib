/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommAlgCat.TopologicallyFiniteType.BaseChange.Comparison
import StacksCheckRecall

/-!
# Remark 88.2.3 (Base change)

A ring map carrying a positive power of `I1` into `I2` induces base change on
adic systems. When `I2` is finitely generated, completed tensor product gives
base change on complete algebras. Both constructions commute with passage to
quotient systems; when both ideals are finitely generated, the reconstruction
equivalences identify them.
-/

@[expose] public section

open CategoryTheory

universe u

variable {A1 A2 : Type u} [CommRing A1] [CommRing A2]

variable [Algebra A1 A2]
variable (I1 : Ideal A1) (I2 : Ideal A2) {c : ℕ} (hc : 1 ≤ c)
variable (hI : I1.map (algebraMap A1 A2) ^ c ≤ I2) (hI2 : I2.FG)

/- Remark 88.2.3 (Base change)
Systems base change agrees with completed base change after passing to adic
quotient systems. With both ideals finitely generated, the reconstruction
equivalences below give the asserted agreement of the two base-change functors. -/

variable (hI1 : I1.FG)

