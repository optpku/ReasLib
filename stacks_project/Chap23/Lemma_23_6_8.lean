/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.CellFamily
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u v

section Odd

variable {R : Type u} [CommRing R]
variable  (d : ℕ+)
variable (hd : Odd (d : ℕ))

/- Lemma 23.6.8 (09PM) (1): the compatible differential on an odd-variable extension is realized
by the canonical divided-power chain-DGA cell adjoining `T` with `dT = f`. -/

end Odd

section Even

variable {R : Type u} [CommRing R]
variable  (d : ℕ+)
variable (hd : Even (d : ℕ))

/- Lemma 23.6.8 (09PM) (2): the even-variable construction has the analogous divided-monomial
coefficient presentation and compatible chain differential. -/

end Even

