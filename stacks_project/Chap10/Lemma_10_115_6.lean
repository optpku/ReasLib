/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.NoetherNormalization.Prime
import StacksCheckRecall

@[expose] public section

/-!
# Prime-Ideal Noether Normalization

@stack 051P
-/

noncomputable section

open MvPolynomial
open MvPolynomial.NoetherNormalization

universe u

section

variable {k : Type u} [Field k]
variable {n : ℕ}
variable (q : Ideal (MvPolynomial (Fin n) k)) [q.IsPrime]

/- Lemma 10.115.6: if `q` is a prime ideal of `k[x_1, ..., x_n]` and
`r = Cardinal.toNat (Algebra.trdeg k q.ResidueField)`, a finite polynomial self-map
contracts `q` to the tail coordinate ideal `(y_{r + 1}, ..., y_n)`. -/

/- The reusable owner exposes the coordinate ideal and its elementary API. -/
#check @MvPolynomial.NoetherNormalization.tailIdeal

end
