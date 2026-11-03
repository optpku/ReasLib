/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.BaseChange.Unit
import StacksCheckRecall

@[expose] public section

universe uR uR' uA

section

variable {R : Type uR} {R' : Type uR'}
variable [CommRing R] [CommRing R'] [Algebra R R']

/- Lemma 23.6.7 (09PL): a compatible divided-power chain DGA admits scalar extension, with
degreewise tensor-product identifications and the expected differential and divided-power formulas.
Every supplied model also carries the explicit semilinear unit `x ↦ 1 ⊗ₜ x`; this construction
does not select a model from the existence statement.
-/

end

