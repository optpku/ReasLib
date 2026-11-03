/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.QuasiFinite.Localization
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 10.122.6

The reusable owner is `Algebra.QuasiFiniteAt.iff_awayMul_of_finiteType`.
It keeps the finite-type hypothesis and the source prime `p`, while the
stronger `Algebra.QuasiFiniteAt.iff_awayMul` uses the contracted prime and is
available to later localization arguments.

@stack 077H
-/

/- Lemma 10.122.6: Let `R → S` be a finite type ring map.  If `q ⊂ S` lies
over `p ⊂ R`, `f ∉ p`, and `g ∉ q`, then quasi-finiteness at `q` is equivalent
to quasi-finiteness after passing to
`Localization.Away f → Localization.Away ((algebraMap R S f) * g)`. -/

-- The source-facing bridge is backed by a generic statement with no finite-type assumption.

-- These lower-layer declarations are the reusable prime and scalar-action data used by the owner.
#check @Ideal.mapAwayMul

#check @Localization.Away.Relative.mapMulAlgebra

