/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Flat.Criteria
import StacksCheckRecall

/-!
# Lemma 18.28.14

Flat module sheaves are characterized by local factorization of rank-one relations, equivalently
of arbitrary finite matrices.  The reusable leaf exposes the underlying local factorization
predicate and direct `_iff_` lemmas, so downstream users need not unpack `List.TFAE`.
-/

@[expose] public section

open SheafOfModules.RingedSite.FlatCriterion

/- Lemma 18.28.14 (08FC): the three flatness criteria are equivalent. -/

/- Fine-grained criteria and their direct bridges. -/
#check @FactorsLocally
#check @SingleRelation
#check @Matrix

