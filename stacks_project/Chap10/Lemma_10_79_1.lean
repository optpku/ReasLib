/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Module.Support.LinearMap
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 10.79.1

@stack 05GE

The reusable owner is `LinearMap.surjectiveLocus`; the three source clauses
are recalled through its finite-target and forward-direction companions.
-/

/- Lemma 10.79.1 (1): for a map with finite target, the localized and
residue-field fiber surjectivity loci agree. -/

/- Lemma 10.79.1 (2): the localized surjectivity locus is open. -/

/- Lemma 10.79.1 (3): a basic-open inclusion in the surjectivity locus
implies surjectivity of the corresponding away-localized map. -/

/- Canonical support descriptions and the bidirectional local-to-away criterion. -/
#check @LinearMap.baseChange_surjective_iff_rTensor_surjective

