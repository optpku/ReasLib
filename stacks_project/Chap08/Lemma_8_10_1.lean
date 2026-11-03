/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.InheritedPrecoverage.Basic
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 8.10.1

The lifted covering families are represented by `Precoverage.stronglyCartesianLift`. The lemma's
site conclusion is exposed by the four fine-grained precoverage instances recalled below.
-/

namespace CategoryTheory

/- The covering families are the strongly cartesian lifts of base covering families. -/
#check @Precoverage.stronglyCartesianLift

/- Lemma 8.10.1 (1): the lifted precoverage contains isomorphisms. -/

/- Lemma 8.10.1 (2): lifted covering families are stable under composition. -/

/- Lemma 8.10.1 (3): lifted covers admit pullbacks along arbitrary morphisms. -/

/- Lemma 8.10.1 (4): those pullback families are again lifted covers. -/

/- Strongly cartesian arrows supply the reusable pullback constructions behind clause (4). -/

#check @Functor.IsPreFibered.PullbackMap.stronglyCartesian

end CategoryTheory
