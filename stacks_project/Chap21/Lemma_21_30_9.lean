/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.TopologyComparison.Restriction
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 21.30.9 (0EZG)

Recall facade for the topology-comparison bounded-derived restriction API.  The reusable owners are
in `TopologyComparison.Restriction`; this chapter file intentionally contains no second copy of the
derived functors or coefficient predicates.
-/

open CategoryTheory
open CategoryTheory.GrothendieckTopology
open CategoryTheory.GrothendieckTopology.TopologyComparison
open CategoryTheory.GrothendieckTopology.TopologyComparison.Restriction
open CategoryTheory.ObjectProperty
open DerivedCategory
open scoped CategoryTheory.GrothendieckTopology DerivedCategory.CohomologyIn

end
