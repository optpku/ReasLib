/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Category.LCCat.SmallToSlice.Cohomology
import StacksCheckRecall

@[expose] public section

/- Lemma 21.31.12 (09X4): concrete small/qc cohomology owners live in
`LCCat.SmallToSlice.Cohomology`; this chapter file is a source-label recall facade. -/

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology
open TopologicalSpace
open scoped CategoryTheory CategoryTheory.GrothendieckTopology

noncomputable section

namespace LCCat.SmallToSlice

/- Lemma 21.31.12 (1), source tag `09X4`. -/

/- Lemma 21.31.12 (2), source tag `09X4`. -/
@[stacks 09X4 "(2), small/qc hypercohomology views"]
#check @LCCat.SmallToSlice.smallHypercohomology

/- Lemma 21.31.12, constant-sheaf example, source tag `09X4`. -/

end LCCat.SmallToSlice

end
