/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Counterexamples.TwoClosedPoints
import StacksCheckRecall

/-!
# Remark 17.22.9

The reusable counterexample is owned by `TopCat.Counterexample.TwoClosedPoints`. Its `Tail`
namespace supplies a filtered system of tail sheaves on a compact space for which global sections
do not preserve the colimit. This file records the integer-valued specialization referenced by the
Stacks Project.
-/

@[expose] public section

open CategoryTheory

/- The underlying two-closed-points space is compact. -/
#check TopCat.Counterexample.TwoClosedPoints.compactSpace

/- The counterexample uses the canonical filtered diagram of integer-valued tail sheaves. -/

/- Its canonical comparison is the map from the colimit of global sections to the global sections
of the colimit sheaf. -/

/- Remark 17.22.9 (01BT): compactness alone does not make the global-sections comparison for a
filtered colimit an isomorphism. -/

