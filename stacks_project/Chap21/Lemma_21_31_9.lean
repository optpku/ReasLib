/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Category.LCCat.SmallToSlice.Comparison
public import ReasLib.Topology.Category.LCCat.Covering
import StacksCheckRecall

@[expose] public section

/-!
Lemma 21.31.9 (0EZI) is the concrete `LC_qc`/`LC_Zar` comparison package.  The reusable
coefficient object is the essential image of the canonical abelian inverse image on the Zariski
slice; arbitrary topology or site-functor parameters would lose the source hypotheses.  The
canonical data and the closure facts are owned by `LCCat.SmallToSlice` and `LCCat`; this chapter
file is deliberately recall-only.
-/

open CategoryTheory CategoryTheory.ObjectProperty
open CategoryTheory.GrothendieckTopology
open TopologicalSpace

/- Lemma 21.31.9 (1): the proper morphism property has pullbacks. -/

/- Lemma 21.31.9 (2): proper morphisms are stable under base change. -/

/- The source coefficient family `A'_X = essImage (π_X⁻¹)` is a canonical object property. -/

/- The weak-Serre clause is stated on the canonical localized Zariski abelian category. -/

/- Lemma 21.31.9 (3): inverse image along a morphism preserves the essential image. -/

/- Lemma 21.31.9 (4): essential-image coefficients satisfy the qc sheaf condition. -/

/- The objectwise cohomology comparison used by the source-facing cohomology clause. -/

/- Lemma 21.31.9: the five source clauses are packaged by the concrete comparison situation. -/

end
