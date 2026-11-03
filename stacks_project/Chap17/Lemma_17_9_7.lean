/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteType.FilteredColimit
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

/- Lemma 17.9.7 (01BB) (1): a finite-type directed colimit on a quasi-compact ringed space is
the quotient of one stage through its canonical colimit map. -/

/- Lemma 17.9.7 (01BB) (2): if all transition maps are mono, the finite-type colimit is
canonically isomorphic to one stage. -/

