/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex.Transitivity
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open SheafOfModules.RingedSite

universe u

/- Lemma 92.18.8. Composable homomorphisms of sheaves of rings have the canonical
cotangent transitivity distinguished triangle, without injectivity or flatness assumptions. -/

