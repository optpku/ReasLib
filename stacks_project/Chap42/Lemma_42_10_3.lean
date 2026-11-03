/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.StructureSheafCycle
import StacksCheckRecall

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

/- Lemma 42.10.3: if a closed subscheme `Z` has `δ`-dimension at most `k`, then its
degree-`k` cycle equals the degree-`k` cycle associated to its pushed-forward structure sheaf. -/

