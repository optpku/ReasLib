/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Dedekind.ExteriorProduct.Cap
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Set

noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.ChowGroup.Dedekind

/- Remark 42.63.4: over a locally Dedekind base, exterior product by any total Chow
class commutes with the cap action of a bivariant class. -/

