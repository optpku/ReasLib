/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.Derived.MittagLeffler
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.DerivedCategory CategoryTheory.Sheaf
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.ProetaleDerived
open AlgebraicGeometry.Scheme.ProEt Opposite

noncomputable section

universe u w

-- Local declaration justification (instance diamond): use `Abelian.toPreadditive`
-- for exact derived functors and tensor, rather than the sheaf full-subcategory
-- embedding, only while elaborating these parameters and the typed check.

end
