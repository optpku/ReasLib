/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action.QuotientSheaf
import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.QuotientSheaf
import StacksCheckRecall

universe u

open AlgebraicGeometry CategoryTheory AlgebraicSpace

/- Definition 78.19.1: for a pre-relation `j : R ⟶ U ×_B U` over `B / S`, the
quotient sheaf `U/R` is the fppf sheafification of the objectwise quotient
presheaf on `(Sch / S)_fppf`. -/

/- The underlying presheaf of `U/R` is the sheafification of the universe-raised
quotient presheaf. -/

/- If `j` comes from a `G`-action on `U` as in Lemma 78.15.1, the quotient sheaf is
denoted `U/G`. -/

