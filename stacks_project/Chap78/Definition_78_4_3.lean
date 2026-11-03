/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.Pullback
import StacksCheckRecall

open CategoryTheory

universe u

/- Definition 78.4.3: the restriction, or pullback, of a pre-relation on `U`
over `B` along `g : U' ⟶ U` is `PreRelation.pullback`; the source sometimes
writes `R' = R|_{U'}`. -/

/- The source of the restricted pre-relation is the slice pullback of the original
source over the canonical map `U' ⨯ U' ⟶ U ⨯ U`. -/

/- Its defining map is the second projection from that slice pullback. -/

