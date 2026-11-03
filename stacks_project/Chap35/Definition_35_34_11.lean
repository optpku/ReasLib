/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.DescentData.Effectivity

open CategoryTheory

universe u v

/- Definition 35.34.11: Pulling back a scheme `U` over `S` along a family
`f i : X i ⟶ S` gives canonical descent data. A descent datum is effective
when it is isomorphic to such a canonical datum.
-/

