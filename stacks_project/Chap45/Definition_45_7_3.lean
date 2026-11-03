/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.WeilCohomology.Classical
import StacksCheckRecall

open CategoryTheory

universe u v w x y z

/- Definition 45.7.3: for an algebraically closed field `k` and a characteristic-zero
field `F`, a classical Weil cohomology theory consists of data (D1), (D2), and (D3)
satisfying Poincaré duality (A), the Künneth formula (B), and compatibility with
cycle classes (C). -/

