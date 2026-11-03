/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.ChowCohomology.FirstChern.Vanishing

open AlgebraicGeometry CategoryTheory
open scoped DirectSum

universe u

/- Lemma 42.34.6: On a finite-type scheme of dimension `d` over a universally
catenary dimensioned base, admitting an ample invertible module, the ordered product
of any `d + 1` first Chern classes vanishes in the Chow cohomology ring. -/

