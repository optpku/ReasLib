/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroCycle.Components

open CategoryTheory TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

/- Lemma 42.25.3: Under the relative dimension bounds and stalkwise regularity hypothesis,
the relative zero cycle of a section of an invertible module equals the
generic-multiplicity-weighted sum of the relative zero cycles on the components. -/

