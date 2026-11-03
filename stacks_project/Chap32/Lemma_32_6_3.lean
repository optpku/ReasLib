/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Limit.Preservation.Yoneda
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits Opposite

universe u

/- Lemma 32.6.3: for a morphism `f : X ⟶ S`, surjectivity of the functor-of-points
comparison for every directed inverse limit with affine stages implies that `f` is
locally of finite presentation. -/

