/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowMotive.Factorization

@[expose] public section

open CategoryTheory CategoryTheory.Idempotents
open AlgebraicGeometry AlgebraicGeometry.Correspondence
open scoped CategoryTheory.MonoidalCategory

universe w v u

/- Lemma 45.4.8: a `ℚ`-linear strong symmetric monoidal functor on degree-zero
Chow correspondences whose `c₂`-image splits as a tensor-invertible object extends to
Chow motives, uniquely up to a unique compatible monoidal natural isomorphism. -/

