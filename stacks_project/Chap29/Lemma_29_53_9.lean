/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Normalization
import StacksCheckRecall

open AlgebraicGeometry

universe u

/- Lemma 29.53.9: for a quasi-compact and quasi-separated morphism `f : Y ⟶ X`,
every generic point of `f.normalization` is the image under `f.toNormalization` of a
generic point of `Y`. -/

