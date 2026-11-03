/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.FiniteType
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.IsLocallyCountablyIndexed

universe u v

/- Lemma 87.29.9: Local finite type of a morphism of locally countably indexed
formal algebraic spaces is equivalent to taut topological finite type on all
étale affine-chart squares, on a target cover and covers of its pullbacks,
and on a source cover factoring through affine étale target charts. -/

