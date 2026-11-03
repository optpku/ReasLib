/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.FrobeniusGeneration
import StacksCheckRecall

open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
open CategoryTheory TopologicalSpace

universe u

/- Proposition 64.34.1. For a smooth geometrically irreducible projective curve
 over a finite field, all Frobenius elements at finitely many closed points
 topologically generate the étale fundamental group. -/

