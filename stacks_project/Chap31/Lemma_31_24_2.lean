/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.MeromorphicFunction.Noetherian
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry nonZeroDivisors

universe u

/- Lemma 31.24.2 (1), denominator clause: at every point of a locally Noetherian scheme, the
local meromorphic denominators are exactly the non-zero-divisors of the local ring. -/

/- Lemma 31.24.2 (1), stalk clause: at every point of a locally Noetherian scheme, the
meromorphic-function stalk is the total quotient ring of the local ring. -/

/- Lemma 31.24.2 (2): on every affine open of a locally Noetherian scheme, meromorphic
sections form the total quotient ring of regular sections. -/

