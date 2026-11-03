/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.PerfectClosure
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped PerfectClosure

universe u

/- Lemma 58.14.2 (1): the base change of a connected scheme to the perfect closure of its
base field is connected. -/

/- Lemma 58.14.2 (2): the canonical perfect-closure projection induces an isomorphism of
étale fundamental groups at every geometric point of the base change. -/

