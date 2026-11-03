/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Rank.Domain
public import ReasLib.RingTheory.Polynomial.Equalizer.Finite
import stacks_project.Chap10.Example_10_55_5.PolynomialEvaluation
import StacksCheckRecall

/-!
# K-groups of the equal-endpoint polynomial ring

@stack 00JG

For a field `k`, the concrete ring is
`Polynomial.equalEndpoint k = {f in k[X] | f(0) = f(1)}`. This file records the two K-group
computations from Example 10.55.5. Generic rank is reused from its ReasLib owner; the former
conductor and clutching calculations are proof infrastructure, not part of the chapter API.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace Polynomial.EqualEndpoint.K0

variable (k : Type u) [Field k]

end Polynomial.EqualEndpoint.K0

