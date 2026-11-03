/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle.Relative
import StacksCheckRecall

open CategoryTheory

universe u

/- Definition 42.10.2: In the setting of `Situation 42.7.1`, the degree-`k`
cycle associated to a coherent module `F` has, at each minimal point of
`moduleSupport F` of relative dimension `k`, the finite length of the stalk of
`F` as coefficient, and coefficient zero elsewhere. The source assumption
`dimδ(moduleSupport F) ≤ k` restricts this application, while the canonical
constructor is valid without that bound. -/

