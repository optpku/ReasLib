/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.ClosedPointFiber.Splitting
import StacksCheckRecall

/-!
# Proposition 15.128.4 (0GVB)

The dependence locus, component-codimension predicate, and codimension-controlled extension
theorem are owned by `ReasLib.Algebra.Module.ClosedPointFiber.Splitting`.

@stack 0GVB
-/

@[expose] public section

@[stacks 0GVB "component codimension bound"]
#check @Module.ClosedFiber.irreducibleComponentsCodimAtLeast

/- Proposition 15.128.4 (a): the chosen section has the prescribed visible classes. -/

/- Proposition 15.128.4 (b): the enlarged dependence locus is supported on the original and
exceptional closed sets. -/

/- Proposition 15.128.4 (c): every exceptional irreducible component has codimension at least
`k`. -/

/- Proposition 15.128.4, clauses (a)-(c): one pair of witnesses satisfies all three clauses. -/

