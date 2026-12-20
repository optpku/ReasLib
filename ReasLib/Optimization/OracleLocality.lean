/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

/-!
# Locality of optimization oracles

`OptimizationOracle.IsLocal` requires identical answers at a query
whenever the data of two problem instances agree near that query.
The relation supplied to the predicate specifies what counts as local
agreement for the problem and query types.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*
  (2018), Chapter 1.
-/

universe u v w

variable {Problem : Type u} {Query : Type v} {Answer : Type w}

namespace OptimizationOracle

/-- A local optimization oracle has the same answer at `x` for any two problem instances whose
data agree near `x`; the relation `sameDataNear` abstracts the condition that their difference is
supported sufficiently far from the query point. -/
@[expose] public def IsLocal
    (oracle : Problem → Query → Answer)
    (sameDataNear : Problem → Problem → Query → Prop) : Prop :=
  ∀ ⦃problem₁ problem₂ x⦄,
    sameDataNear problem₁ problem₂ x → oracle problem₁ x = oracle problem₂ x

end OptimizationOracle
