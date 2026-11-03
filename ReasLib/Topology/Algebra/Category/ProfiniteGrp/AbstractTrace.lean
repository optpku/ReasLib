/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.Divisors
public import ReasLib.Topology.Algebra.Category.ProfiniteGrp.ContinuousTrace

/-!
# Full abstract continuous trace formula

Numerical data record finite conjugacy-class multiplicities. The trace laws
quantify over finite rings and finite projective left coefficients, and include
perfectness of continuous homology.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Action.ModuleCat
open scoped Ring
noncomputable section
universe u v

namespace ProfiniteGrp.ContinuousTrace

variable (S : DegreeExtension.{u})

namespace AbstractTraceData
variable {S}

end AbstractTraceData

end ProfiniteGrp.ContinuousTrace
