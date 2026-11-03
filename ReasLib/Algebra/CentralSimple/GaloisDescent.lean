/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.CentralSimple.Splitting.TFAE
public import ReasLib.Algebra.CentralSimple.SkolemNoether
public import ReasLib.Algebra.CentralSimple.BrauerGroup.Degree
public import ReasLib.Algebra.GroupCohomology.ProjectiveLinearBoundary
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

universe u v w

open scoped TensorProduct MatrixGroups

namespace CSA

variable {K : Type u} [Field K]

variable (Ksep : Type v) [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
variable (A : CSA.{u, w} K) (n : ℕ+)
variable (e : A.baseChange Ksep ≃ₐ[Ksep] Matrix (Fin n) (Fin n) Ksep)

end CSA

end
