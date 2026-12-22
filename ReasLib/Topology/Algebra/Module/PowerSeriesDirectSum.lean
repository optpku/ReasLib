/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

/-!
# A weighted power-series direct-sum topology

The weighted submodules on a direct sum of power-series modules give a concrete
linearly topologized module with pointwise, but not uniform, ideal absorption.
-/

@[expose] public section

noncomputable section

open scoped Pointwise

universe u

namespace IsLinearTopology.PowerSeriesDirectSum

variable (k : Type u) [Field k]

/-- The direct sum of countably many copies of `k⟦X⟧`. -/
abbrev Module := DirectSum ℕ fun _ : ℕ ↦ PowerSeries k

/-- The weighted coordinatewise submodule with exponent `n * m` in coordinate `n`. -/
def openSubmodule (m : ℕ) : Submodule (PowerSeries k) (Module k) :=
  ⨅ n : ℕ, Submodule.comap (DirectSum.component (PowerSeries k) ℕ
    (fun _ : ℕ ↦ PowerSeries k) n) ((Ideal.span {(PowerSeries.X : PowerSeries k)}) ^ (n * m))

/-- The `X`-adic topology on `k⟦X⟧`, kept as an explicit competing topology. -/
@[implicit_reducible]
def ringTopologicalSpace : TopologicalSpace (PowerSeries k) :=
  (Ideal.span {(PowerSeries.X : PowerSeries k)}).adicTopology

end IsLinearTopology.PowerSeriesDirectSum
