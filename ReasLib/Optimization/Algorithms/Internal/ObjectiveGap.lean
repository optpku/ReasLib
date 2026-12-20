/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.Basic

/-!
# Objective convergence from a gap bound

If the objective gap above a global minimizer is bounded along the tail of a
sequence by a real sequence tending to zero, the objective values converge to
the minimum. The proof squeezes the nonnegative gaps and discards the first index.
-/

open Set Filter Topology

private lemma objective_tendsto_of_gap_bound {X : Type*} {F : X → ℝ}
    {x : ℕ → X} {z : X} {b : ℕ → ℝ} (hz : IsMinOn F univ z)
    (hbound : ∀ n, F (x (n+1))-F z ≤ b n) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => F (x n)) atTop (𝓝 (F z)) := by
  have hg : Tendsto (fun n => F (x (n+1))-F z) atTop (𝓝 0) :=
    squeeze_zero (fun n => sub_nonneg.mpr (hz (mem_univ _))) hbound hb
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [sub_add_cancel, zero_add] using hg.add_const (F z)
