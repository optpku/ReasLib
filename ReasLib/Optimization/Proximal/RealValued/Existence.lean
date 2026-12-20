/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.Optimization.Proximal.RealValued.Basic
public import ReasLib.Topology.Semicontinuity.CompactMinimizers
import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Compact proximal sets for real-valued functions

A lower semicontinuous, bounded-below real-valued function on a proper normed
additive group has a nonempty compact proximal set at every base point.
Adding the quadratic penalty bounds the sublevel set through the base point.
This sublevel set is closed and compact, and minimizing there gives all
global minimizers of the proximal objective.
-/

public section
open Set

/-- A lower semicontinuous real objective bounded below has a compact nonempty proximal set. -/
theorem prox_toEReal_nonempty_isCompact_of_lowerSemicontinuous_bddBelow
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} (hf : LowerSemicontinuous f) (hb : BddBelow (Set.range f)) (x : E) :
    (prox[f.toEReal] x).Nonempty ∧ IsCompact (prox[f.toEReal] x) := by
  obtain ⟨L,hL⟩ := hb
  let g : E→ℝ := fun u=>f u+‖u-x‖^2/2
  have hg : LowerSemicontinuous g := hf.add
    (((continuous_id.sub continuous_const).norm.pow 2).div_const 2).lowerSemicontinuous
  have hne : (g ⁻¹' Iic (g x)).Nonempty := ⟨x,by change g x≤g x; exact le_rfl⟩
  have hsubset : g ⁻¹' Iic (g x) ⊆ Metric.closedBall x (f x-L+1) := by
    intro u hu
    have hlow := hL (Set.mem_range_self u)
    have hbnd : L+‖u-x‖^2/2≤f x := by
      have h : f u+‖u-x‖^2/2≤f x := by simpa [g] using hu
      linarith
    rw [Metric.mem_closedBall,dist_eq_norm]
    nlinarith [sq_nonneg (‖u-x‖-1)]
  have hcompact : IsCompact (g ⁻¹' Iic (g x)) :=
    (isCompact_closedBall x (f x-L+1)).of_isClosed_subset
      (hg.isClosed_preimage (g x)) hsubset
  have heq : prox[f.toEReal] x={u|IsMinOn g univ u} :=
    Set.ext fun u => mem_prox_toEReal_iff f x u
  rw [heq]
  exact hg.nonempty_isCompact_isMinOn_of_isCompact_sublevel hne hcompact
