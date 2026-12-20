/-
Copyright (c) 2025 Yifan Bai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, fixed-point-iterations-in-lean, Yifan Bai
Source: https://github.com/TTony2019/fixed-point-iterations-in-lean
-/
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Group.Constructions
import ReasLib.Analysis.Normed.Nonexpansive

/-!
# Nonexpansive maps and fixed points

Nonexpansive maps and fixed-point sets with their metric and norm inequalities.
-/

universe u v
variable {α : Type u} {β : Type v}

namespace Nonexpansive_operator

section defn_nonexpansive

variable [PseudoEMetricSpace α] [PseudoEMetricSpace β]

/-- A map is nonexpansive on `s` when it has Lipschitz constant one there. -/
abbrev NonexpansiveOn (T : α → β) (s : Set α) : Prop := LipschitzOnWith 1 T s

end defn_nonexpansive

section defn_firmly_nonexpansive
/-- The set of points fixed by the self-map `T`. -/
abbrev Fix (T : α → α) : Set α := Function.fixedPoints T

variable [NormedAddCommGroup α]

/-- For every pair of inputs, including equal inputs, the sum of the squared output
distance and squared residual distance is strictly less than the squared input distance. -/
def Firmly_Nonexpansive (T : α → α) :=
  ∀ x y, ‖T x - T y‖^2 + ‖(x - T x) - (y - T y)‖^2 < ‖x - y‖^2

/-- For every pair of inputs in `s`, including equal inputs, the sum of the squared
output and residual distances is strictly less than the squared input distance. -/
def Firmly_NonexpansiveOn (T : α → α) (s : Set α) :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ‖T x - T y‖^2 + ‖(x - T x) - (y - T y)‖^2 < ‖x - y‖^2

/-- A self-map is quasinonexpansive on `s` if applying it to a point of `s` does not
increase the distance to any fixed point in `s`. -/
def QuasiNonexpansiveOn (T : α → α) (s : Set α) :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ Fix T ∩ s → ‖T x - y‖ ≤ ‖x - y‖

end defn_firmly_nonexpansive

section properties_Normed
variable [NormedAddCommGroup α] [NormedAddCommGroup β]

/-- A nonexpansive map on `D` does not increase the norm of
differences between points of `D`. -/
theorem norm_le_mul_On {T : α → β} {D : Set α} (h : NonexpansiveOn T D) (x y : α)
  (hx : x ∈ D) (hy : y ∈ D) : ‖T x - T y‖ ≤ ‖x - y‖ := by
  exact LipschitzOnWith.norm_sub_le_of_one h x y hx hy

/-- The strict residual bound gives a strict upper bound on the sum of the squared
output and residual distances for any pair of inputs. -/
theorem firmly_norm_le (T : α → α) (h : Firmly_Nonexpansive T) (x y : α) :
  ‖T x - T y‖^2 + ‖(x - T x) - (y - T y)‖^2 < ‖x - y‖^2 := h x y

end properties_Normed

end Nonexpansive_operator
