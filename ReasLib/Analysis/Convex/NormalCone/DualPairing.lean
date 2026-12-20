/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.Analysis.SetValuedOperator
public import ReasLib.FunctionalAnalysis.DualPairing.Monotone
public import ReasLib.Set.Graph
import Mathlib.Tactic.Linarith

/-!
# Normal cones for continuous dual pairings

This module defines normal-cone operators and proves their domain, interior,
and monotonicity properties.
-/

public section

open scoped Pointwise

universe u v

namespace DualPairing

variable {X : Type u} {Xstar : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Xstar] [NormedSpace ℝ Xstar]

/-- The normal-cone set-valued operator determined by a dual pairing and a set. -/
@[expose]
def normalCone (P : DualPairing X Xstar) (C : Set X) : _root_.SetValuedOperator X Xstar :=
  fun x ↦ {xstar | x ∈ C ∧ ∀ y ∈ C, P.toLinearPairing (y - x) xstar ≤ 0}

/-- Membership in a normal-cone value is the defining variational inequality. -/
@[simp]
lemma mem_normalCone (P : DualPairing X Xstar) (C : Set X) (x : X) (xstar : Xstar) :
    xstar ∈ P.normalCone C x ↔
      x ∈ C ∧ ∀ y ∈ C, P.toLinearPairing (y - x) xstar ≤ 0 := by
  -- Unfolding the value exposes exactly the defining variational inequality.
  rfl

/-- The graph of a normal-cone set-valued operator. -/
@[expose]
def normalConeGraph (P : DualPairing X Xstar) (C : Set X) : SetRel X Xstar :=
  (P.normalCone C).graph

/-- Membership in the graph of a normal cone is the defining variational inequality. -/
@[simp]
lemma mem_graph_normalCone (P : DualPairing X Xstar) (C : Set X) (x : X)
    (xstar : Xstar) :
    (x, xstar) ∈ P.normalConeGraph C ↔
      x ∈ C ∧ ∀ y ∈ C, P.toLinearPairing (y - x) xstar ≤ 0 := by
  -- Graph membership reduces to membership in the corresponding operator value.
  simp [normalConeGraph, _root_.SetValuedOperator.mem_graph, mem_normalCone]

/-- The domain of a normal-cone set-valued operator. -/
@[expose]
def normalConeDom (P : DualPairing X Xstar) (C : Set X) : Set X :=
  (P.normalCone C).dom

/-- The domain of the normal-cone operator of a set is exactly that set. -/
@[simp]
theorem dom_normalCone (P : DualPairing X Xstar) (C : Set X) :
    P.normalConeDom C = C := by
  -- Compare the domain and the defining set pointwise.
  ext x
  constructor
  · intro hx
    -- Any value in the normal cone carries the base-point membership in `C`.
    obtain ⟨xstar, hxstar⟩ := (_root_.SetValuedOperator.mem_dom (P.normalCone C) x).1 hx
    exact (P.mem_normalCone C x xstar).1 hxstar |>.1
  · intro hx
    -- At a point of `C`, the zero dual vector satisfies every defining inequality.
    change x ∈ (P.normalCone C).dom
    rw [_root_.SetValuedOperator.mem_dom]
    refine ⟨0, hx, ?_⟩
    intro y hy
    simp

/-- Domain membership for a normal-cone operator reduces to membership in its set. -/
@[simp]
lemma mem_dom_normalCone (P : DualPairing X Xstar) (C : Set X) (x : X) :
    x ∈ P.normalConeDom C ↔ x ∈ C := by
  -- The set equality immediately gives its pointwise membership form.
  rw [dom_normalCone]

/-- A normal vector at an interior point induces the zero continuous functional. -/
private lemma toDual_eq_zero_of_mem_normalCone_of_mem_interior
    (P : DualPairing X Xstar) {C : Set X} {x : X} {xstar : Xstar}
    (hx : x ∈ interior C) (hxstar : xstar ∈ P.normalCone C x) : P.toDual xstar = 0 := by
  -- Fix a symmetric ball about the interior point that remains inside the set.
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  apply ContinuousLinearMap.ext
  intro y
  by_cases hy : y = 0
  · simp [hy]
  · -- Scale a nonzero direction so that both signed perturbations lie in the ball.
    let t : ℝ := ε / (2 * ‖y‖)
    have hynorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have ht : 0 < t := div_pos hε (mul_pos (by norm_num) hynorm)
    have hty : ‖t • y‖ < ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      calc
        t * ‖y‖ = ε / 2 := by
          dsimp only [t]
          rw [← div_div, div_mul_cancel₀ _ hynorm.ne']
        _ < ε := half_lt_self hε
    have hplus_sub : (x + t • y) - x = t • y := add_sub_cancel_left _ _
    have hminus_sub : (x - t • y) - x = -(t • y) := by
      rw [sub_eq_add_neg x (t • y), add_sub_cancel_left]
    have hplus : x + t • y ∈ C := by
      apply hball
      simpa only [Metric.mem_ball, dist_eq_norm, hplus_sub] using hty
    have hminus : x - t • y ∈ C := by
      apply hball
      simpa only [Metric.mem_ball, dist_eq_norm, hminus_sub, norm_neg] using hty
    -- Test the normal inequality at both perturbations to bound the pairing both ways.
    have hnormal := (P.mem_normalCone C x xstar).1 hxstar
    have hplus_eval : t * P.toDual xstar y ≤ 0 := by
      have h := hnormal.2 (x + t • y) hplus
      rw [hplus_sub, P.toLinearPairing_apply] at h
      simpa only [map_smul, smul_eq_mul] using h
    have hminus_eval : -(t * P.toDual xstar y) ≤ 0 := by
      have h := hnormal.2 (x - t • y) hminus
      rw [hminus_sub, P.toLinearPairing_apply] at h
      simpa only [map_neg, map_smul, smul_eq_mul] using h
    have hposval : 0 ≤ P.toDual xstar y :=
      nonneg_of_mul_nonneg_right (neg_nonpos.mp hminus_eval) ht
    have hnegval : P.toDual xstar y ≤ 0 := nonpos_of_mul_nonpos_right hplus_eval ht
    simpa only [zero_apply] using le_antisymm hnegval hposval

/-- The normal cone of a set at an interior point is the singleton containing zero. -/
theorem normalCone_eq_zero_of_mem_interior (P : DualPairing X Xstar) {C : Set X} {x : X}
    (hx : x ∈ interior C) : P.normalCone C x = {0} := by
  -- Compare membership pointwise, using nondegeneracy for the nontrivial inclusion.
  ext xstar
  constructor
  · intro h
    have hzero := toDual_eq_zero_of_mem_normalCone_of_mem_interior P hx h
    apply Set.mem_singleton_iff.mpr
    apply P.injective_toDual
    simpa using hzero
  · intro h
    -- Zero satisfies every normal inequality once the base point is known to lie in `C`.
    have hxstar : xstar = 0 := by simpa using h
    subst hxstar
    apply (P.mem_normalCone C x 0).2
    constructor
    · exact interior_subset hx
    · intro y hy
      simp

/-- The graph of the normal-cone operator of any set is monotone. -/
theorem isMonotone_normalConeGraph (P : DualPairing X Xstar) (C : Set X) :
    P.IsMonotone (P.normalConeGraph C) := by
  -- Use the polar characterization and fix two arbitrary points of the graph.
  apply (DualPairing.isMonotone_iff_subset_polar P (P.normalConeGraph C)).2
  intro z hz
  rw [DualPairing.mem_monotonePolar]
  intro w hw
  rcases z with ⟨x, xstar⟩
  rcases w with ⟨y, ystar⟩
  have hz' := (P.mem_graph_normalCone C x xstar).1 hz
  have hw' := (P.mem_graph_normalCone C y ystar).1 hw
  -- Normalize the product difference before expanding the quadratic pairing.
  have hsub : (x, xstar) - (y, ystar) = (x - y, xstar - ystar) := by
    rfl
  rw [hsub, P.quadratic_apply]
  -- Cross-test each defining inequality at the other graph point, then add them.
  have hxy := hz'.2 y hw'.1
  have hyx := hw'.2 x hz'.1
  rw [P.toLinearPairing_apply] at hxy hyx
  simp only [map_sub] at hxy hyx
  simp only [map_sub, sub_apply]
  linarith

/-- A normal-cone value has nonnegative quadratic pairing with its base point
when the constraint set contains zero. -/
theorem quadratic_nonneg_of_mem_normalCone
    (P : DualPairing X Xstar) (C : Set X) (h_zero : 0 ∈ C)
    (x : X) (nstar : Xstar) (h_normal : nstar ∈ P.normalCone C x) :
    0 ≤ P.quadratic (x, nstar) := by
  have hx := (P.mem_normalCone C x nstar).1 h_normal
  have hineq := hx.2 0 h_zero
  rw [P.quadratic_apply]
  rw [zero_sub, P.toLinearPairing_apply, map_neg] at hineq
  exact neg_nonpos.mp hineq

/-- A local nonnegativity law for a set-valued operator extends to its pointwise sum with the
normal cone of a constraint set contained in the local region and containing zero. -/
theorem quadratic_nonneg_of_mem_graph_add_normalCone
    (P : DualPairing X Xstar) (M : SetValuedOperator X Xstar) (C U : Set X)
    (h_zero : 0 ∈ C) (h_subset : C ⊆ U)
    (h_localNonneg : ∀ x xstar,
      (x, xstar) ∈ M.graph → x ∈ U → 0 ≤ P.quadratic (x, xstar))
    (x : X) (ystar : Xstar)
    (h_graph : (x, ystar) ∈ (M + P.normalCone C).graph) :
    0 ≤ P.quadratic (x, ystar) := by
  obtain ⟨m, hm, n, hn, hsum⟩ := (_root_.SetValuedOperator.mem_graph_add _ _ _ _).1 h_graph
  have hxC : x ∈ C := (P.mem_normalCone C x n).1 hn |>.1
  have hmgraph : (x, m) ∈ M.graph := (_root_.SetValuedOperator.mem_graph M x m).2 hm
  have hlocal := h_localNonneg x m hmgraph (h_subset hxC)
  have hnormal := quadratic_nonneg_of_mem_normalCone P C h_zero x n hn
  rw [P.quadratic_apply] at hlocal hnormal ⊢
  rw [← hsum, map_add, add_apply]
  exact add_nonneg hlocal hnormal

end DualPairing
