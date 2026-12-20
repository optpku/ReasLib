/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.WithTop

/-!
# Exact proximal alternating-minimization steps

A proximal sweep minimizes two quadratically penalized slices in order.
Each quadratic is centered at the old value of its block, and the
second slice uses the updated first block. The objective decreases by
at least the sum of the two quadratic movement penalties. The mixed
and final iterates have finite objective value when the initial value
is finite.
-/

public section

universe u v

namespace AlternatingMinimization

variable {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- The successors of `s` after one exact proximal alternating minimization sweep for `ψ`,
with positive coefficients `c` and `d` and the first block updated before the second. -/
@[expose] def prox_step (ψ : X × Y → WithTop ℝ) (c d : ℝ) (s : X × Y) : Set (X × Y) :=
  {t | (0 < c ∧ t.1 ∈ Moreau.prox (fun x ↦ ψ (x, s.2)) c s.1) ∧
    (0 < d ∧ t.2 ∈ Moreau.prox (fun y ↦ ψ (t.1, y)) d s.2)}

/-- A successor is legal exactly when both ordered proximal updates hold with positive
coefficients. -/
theorem mem_prox_step_iff (ψ : X × Y → WithTop ℝ) (c d : ℝ) (s t : X × Y) :
    t ∈ prox_step ψ c d s ↔
      (0 < c ∧ t.1 ∈ Moreau.prox (fun x ↦ ψ (x, s.2)) c s.1) ∧
        (0 < d ∧ t.2 ∈ Moreau.prox (fun y ↦ ψ (t.1, y)) d s.2) := by
  -- Membership in the successor set is exactly the two ordered update conditions.
  rfl

/-- With positive coefficients, a successor minimizes the two quadratically penalized
slices in order. Both penalties are centered at the corresponding coordinates of the old
state `s`, and the second slice uses the new first coordinate `t.1`. -/
theorem mem_prox_step_iff_of_pos (ψ : X × Y → WithTop ℝ)
    {c d : ℝ} (s t : X × Y) (hc : 0 < c) (hd : 0 < d) :
    t ∈ prox_step ψ c d s ↔
      IsMinOn (fun x ↦ ψ (x, s.2) + WithTop.some ((c / 2) * ‖x - s.1‖ ^ 2)) Set.univ t.1 ∧
        IsMinOn (fun y ↦ ψ (t.1, y) + WithTop.some ((d / 2) * ‖y - s.2‖ ^ 2)) Set.univ t.2 := by
  -- Use the sweep membership law to expose the positivity and proximal membership tests.
  rw [mem_prox_step_iff]
  -- Positivity leaves the two global minimizer tests; identify their objective functions pointwise.
  simp only [hc, hd, true_and, Moreau.mem_prox_iff]
  rw [funext (Moreau.objective_apply (fun x ↦ ψ (x, s.2)) (c / 2) s.1),
    funext (Moreau.objective_apply (fun y ↦ ψ (t.1, y)) (d / 2) s.2)]

variable {ψ : X × Y → WithTop ℝ} {c d : ℝ} {s t : X × Y}

/-- An exact proximal sweep decreases the objective by at least the sum of the two
weighted squared block displacements. -/
theorem prox_step_sufficient_decrease (ht : t ∈ prox_step ψ c d s) :
    ψ t + WithTop.some ((c / 2) * ‖t.1 - s.1‖ ^ 2 + (d / 2) * ‖t.2 - s.2‖ ^ 2) ≤ ψ s := by
  -- Compare with the old coordinate in each update, where its penalty is zero.
  have h := (mem_prox_step_iff _ _ _ _ _).mp ht
  obtain ⟨hx, hy⟩ := (mem_prox_step_iff_of_pos _ _ _ h.1.1 h.2.1).mp ht
  have hfirst := isMinOn_univ_iff.mp hx s.1
  have hsecond := isMinOn_univ_iff.mp hy s.2
  simp only [sub_self, norm_zero, zero_pow (Nat.succ_ne_zero 1), mul_zero,
    WithTop.coe_zero, add_zero] at hfirst hsecond
  rw [add_comm ((c / 2) * ‖t.1 - s.1‖ ^ 2), WithTop.coe_add, ← add_assoc]
  exact (add_le_add hsecond le_rfl).trans hfirst

/-- The mixed and final points of an exact sweep are
finite when the first slice has a finite comparison point. -/
theorem prox_step_finite (ht : t ∈ prox_step ψ c d s)
    {x : X} (hFinite : ψ (x, s.2) < ⊤) : ψ (t.1, s.2) < ⊤ ∧ ψ t < ⊤ := by
  -- First transfer finiteness through the first comparison, then through the second.
  have h := (mem_prox_step_iff _ _ _ _ _).mp ht
  obtain ⟨hx, hy⟩ := (mem_prox_step_iff_of_pos _ _ _ h.1.1 h.2.1).mp ht
  have hMixed := (isMinOn_univ_iff.mp hx x).trans_lt
    (WithTop.add_lt_top.mpr ⟨hFinite, WithTop.coe_lt_top _⟩)
  have hFin := (WithTop.add_lt_top.mp hMixed).1
  have hNew := (isMinOn_univ_iff.mp hy s.2).trans_lt
    (WithTop.add_lt_top.mpr ⟨hFin, WithTop.coe_lt_top _⟩)
  exact ⟨hFin, (WithTop.add_lt_top.mp hNew).1⟩

end AlternatingMinimization
