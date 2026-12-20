/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Algebra.Order.Field.Basic

/-!
# Closed-ball formulas for neighborhood limits

For a complete-lattice-valued function on a normed additive group, the
neighborhood limsup is the infimum of the suprema over positive-radius closed
balls centered at the point. Dually, the liminf is the supremum of the ball
infima. The radii in either formula may be restricted to lie below any
positive cap.

The union of the concentric closed balls of positive radius below a cap is the
open ball of that radius. Taking suprema or infima over this family therefore
gives the corresponding open-ball extremum, and applying this in each variable
gives open-ball formulas for the closed-ball minimax and maximin.
-/

public section

/-- The neighborhood upper limit is the infimum of the suprema over positive-radius
closed balls centered at the point. -/
theorem Filter.limsup_nhds_eq_iInf_iSup_closedBall {X α : Type*}
    [NormedAddCommGroup X] [CompleteLattice α] (f : X → α) (x : X) :
    Filter.limsup f (nhds x) =
      ⨅ (r : {r : ℝ // 0 < r}), ⨆ (y : {y : X // ‖y - x‖ ≤ r.1}), f y.1 := by
  simpa [Metric.closedBall, dist_eq_norm, iInf_subtype, iSup_subtype] using
    (Filter.HasBasis.limsup_eq_iInf_iSup (u := f) (Metric.nhds_basis_closedBall (x := x)))

/-- The neighborhood lower limit is the supremum of the infima over positive-radius
closed balls centered at the point. -/
theorem Filter.liminf_nhds_eq_iSup_iInf_closedBall {X α : Type*}
    [NormedAddCommGroup X] [CompleteLattice α] (f : X → α) (x : X) :
    Filter.liminf f (nhds x) =
      ⨆ (r : {r : ℝ // 0 < r}), ⨅ (y : {y : X // ‖y - x‖ ≤ r.1}), f y.1 := by
  simpa [Metric.closedBall, dist_eq_norm, iInf_subtype, iSup_subtype] using
    (Filter.HasBasis.liminf_eq_iSup_iInf (u := f) (Metric.nhds_basis_closedBall (x := x)))

/-- Restricting a monotone family on the positive real radii to radii strictly below
a positive cap preserves its infimum. -/
theorem iInf_cappedPositiveRadii_eq_of_monotone {α : Type*} [CompleteLattice α]
    (δ : {δ : ℝ // 0 < δ}) (g : {r : ℝ // 0 < r} → α) (hMono : Monotone g) :
    (⨅ r : {r : ℝ // 0 < r ∧ r < δ.1}, g ⟨r.1, r.2.1⟩) = ⨅ r, g r := by
  let restrict (r : {r : ℝ // 0 < r ∧ r < δ.1}) : {r : ℝ // 0 < r} := ⟨r.1, r.2.1⟩
  have hCapped (r : {r : ℝ // 0 < r}ᵒᵈ) : ∃ i, r ≤ (restrict i : {r : ℝ // 0 < r}ᵒᵈ) := by
    refine ⟨⟨min r.1 (δ.1 / 2), lt_min r.2 (half_pos δ.2),
      (min_le_right _ _).trans_lt (half_lt_self δ.2)⟩, ?_⟩
    change min r.1 (δ.1 / 2) ≤ r.1
    exact min_le_left _ _
  exact hMono.dual.iSup_comp_eq hCapped

/-- Restricting an antitone family on the positive real radii to radii strictly below
a positive cap preserves its supremum. -/
theorem iSup_cappedPositiveRadii_eq_of_antitone {α : Type*} [CompleteLattice α]
    (ε : {ε : ℝ // 0 < ε}) (g : {r : ℝ // 0 < r} → α) (hAnti : Antitone g) :
    (⨆ r : {r : ℝ // 0 < r ∧ r < ε.1}, g ⟨r.1, r.2.1⟩) = ⨆ r, g r :=
  iInf_cappedPositiveRadii_eq_of_monotone (α := αᵒᵈ) ε g hAnti

/-- Restricting a closed-ball supremum to positive radii below a positive cap preserves
its value. A nonpositive radius has an empty ball or contributes only the center, which
belongs to every positive-radius ball. -/
theorem iSup_closedBall_eq_iSup_positiveRadii {X α : Type*} [NormedAddCommGroup X] [CompleteLattice α]
    (f : X → α) (x : X) (cap : {r : ℝ // 0 < r}) :
    (⨆ r : {r : ℝ // r < cap.1}, ⨆ y : {y : X // ‖y - x‖ ≤ r.1}, f y.1) =
      (⨆ r : {r : ℝ // 0 < r ∧ r < cap.1}, ⨆ y : {y : X // ‖y - x‖ ≤ r.1}, f y.1) := by
  apply le_antisymm
  · refine iSup_le fun r => ?_
    by_cases hr : 0 < r.1
    · exact le_iSup_of_le ⟨r.1, hr, r.2⟩ le_rfl
    · refine iSup_le fun y => ?_
      refine le_iSup_of_le ⟨cap.1 / 2, half_pos cap.2, half_lt_self cap.2⟩ ?_
      exact le_iSup_of_le ⟨y.1, y.2.trans ((le_of_not_gt hr).trans (half_pos cap.2).le)⟩ le_rfl
  · exact iSup_le fun r => le_iSup_of_le ⟨r.1, r.2.2⟩ le_rfl

/-- Restricting a closed-ball infimum to positive radii below a positive cap preserves
its value. A nonpositive radius has an empty ball or contributes only the center, which
belongs to every positive-radius ball. -/
theorem iInf_closedBall_eq_iInf_positiveRadii {X α : Type*} [NormedAddCommGroup X] [CompleteLattice α]
    (f : X → α) (x : X) (cap : {r : ℝ // 0 < r}) :
    (⨅ r : {r : ℝ // r < cap.1}, ⨅ y : {y : X // ‖y - x‖ ≤ r.1}, f y.1) =
      (⨅ r : {r : ℝ // 0 < r ∧ r < cap.1}, ⨅ y : {y : X // ‖y - x‖ ≤ r.1}, f y.1) :=
  iSup_closedBall_eq_iSup_positiveRadii (α := αᵒᵈ) f x cap

/-- The supremum over closed balls with positive radii strictly below a cap is the
supremum over the open ball at that cap. -/
theorem iSup_closedBall_positiveRadii_eq_openBall {X α : Type*}
    [NormedAddCommGroup X] [CompleteLattice α] (f : X → α) (x : X) (cap : {r : ℝ // 0 < r}) :
    (⨆ r : {r : ℝ // 0 < r ∧ r < cap.1}, ⨆ y : {y : X // ‖y - x‖ ≤ r.1}, f y.1) =
      ⨆ y : {y : X // ‖y - x‖ < cap.1}, f y.1 := by
  apply le_antisymm
  · exact iSup_le fun r => iSup_le fun y => le_iSup_of_le ⟨y.1, y.2.trans_lt r.2.2⟩ le_rfl
  · refine iSup_le fun y => ?_
    have hr : ‖y.1 - x‖ < (‖y.1 - x‖ + cap.1) / 2 := left_lt_add_div_two.mpr y.2
    refine le_iSup_of_le
      ⟨_, (norm_nonneg _).trans_lt hr, add_div_two_lt_right.mpr y.2⟩ ?_
    exact le_iSup_of_le ⟨y.1, hr.le⟩ le_rfl

/-- The infimum over closed balls with positive radii strictly below a cap is the
infimum over the open ball at that cap. -/
theorem iInf_closedBall_positiveRadii_eq_openBall {X α : Type*}
    [NormedAddCommGroup X] [CompleteLattice α] (f : X → α) (x : X) (cap : {r : ℝ // 0 < r}) :
    (⨅ r : {r : ℝ // 0 < r ∧ r < cap.1}, ⨅ y : {y : X // ‖y - x‖ ≤ r.1}, f y.1) =
      ⨅ y : {y : X // ‖y - x‖ < cap.1}, f y.1 :=
  iSup_closedBall_positiveRadii_eq_openBall (α := αᵒᵈ) f x cap

/-- In the closed-ball minimax envelope, both the outer and inner radius families can
be restricted to positive radii below their respective caps without changing the value. -/
theorem closedBallMinimax_eq_positiveRadii {X Y α : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [CompleteLattice α]
    (K : X → Y → α)
    (u : X) (x : Y)
    (ε : {ε : ℝ // 0 < ε}) (δ : {δ : ℝ // 0 < δ}) :
    (⨅ (ρz : {ρ : ℝ // ρ < δ.1}),
      ⨅ (z : {z : Y // ‖z - x‖ ≤ ρz.1}),
        ⨆ (ρw : {ρ : ℝ // ρ < ε.1}),
          ⨆ (w : {w : X // ‖w - u‖ ≤ ρw.1}), K w.1 z.1)
      =
    (⨅ (ρz : {ρ : ℝ // 0 < ρ ∧ ρ < δ.1}),
      ⨅ (z : {z : Y // ‖z - x‖ ≤ ρz.1}),
        ⨆ (ρw : {ρ : ℝ // 0 < ρ ∧ ρ < ε.1}),
          ⨆ (w : {w : X // ‖w - u‖ ≤ ρw.1}), K w.1 z.1) := by
  refine (iInf_congr fun (r : {r : ℝ // r < δ.1}) =>
    iInf_congr fun (z : {z : Y // ‖z - x‖ ≤ r.1}) =>
      iSup_closedBall_eq_iSup_positiveRadii (fun w => K w z.1) u ε).trans ?_
  exact iInf_closedBall_eq_iInf_positiveRadii
    (fun z => ⨆ (r : {r : ℝ // 0 < r ∧ r < ε.1}),
        ⨆ (w : {w : X // ‖w - u‖ ≤ r.1}), K w.1 z) x δ

/-- In the closed-ball maximin envelope, both the outer and inner radius families can
be restricted to positive radii below their respective caps without changing the value. -/
theorem closedBallMaximin_eq_positiveRadii {X Y α : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [CompleteLattice α]
    (K : X → Y → α)
    (u : X) (x : Y)
    (ε : {ε : ℝ // 0 < ε}) (δ : {δ : ℝ // 0 < δ}) :
    (⨆ (ρw : {ρ : ℝ // ρ < ε.1}),
      ⨆ (w : {w : X // ‖w - u‖ ≤ ρw.1}),
        ⨅ (ρz : {ρ : ℝ // ρ < δ.1}),
          ⨅ (z : {z : Y // ‖z - x‖ ≤ ρz.1}), K w.1 z.1)
      =
    (⨆ (ρw : {ρ : ℝ // 0 < ρ ∧ ρ < ε.1}),
      ⨆ (w : {w : X // ‖w - u‖ ≤ ρw.1}),
        ⨅ (ρz : {ρ : ℝ // 0 < ρ ∧ ρ < δ.1}),
          ⨅ (z : {z : Y // ‖z - x‖ ≤ ρz.1}), K w.1 z.1) := by
  refine (iSup_congr fun (r : {r : ℝ // r < ε.1}) =>
    iSup_congr fun (w : {w : X // ‖w - u‖ ≤ r.1}) =>
      iInf_closedBall_eq_iInf_positiveRadii (fun z => K w.1 z) x δ).trans ?_
  exact iSup_closedBall_eq_iSup_positiveRadii
    (fun w => ⨅ (r : {r : ℝ // 0 < r ∧ r < δ.1}),
        ⨅ (z : {z : Y // ‖z - x‖ ≤ r.1}), K w z.1) u ε

/-- The minimax over positive-radius closed balls below two caps equals the minimax
over the open balls with those caps. -/
theorem closedBallMinimax_positiveRadii_eq_openBall {X Y α : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [CompleteLattice α]
    (K : X → Y → α)
    (u : X) (x : Y)
    (ε : {ε : ℝ // 0 < ε}) (δ : {δ : ℝ // 0 < δ}) :
    (⨅ (ρz : {ρ : ℝ // 0 < ρ ∧ ρ < δ.1}),
      ⨅ (z : {z : Y // ‖z - x‖ ≤ ρz.1}),
        ⨆ (ρw : {ρ : ℝ // 0 < ρ ∧ ρ < ε.1}),
          ⨆ (w : {w : X // ‖w - u‖ ≤ ρw.1}), K w.1 z.1)
      =
    (⨅ (z : {z : Y // ‖z - x‖ < δ.1}),
      ⨆ (w : {w : X // ‖w - u‖ < ε.1}), K w.1 z.1) := by
  refine (iInf_congr fun (r : {r : ℝ // 0 < r ∧ r < δ.1}) =>
    iInf_congr fun (z : {z : Y // ‖z - x‖ ≤ r.1}) =>
      iSup_closedBall_positiveRadii_eq_openBall (fun w => K w z.1) u ε).trans ?_
  exact iInf_closedBall_positiveRadii_eq_openBall
    (fun z => ⨆ (w : {w : X // ‖w - u‖ < ε.1}), K w.1 z) x δ

/-- The maximin over positive-radius closed balls below two caps equals the maximin
over the open balls with those caps. -/
theorem closedBallMaximin_positiveRadii_eq_openBall {X Y α : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [CompleteLattice α]
    (K : X → Y → α)
    (u : X) (x : Y)
    (ε : {ε : ℝ // 0 < ε}) (δ : {δ : ℝ // 0 < δ}) :
    (⨆ (ρw : {ρ : ℝ // 0 < ρ ∧ ρ < ε.1}),
      ⨆ (w : {w : X // ‖w - u‖ ≤ ρw.1}),
        ⨅ (ρz : {ρ : ℝ // 0 < ρ ∧ ρ < δ.1}),
          ⨅ (z : {z : Y // ‖z - x‖ ≤ ρz.1}), K w.1 z.1)
      =
    (⨆ (w : {w : X // ‖w - u‖ < ε.1}),
      ⨅ (z : {z : Y // ‖z - x‖ < δ.1}), K w.1 z.1) := by
  refine (iSup_congr fun (r : {r : ℝ // 0 < r ∧ r < ε.1}) =>
    iSup_congr fun (w : {w : X // ‖w - u‖ ≤ r.1}) =>
      iInf_closedBall_positiveRadii_eq_openBall (fun z => K w.1 z) x δ).trans ?_
  exact iSup_closedBall_positiveRadii_eq_openBall
    (fun w => ⨅ (z : {z : Y // ‖z - x‖ < δ.1}), K w z.1) u ε
