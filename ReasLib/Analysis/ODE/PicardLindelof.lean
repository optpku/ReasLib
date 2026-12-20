/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Local existence and uniqueness for scalar ODEs

The Picard–Lindelöf theorem on a closed rectangle applies to a continuous
scalar vector field that is uniformly Lipschitz in the state variable. For
initial data in the interior, it gives a solution on a symmetric closed time
interval that stays in the rectangle. The solution is continuous on the closed
interval, satisfies the differential equation in its interior, and is unique
among curves with these properties and the same initial value.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 6, Section 6.3.
-/

public section

open scoped NNReal Topology

namespace ODE

/-- For a continuous scalar vector field on a closed rectangle that is uniformly Lipschitz
in the state variable, an interior initial point admits a solution on a positive symmetric
closed time interval contained in the rectangle's time interval. The solution is continuous
and stays in the closed state interval, and it satisfies the differential equation with ordinary
derivatives on the interior of the time interval. Every curve with the same continuity, range,
interior derivative, and initial value agrees with it on the whole closed time interval. -/
theorem exists_local_solution_uniqueOn_rectangle
    {a b c d : ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Ioo c d) (F : ℝ → ℝ → ℝ)
    (hcont :
      ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
        (Set.Icc a b ×ˢ Set.Icc c d))
    (hLip :
      ∃ L, 0 ≤ L ∧ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, ∀ z ∈ Set.Icc c d,
        |F x y - F x z| ≤ L * |y - z|) :
    ∃ h, 0 < h ∧ Set.Icc (x₀ - h) (x₀ + h) ⊆ Set.Icc a b ∧
      ∃ f : ℝ → ℝ,
        ContinuousOn f (Set.Icc (x₀ - h) (x₀ + h)) ∧
        (∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), f x ∈ Set.Icc c d) ∧
        (∀ x ∈ Set.Ioo (x₀ - h) (x₀ + h), HasDerivAt f (F x (f x)) x) ∧
        f x₀ = y₀ ∧
        ∀ g : ℝ → ℝ,
          ContinuousOn g (Set.Icc (x₀ - h) (x₀ + h)) →
          (∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), g x ∈ Set.Icc c d) →
          (∀ x ∈ Set.Ioo (x₀ - h) (x₀ + h), HasDerivAt g (F x (g x)) x) →
          g x₀ = y₀ →
          Set.EqOn g f (Set.Icc (x₀ - h) (x₀ + h)) := by
  classical
  rcases hx₀ with ⟨hx₀a, hx₀b⟩
  rcases hy₀ with ⟨hy₀c, hy₀d⟩
  -- radius in y
  let α : ℝ := min (y₀ - c) (d - y₀) / 2
  have hyc' : 0 < y₀ - c := sub_pos.mpr hy₀c
  have hyd' : 0 < d - y₀ := sub_pos.mpr hy₀d
  have hαpos : 0 < α := by
    have : 0 < min (y₀ - c) (d - y₀) := lt_min hyc' hyd'
    have : 0 < min (y₀ - c) (d - y₀) / 2 := by nlinarith
    simpa [α] using this
  have hαnonneg : 0 ≤ α := le_of_lt hαpos
  have hball : Metric.closedBall y₀ α ⊆ Set.Icc c d := by
    rw [Real.closedBall_eq_Icc]
    have hmin : 0 ≤ min (y₀ - c) (d - y₀) := le_of_lt (lt_min hyc' hyd')
    have hhalf : α ≤ min (y₀ - c) (d - y₀) := half_le_self hmin
    have hleft := hhalf.trans (min_le_left _ _)
    have hright := hhalf.trans (min_le_right _ _)
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  -- a uniform bound on F on the big rectangle `I × J`
  have hs : IsCompact (Set.Icc a b ×ˢ Set.Icc c d) := (isCompact_Icc).prod (isCompact_Icc)
  rcases hs.exists_bound_of_continuousOn hcont with ⟨C, hC⟩
  let M : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hM : ∀ p ∈ (Set.Icc a b ×ˢ Set.Icc c d), ‖F p.1 p.2‖ ≤ (M : ℝ) := by
    intro p hp
    have := hC p hp
    exact this.trans (le_max_left _ _)
  -- time radius inside `I`
  let hI : ℝ := min (x₀ - a) (b - x₀) / 2
  have hx₀a' : 0 < x₀ - a := sub_pos.mpr hx₀a
  have hx₀b' : 0 < b - x₀ := sub_pos.mpr hx₀b
  have hhIpos : 0 < hI := by
    have : 0 < min (x₀ - a) (b - x₀) := lt_min hx₀a' hx₀b'
    have : 0 < min (x₀ - a) (b - x₀) / 2 := by nlinarith
    simpa [hI] using this
  -- choose `h` small enough for both inclusion and `M * h ≤ α`
  let h : ℝ := min hI (α / ((M : ℝ) + 1))
  have hden : 0 < (M : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (show 0 ≤ (M : ℝ) from M.2) (by norm_num)
  have hpos : 0 < h := lt_min hhIpos (div_pos hαpos hden)
  have hIcc : Set.Icc (x₀ - h) (x₀ + h) ⊆ Set.Icc a b := by
    intro x hx
    have hh : h ≤ hI := min_le_left _ _
    have hmin0 : 0 ≤ min (x₀ - a) (b - x₀) := le_of_lt (lt_min hx₀a' hx₀b')
    have hhI1 : hI ≤ x₀ - a := by
      have : hI ≤ min (x₀ - a) (b - x₀) := by
        simpa [hI] using (half_le_self hmin0)
      exact this.trans (min_le_left _ _)
    have hhI2 : hI ≤ b - x₀ := by
      have : hI ≤ min (x₀ - a) (b - x₀) := by
        simpa [hI] using (half_le_self hmin0)
      exact this.trans (min_le_right _ _)
    have ha0 : a ≤ x₀ - h := by linarith [hh, hhI1]
    have hb0 : x₀ + h ≤ b := by linarith [hh, hhI2]
    exact ⟨le_trans ha0 hx.1, le_trans hx.2 hb0⟩
  have hMh : (M : ℝ) * h ≤ α := by
    have hle : h ≤ α / ((M : ℝ) + 1) := min_le_right _ _
    have hineq : (M : ℝ) * (α / ((M : ℝ) + 1)) ≤ α := by
      have hle' : (M : ℝ) / ((M : ℝ) + 1) ≤ 1 := by
        have : (M : ℝ) ≤ (M : ℝ) + 1 := by linarith
        exact (div_le_one hden).2 this
      calc
        (M : ℝ) * (α / ((M : ℝ) + 1)) = α * ((M : ℝ) / ((M : ℝ) + 1)) := by ring
        _ ≤ α * 1 := by gcongr
        _ = α := by ring
    have hM0 : 0 ≤ (M : ℝ) := M.2
    exact (mul_le_mul_of_nonneg_left hle hM0).trans hineq
  -- Build `IsPicardLindelof` on `[x₀-h, x₀+h]` with ball radius `α`
  let tmin : ℝ := x₀ - h
  let tmax : ℝ := x₀ + h
  have ht0 : x₀ ∈ Set.Icc tmin tmax := by
    constructor <;> linarith
  let t₀' : Set.Icc tmin tmax := ⟨x₀, ht0⟩
  let aRad : NNReal := ⟨α, hαnonneg⟩
  rcases hLip with ⟨L', hL'0, hL'⟩
  let K : NNReal := ⟨L', hL'0⟩
  have hsub_time : Set.Icc tmin tmax ⊆ Set.Icc a b := by
    simpa [tmin, tmax] using hIcc
  have hcont_small :
      ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc tmin tmax ×ˢ Set.Icc c d) := by
    refine hcont.mono ?_
    intro p hp
    exact ⟨hsub_time hp.1, hp.2⟩
  have hf : IsPicardLindelof F t₀' y₀ aRad 0 M K := by
    refine IsPicardLindelof.mk ?_ ?_ ?_ ?_
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro y hy z hz
      rw [Real.dist_eq, Real.dist_eq]
      change |F t y - F t z| ≤ L' * |y - z|
      exact hL' t (hsub_time ht) y (hball hy) z (hball hz)
    · intro x hx
      exact ODE.continuousOn_comp (f := F) hcont_small continuous_const.continuousOn
        (fun _ _ => hball hx)
    · intro t ht x hx
      exact hM (t, x) ⟨hsub_time ht, hball hx⟩
    · have hupper : tmax - x₀ = h := by dsimp [tmax]; ring
      have hlower : x₀ - tmin = h := by dsimp [tmin]; ring
      change (M : ℝ) * max (tmax - x₀) (x₀ - tmin) ≤ α - (0 : ℝ)
      rw [hupper, hlower, max_self, sub_zero]
      exact hMh
  -- Use the fixed-point curve and its state-ball bound on the closed time interval.
  have hx_init : y₀ ∈ Metric.closedBall y₀ ((0 : NNReal) : ℝ) := by simp
  obtain ⟨curve, hcurve⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx_init
  let f : ℝ → ℝ := curve.compProj
  have hf0 : f x₀ = y₀ := by
    change curve.compProj (t₀' : ℝ) = y₀
    rw [ODE.FunSpace.compProj_val, ← hcurve, ODE.FunSpace.next_apply₀]
  have hfcont : ContinuousOn f (Set.Icc tmin tmax) :=
    curve.continuous_compProj.continuousOn
  have hfrange (t : ℝ) : f t ∈ Set.Icc c d :=
    hball (curve.compProj_mem_closedBall hf.mul_max_le)
  have hfwithin (t : ℝ) (ht : t ∈ Set.Icc tmin tmax) :
      HasDerivWithinAt f (F t (f t)) (Set.Icc tmin tmax) t := by
    change HasDerivWithinAt curve.compProj (F t (curve.compProj t)) (Set.Icc tmin tmax) t
    apply ODE.hasDerivWithinAt_picard_Icc t₀'.2 hf.continuousOn_uncurry hfcont
      (fun _ _ => curve.compProj_mem_closedBall hf.mul_max_le) y₀ ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hcurve]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  have hfderiv (t : ℝ) (ht : t ∈ Set.Ioo tmin tmax) : HasDerivAt f (F t (f t)) t :=
    (hfwithin t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨h, hpos, hIcc, f, hfcont, fun t _ => hfrange t, hfderiv, hf0, ?_⟩
  intro g hgcont hgrange hgderiv hg0
  have ht₀ : x₀ ∈ Set.Ioo tmin tmax := by
    dsimp [tmin, tmax]
    constructor <;> linarith
  have hv (t : ℝ) (ht : t ∈ Set.Ioo tmin tmax) :
      LipschitzOnWith K (F t) (Set.Icc c d) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [Real.dist_eq, Real.dist_eq]
    change |F t y - F t z| ≤ L' * |y - z|
    exact hL' t (hsub_time (Set.Ioo_subset_Icc_self ht)) y hy z hz
  exact ODE_solution_unique_of_mem_Icc (v := F) (s := fun _ => Set.Icc c d)
    hv ht₀ hgcont hgderiv (fun t ht => hgrange t (Set.Ioo_subset_Icc_self ht))
    hfcont hfderiv (fun t _ => hfrange t) (hg0.trans hf0.symm)

end ODE
