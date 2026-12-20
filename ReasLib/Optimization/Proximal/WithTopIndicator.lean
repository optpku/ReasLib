/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Normed.Projection
public import ReasLib.Optimization.Proximal.WithTop
public import ReasLib.Set.Indicator

/-!
# Proximal sets of WithTop indicators

For a nonempty set and a positive proximal parameter, the proximal
minimizers of its indicator are exactly its nearest points to the
center. On a finite-dimensional Euclidean space, the module expresses
this set for nonempty closed sets as the set-valued metric projection.
-/

public section

namespace Moreau

variable {E : Type*} [NormedAddCommGroup E]

/-- On `X`, the indicator objective is just the
quadratic penalty. -/
private lemma objective_indicatorTop_of_mem {X : Set E} {u : E} (hu : u ∈ X)
    (a : ℝ) (v : E) :
    objective X.indicatorTop a v u = WithTop.some (a * ‖u - v‖ ^ 2) := by
  -- The indicator contributes zero at a feasible point.
  rw [objective_apply, X.indicatorTop_of_mem u hu, zero_add]

/-- Outside `X`, the indicator objective is `⊤`. -/
private lemma objective_indicatorTop_of_notMem {X : Set E} {u : E} (hu : u ∉ X)
    (a : ℝ) (v : E) : objective X.indicatorTop a v u = ⊤ := by
  -- The finite penalty does not change an infinite indicator value.
  rw [objective_apply, X.indicatorTop_of_notMem u hu, WithTop.top_add]

/-- A positive quadratic penalty orders points of `X`
by their distance from its center. -/
private lemma objective_indicatorTop_le_iff {X : Set E} {a : ℝ} (ha : 0 < a)
    {u w : E} (hu : u ∈ X) (hw : w ∈ X) (v : E) :
    objective X.indicatorTop a v u ≤ objective X.indicatorTop a v w ↔
      ‖u - v‖ ≤ ‖w - v‖ := by
  -- Both objective values are finite, so compare their real penalties.
  rw [objective_indicatorTop_of_mem hu, objective_indicatorTop_of_mem hw]
  calc
    _ ↔ a * ‖u - v‖ ^ 2 ≤ a * ‖w - v‖ ^ 2 := WithTop.coe_le_coe
    _ ↔ ‖u - v‖ ^ 2 ≤ ‖w - v‖ ^ 2 := mul_le_mul_iff_right₀ ha
    _ ↔ ‖u - v‖ ≤ ‖w - v‖ := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

/-- For a nonempty `X` and positive `t`, a proximal
minimizer of the indicator is exactly a point of `X` minimizing the distance to `v`. -/
lemma mem_prox_indicatorTop_iff {X : Set E} (hne : X.Nonempty)
    {t : ℝ} (ht : 0 < t) {u v : E} :
    u ∈ prox X.indicatorTop t v ↔ u ∈ X ∧ IsMinOn (fun w ↦ ‖w - v‖) X u := by
  rw [mem_prox_iff, isMinOn_univ_iff, isMinOn_iff]
  have ha : 0 < t / 2 := div_pos ht zero_lt_two
  constructor
  · intro hmin
    -- A comparison with any feasible point rules out an infinite minimum.
    have hu : u ∈ X := by
      by_contra hOutside
      obtain ⟨w, hw⟩ := hne
      have hle := hmin w
      rw [objective_indicatorTop_of_notMem hOutside, objective_indicatorTop_of_mem hw] at hle
      exact WithTop.not_top_le_coe _ hle
    -- On `X`, the same comparisons say that `u` minimizes the norm.
    exact ⟨hu, fun w hw ↦ (objective_indicatorTop_le_iff ha hu hw v).mp (hmin w)⟩
  · rintro ⟨hu, hmin⟩ w
    -- Only feasible competitors can improve on the objective at `u`.
    by_cases hw : w ∈ X
    · exact (objective_indicatorTop_le_iff ha hu hw v).mpr (hmin w hw)
    · rw [objective_indicatorTop_of_notMem hw]
      exact le_top

/-- For a nonempty closed set `X` in Euclidean space and `0 < t`, the proximal set of
`X.indicatorTop` at `v` is the metric projection of `v` onto `X`. -/
theorem prox_indicatorTop_eq_metricProjection {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) (hne : X.Nonempty) (hclosed : IsClosed X)
    (ht : 0 < t) : Moreau.prox X.indicatorTop t v = X.metricProjection v := by
  -- Both sets have the same membership predicate; no attainment argument is needed.
  exact Set.ext fun u ↦ (mem_prox_indicatorTop_iff hne ht).trans
    (X.mem_metricProjection_iff_norm u v).symm

end Moreau
