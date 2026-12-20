/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Shu Miao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RecessionCone.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import ReasLib.Analysis.Convex.AsymptoticCone
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Topology of recession cones

The recession cone of a closed set in a real normed space is closed.
For a nonempty closed convex set, recession directions are exactly the
asymptotic directions obtained as limits of points scaled by nonnegative
coefficients tending to zero. A ray contained in such a set supplies a
recession direction from every base point. A ray in a convex set also
supplies a recession direction of its closure.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 8.
-/

public section

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The recession cone of a closed set is closed. -/
lemma recessionCone_isClosed_of_closed {C : Set E}
    (hC : IsClosed C) : IsClosed (Set.rayRecessionCone ℝ C) := by
  classical
  have hclosed_aux :
      ∀ (x : E) (t : ℝ),
        IsClosed {y : E | x + t • y ∈ C} := by
    intro x t
    have hcont : Continuous fun y : E => x + t • y := by
      fun_prop
    exact hC.preimage hcont
  have hrepr :
      Set.rayRecessionCone ℝ C =
        ⋂ x, ⋂ (hx : x ∈ C), ⋂ (t : ℝ), ⋂ (ht : 0 ≤ t),
          {y : E | x + t • y ∈ C} := by
    ext y
    rw [Set.mem_rayRecessionCone_iff]
    constructor
    · intro hy
      refine Set.mem_iInter.2 ?_
      intro x
      refine Set.mem_iInter.2 ?_
      intro hx
      refine Set.mem_iInter.2 ?_
      intro t
      refine Set.mem_iInter.2 ?_
      intro ht
      exact hy hx t ht
    · intro hy x hx t ht
      have hy' :
          y ∈ {y : E | x + t • y ∈ C} :=
        (Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 hy x) hx) t) ht)
      simpa using hy'
  have hclosed :
      IsClosed
        (⋂ x, ⋂ (hx : x ∈ C), ⋂ (t : ℝ), ⋂ (ht : 0 ≤ t),
          {y : E | x + t • y ∈ C}) := by
    refine isClosed_iInter ?_
    intro x
    refine isClosed_iInter ?_
    intro hx
    refine isClosed_iInter ?_
    intro t
    refine isClosed_iInter ?_
    intro ht
    exact hclosed_aux x t
  simpa [hrepr] using hclosed

/-- A nonnegative affine ray in `C` gives a sequence of points of `C` whose antitone
null-scaled limit is the direction of the ray. -/
theorem halfline_seq_data {C : Set E}
    {x0 y : E}
    (hx0 : ∀ t : ℝ, 0 ≤ t → x0 + t • y ∈ C) :
    ∃ (x : ℕ → E) (r : ℕ → ℝ),
      (∀ n, x n ∈ C) ∧ Antitone r ∧ Filter.Tendsto r Filter.atTop (𝓝 (0 : ℝ)) ∧
        Filter.Tendsto (fun n => r n • x n) Filter.atTop (𝓝 y) := by
  refine ⟨(fun n => x0 + ((n : ℝ) + 1) • y), (fun n => 1 / ((n : ℝ) + 1)), ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    have hnonneg : 0 ≤ (n : ℝ) + 1 := by linarith
    exact hx0 ((n : ℝ) + 1) hnonneg
  · intro m n hmn
    dsimp
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have hle' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith
    exact one_div_le_one_div_of_le hpos hle
  · simpa using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (0 : ℝ)))
  · have hcont_smul : Continuous fun t : ℝ => t • x0 := by
      continuity
    have hsmul :
        Filter.Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • x0) Filter.atTop (𝓝 (0 : _)) :=
      (by
        simpa using!
          (hcont_smul.continuousAt.tendsto.comp
            (tendsto_one_div_add_atTop_nhds_zero_nat :
              Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (0 : ℝ)))))
    have hcont_add : Continuous fun z : E => z + y := by
      continuity
    have hlim :
        Filter.Tendsto
            (fun n : ℕ => (1 / ((n : ℝ) + 1)) • x0 + y) Filter.atTop (𝓝 y) := by
      simpa using! (hcont_add.continuousAt.tendsto.comp hsmul)
    have hform :
        (fun n : ℕ => (1 / ((n : ℝ) + 1)) • (x0 + ((n : ℝ) + 1) • y)) =
          fun n : ℕ => (1 / ((n : ℝ) + 1)) • x0 + y := by
      funext n
      have hne : (n : ℝ) + 1 ≠ 0 := by linarith
      calc
        (1 / ((n : ℝ) + 1)) • (x0 + ((n : ℝ) + 1) • y)
            = (1 / ((n : ℝ) + 1)) • x0 +
                (1 / ((n : ℝ) + 1)) • (((n : ℝ) + 1) • y) := by
                  simp [smul_add]
        _ = (1 / ((n : ℝ) + 1)) • x0 + y := by
              simp [smul_smul, hne]
    refine hlim.congr' ?_
    refine Filter.Eventually.of_forall ?_
    intro n
    exact (congrArg (fun f => f n) hform).symm

/-- Every recession direction of a nonempty set is a limit of points of the set
scaled by an antitone sequence of coefficients tending to zero. -/
lemma recessionCone_subset_seq_limits {C : Set E}
    (hCne : C.Nonempty) {y : E} (hy : y ∈ Set.rayRecessionCone ℝ C) :
    ∃ (x : ℕ → E) (r : ℕ → ℝ),
      (∀ n, x n ∈ C) ∧ Antitone r ∧ Filter.Tendsto r Filter.atTop (𝓝 (0 : ℝ)) ∧
        Filter.Tendsto (fun n => r n • x n) Filter.atTop (𝓝 y) := by
  obtain ⟨x0, hx0⟩ := hCne
  exact halfline_seq_data (Set.mem_rayRecessionCone_iff.mp hy hx0)

/-- If points of a closed convex set are scaled by eventually nonnegative coefficients
tending to zero, any limit of the scaled points is a recession direction. -/
theorem mem_recessionCone_of_tendsto_zero_smul {C : Set E} (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) {x : ℕ → E} {r : ℕ → ℝ} {y : E}
    (hx : ∀ n, x n ∈ C) (hr_nonneg : ∀ᶠ n in atTop, 0 ≤ r n)
    (hr : Tendsto r atTop (𝓝 0)) (hscaled : Tendsto (fun n => r n • x n) atTop (𝓝 y)) :
    y ∈ Set.rayRecessionCone ℝ C := by
  rw [Set.mem_rayRecessionCone_iff]
  intro z hz t ht
  have htr : Tendsto (fun n => t * r n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := t)).mul hr
  have hleft : Tendsto (fun n => (1 - t * r n) • z) atTop (𝓝 z) := by
    have hcoeff : Tendsto (fun n => 1 - t * r n) atTop (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds.sub htr : Tendsto _ _ (𝓝 ((1 : ℝ) - 0)))
    simpa only [one_smul] using hcoeff.smul (tendsto_const_nhds (x := z))
  have hright : Tendsto (fun n => t • (r n • x n)) atTop (𝓝 (t • y)) :=
    hscaled.const_smul t
  apply hCclosed.mem_of_tendsto (hleft.add hright)
  filter_upwards [hr_nonneg, (tendsto_order.1 htr).2 1 zero_lt_one] with n hn hn'
  rw [smul_smul]
  exact hCconv hz (hx n) (sub_nonneg.mpr hn'.le) (mul_nonneg ht hn) (sub_add_cancel 1 _)

/-- An antitone null sequence of scalars times points of a nonempty closed convex set
can converge only to a recession direction. -/
lemma seq_limits_subset_recessionCone
    {C : Set E} (hCne : C.Nonempty) (hCclosed : IsClosed C)
    (hCconv : Convex Real C) {y : E}
    (hy :
      ∃ (x : ℕ → E) (r : ℕ → ℝ),
        (∀ n, x n ∈ C) ∧ Antitone r ∧ Filter.Tendsto r Filter.atTop (𝓝 (0 : ℝ)) ∧
          Filter.Tendsto (fun n => r n • x n) Filter.atTop (𝓝 y)) :
    y ∈ Set.rayRecessionCone ℝ C := by
  rcases hy with ⟨x, r, hxC, hr_anti, hr, hscaled⟩
  exact mem_recessionCone_of_tendsto_zero_smul hCclosed hCconv hxC
    (Eventually.of_forall (hr_anti.le_of_tendsto hr)) hr hscaled

/-- A nonnegative affine ray contained in a nonempty closed convex set determines
a recession direction of the set. -/
theorem halfline_mem_recessionCone {C : Set E}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    {x0 y : E}
    (hx0 : ∀ t : ℝ, 0 ≤ t → x0 + t • y ∈ C) :
    y ∈ Set.rayRecessionCone ℝ C := by
  have hseq := halfline_seq_data (C := C) (x0 := x0) (y := y) hx0
  exact seq_limits_subset_recessionCone (C := C) hCne hCclosed hCconv hseq

/-- The recession cone of a nonempty closed convex set agrees with its asymptotic cone. -/
theorem recessionCone_eq_asymptoticCone {C : Set E}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C) :
    Set.rayRecessionCone ℝ C = (asymptoticCone ℝ C : Set E) := by
  ext y
  rw [Set.mem_rayRecessionCone_iff]
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := hCne
    exact mem_asymptoticCone_of_forall_nonneg_add_smul_mem (hy hx)
  · intro hy x hx t ht
    simpa only [vadd_eq_add, add_comm] using
      hCconv.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone hCclosed ht hy hx

/-- A ray in a convex set gives a recession direction of its closure. -/
lemma mem_recessionCone_closure_of_exists_ray {n : ℕ} {K : Set (Fin n → ℝ)} {d : Fin n → ℝ}
    (hKconv : Convex ℝ K) (hRay : ∃ x0 ∈ K, ∀ t : ℝ, 0 ≤ t → x0 + t • d ∈ K) :
    d ∈ Set.rayRecessionCone ℝ (closure K) := by
  obtain ⟨x0, hx0, hray⟩ := hRay
  exact halfline_mem_recessionCone ⟨x0, subset_closure hx0⟩ isClosed_closure hKconv.closure
    (fun t ht => subset_closure (hray t ht))
