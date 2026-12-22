/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ClarkeDifferential
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import ReasLib.Analysis.Calculus.ClarkeDirectionalDerivative.ContDiff
import ReasLib.Analysis.Calculus.ContDiff.Lipschitz
import ReasLib.Analysis.LocallyConvex.WeakDualSeparation
import Mathlib.Tactic.Linarith

public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Lattice

/-!
# Clarke differential of a finite maximum

For the pointwise maximum of a nonempty finite family of real-valued
functions on a real Hilbert space, the active indices are those that attain
the maximum at the base point. If every branch is continuously
differentiable there, the maximum is locally Lipschitz and its Clarke
differential is the convex hull of the active gradients, viewed as
continuous linear functionals.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 14.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace
open scoped BigOperators ClarkeDirectionalDerivative ClarkeDifferential

section

variable {E : Type*}

/-- The active index set for the finite-family maximum over `s` at `x`: those indices in `s`
whose value equals the maximum of `c · x` on `s`. -/
def activeIndices {ι : Type*} (s : Finset ι) (c : ι → E → ℝ) (x : E) : Set ι :=
  {i | i ∈ s ∧ ∀ j ∈ s, c j x ≤ c i x}

/-- An index is active exactly when it belongs to the finite family and its value
at the base point dominates the value of every index in the family there. -/
theorem mem_activeIndices_iff {ι : Type*} {s : Finset ι} {c : ι → E → ℝ} {x : E} {i : ι} :
    i ∈ activeIndices s c x ↔ i ∈ s ∧ ∀ j ∈ s, c j x ≤ c i x :=
  Iff.rfl

/-- The active index set is nonempty because a finite
maximum is attained on the owner `s`. -/
theorem activeIndices_nonempty {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (c : ι → E → ℝ)
    (x : E) :
    (activeIndices s c x).Nonempty := by
  classical
  rcases Finset.exists_mem_eq_sup' hs (fun i ↦ c i x) with ⟨i, his, hiMax⟩
  refine ⟨i, ?_⟩
  refine ⟨his, ?_⟩
  intro j hjs
  have hjle : c j x ≤ s.sup' hs (fun k ↦ c k x) :=
    Finset.le_sup'_of_le (s := s) (f := fun k ↦ c k x) hjs le_rfl
  simpa [hiMax] using hjle

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite pointwise maximum of scalar fields that are `C¹` at `x` is locally Lipschitz at
`x`. -/
theorem locallyLipschitzAt_pointwiseMax_of_contDiffAt
    {ι : Type*}
    (s : Finset ι)
    (hs : s.Nonempty)
    (c : ι → E → ℝ)
    (x : E)
    (hC1 : ∀ i ∈ s, ContDiffAt ℝ 1 (c i) x) :
    LocallyLipschitzAt (fun y ↦ s.sup' hs (fun i ↦ c i y)) x := by
  classical
  -- Reduce the finite `sup'` to repeated binary maxima and combine the branchwise witnesses.
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
      simpa [Finset.sup'_singleton] using (hC1 i (by simp)).locallyLipschitzAt
  | cons i t hi ht ih =>
      have hi_local : LocallyLipschitzAt (c i) x :=
        (hC1 i (by simp)).locallyLipschitzAt
      have ht_local : LocallyLipschitzAt (fun y ↦ t.sup' ht (fun j ↦ c j y)) x :=
        ih (fun j hj ↦ hC1 j (by simp [hj]))
      -- The recursive `sup'` formula rewrites the new finite maximum as a binary maximum.
      have hmax :
          LocallyLipschitzAt (fun y ↦ max (c i y) (t.sup' ht (fun j ↦ c j y))) x :=
        LocallyLipschitzAt.max_real hi_local ht_local
      have hsup :
          (fun y ↦ (insert i t).sup' (Finset.insert_nonempty i t) (fun j ↦ c j y)) =
            (fun y ↦ max (c i y) (t.sup' ht (fun j ↦ c j y))) := by
        funext y
        rw [Finset.sup'_insert]
      simpa [Finset.cons_eq_insert, hsup] using hmax

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The active-gradient set is finite because the active
indices form a subset of the finite owner `s`. -/
private theorem finite_activeGradients {ι : Type*} [CompleteSpace E]
    (s : Finset ι) (c : ι → E → ℝ) (x : E) :
    (((fun i ↦ toDual ℝ E (gradient (c i) x)) '' activeIndices s c x) : Set (StrongDual ℝ E)).Finite := by
  classical
  have hsubset : activeIndices s c x ⊆ (↑s : Set ι) := by
    intro i hi
    exact hi.1
  exact (s.finite_toSet.subset hsubset).image (fun i ↦ toDual ℝ E (gradient (c i) x))

variable [CompleteSpace E]

variable {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (c : ι → E → ℝ) (x : E)

/-- An active index attains the finite maximum at `x`. -/
theorem sup'_eq_of_mem_activeIndices
    {i : ι} (hi : i ∈ activeIndices s c x) :
    s.sup' hs (fun j ↦ c j x) = c i x := by
  -- The active-index inequalities give the upper bound, while the owner finset gives the lower
  -- bound by evaluating the supremum at the active branch itself.
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le hs (fun j ↦ c j x) (fun j hj ↦ hi.2 j hj)
  · exact Finset.le_sup'_of_le (s := s) (f := fun j ↦ c j x) hi.1 le_rfl

omit [CompleteSpace E] in
/-- An inactive branch stays strictly below the active-branch
supremum on a sufficiently small closed ball around `x`, once the active branches are packaged in
an explicit finset selector `sA`. -/
private theorem inactive_branch_lt_activeSup_on_closedBall
    {sA : Finset ι}
    (hsA : sA.Nonempty)
    (hsA_active : ∀ i, i ∈ sA ↔ i ∈ activeIndices s c x)
    {j : ι}
    (hC1 : ∀ i ∈ s, ContDiffAt ℝ 1 (c i) x)
    (hj : j ∈ s)
    (hjInactive : j ∉ activeIndices s c x) :
    ∃ ε > 0, ∀ y ∈ Metric.closedBall x ε,
      c j y < sA.sup' hsA (fun i ↦ c i y) := by
  have hsA' : sA.Nonempty := hsA
  rcases hsA with ⟨i0, hi0⟩
  have hi0Active : i0 ∈ activeIndices s c x := (hsA_active i0).1 hi0
  have hj_le_i0 : c j x ≤ c i0 x := hi0Active.2 j hj
  have hj_ne_i0 : c j x ≠ c i0 x := by
    intro hEq
    apply hjInactive
    refine ⟨hj, ?_⟩
    intro k hk
    have hk_le_i0 : c k x ≤ c i0 x := hi0Active.2 k hk
    simpa [hEq] using hk_le_i0
  have hj_lt_i0 : c j x < c i0 x := lt_of_le_of_ne hj_le_i0 hj_ne_i0
  let δ : ℝ := (c i0 x - c j x) / 4
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  have hcontj : ContinuousAt (c j) x := (hC1 j hj).continuousAt
  have hconti0 : ContinuousAt (c i0) x := (hC1 i0 hi0Active.1).continuousAt
  have hNj :
      Metric.closedBall (c j x) δ ∈ nhds (c j x) := Metric.closedBall_mem_nhds (c j x) hδ
  have hNi :
      Metric.closedBall (c i0 x) δ ∈ nhds (c i0 x) := Metric.closedBall_mem_nhds (c i0 x) hδ
  have hNj_pre :
      {y : E | c j y ∈ Metric.closedBall (c j x) δ} ∈ nhds x := hcontj hNj
  have hNi_pre :
      {y : E | c i0 y ∈ Metric.closedBall (c i0 x) δ} ∈ nhds x := hconti0 hNi
  obtain ⟨εj, hεj, hεjball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hNj_pre
  obtain ⟨εi, hεi, hεiball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hNi_pre
  let ε : ℝ := min εj εi
  have hε : 0 < ε := by
    dsimp [ε]
    exact lt_min hεj hεi
  refine ⟨ε, hε, ?_⟩
  intro y hy
  have hyj : c j y ∈ Metric.closedBall (c j x) δ := by
    apply hεjball
    exact Metric.closedBall_subset_closedBall (min_le_left _ _) hy
  have hyi0 : c i0 y ∈ Metric.closedBall (c i0 x) δ := by
    apply hεiball
    exact Metric.closedBall_subset_closedBall (min_le_right _ _) hy
  have hj_bound : |c j y - c j x| ≤ δ := by
    simpa [Real.dist_eq] using Metric.mem_closedBall.mp hyj
  have hi0_bound : |c i0 y - c i0 x| ≤ δ := by
    simpa [Real.dist_eq] using Metric.mem_closedBall.mp hyi0
  have hj_upper : c j y ≤ c j x + δ := by
    have h := abs_le.mp hj_bound
    linarith
  have hi0_lower : c i0 x - δ ≤ c i0 y := by
    have h := abs_le.mp hi0_bound
    linarith
  have hgap : c j x + δ < c i0 x - δ := by
    dsimp [δ]
    linarith
  have hj_lt_i0_y : c j y < c i0 y := by
    linarith
  have hi0_le_activeSup :
      c i0 y ≤ sA.sup' hsA' (fun i ↦ c i y) :=
    Finset.le_sup'_of_le (s := sA) (f := fun i ↦ c i y) hi0 le_rfl
  exact lt_of_lt_of_le hj_lt_i0_y hi0_le_activeSup

/-- Once an explicit selector `sA` captures exactly the active
indices at `x`, the finite maximum is realized by `sA` on a small closed ball around `x`. -/
private theorem pointwiseMax_eq_activeSup_on_closedBall
    [DecidableEq ι]
    {sA : Finset ι}
    (hsA : sA.Nonempty)
    (hsA_active : ∀ i, i ∈ sA ↔ i ∈ activeIndices s c x)
    (hC1 : ∀ i ∈ s, ContDiffAt ℝ 1 (c i) x) :
    ∃ ε > 0, ∀ y ∈ Metric.closedBall x ε,
      s.sup' hs (fun j ↦ c j y) = sA.sup' hsA (fun i ↦ c i y) := by
  let t : Finset ι := s.filter (fun j ↦ j ∉ sA)
  by_cases ht : t.Nonempty
  · have hInactiveData :
        ∀ j : ↑t, ∃ ε > 0, ∀ y ∈ Metric.closedBall x ε, c j y < sA.sup' hsA (fun i ↦ c i y) := by
      intro j
      have hj_mem_t : j.1 ∈ t := j.2
      have hj_data : j.1 ∈ s ∧ j.1 ∉ sA := Finset.mem_filter.mp hj_mem_t
      have hj_mem_s : j.1 ∈ s := hj_data.1
      have hj_not_mem_sA : j.1 ∉ sA := hj_data.2
      have hj_inactive : j.1 ∉ activeIndices s c x := by
        intro hjActive
        exact hj_not_mem_sA ((hsA_active j).2 hjActive)
      exact inactive_branch_lt_activeSup_on_closedBall
        (sA := sA) (j := j.1) (hsA := hsA) (hsA_active := hsA_active)
        (hC1 := hC1) (hj := hj_mem_s) (hjInactive := hj_inactive)
    choose ε hε hInactive using hInactiveData
    have ht_univ : (Finset.univ : Finset (↑t)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ht.to_subtype
    let δ : ℝ := Finset.univ.inf' ht_univ ε
    have hδ : 0 < δ := (Finset.lt_inf'_iff _).2 fun j _ ↦ hε j
    refine ⟨δ, hδ, ?_⟩
    intro y hy
    have hmax_le_active :
        s.sup' hs (fun j ↦ c j y) ≤ sA.sup' hsA (fun i ↦ c i y) := by
      refine Finset.sup'_le hs (fun j ↦ c j y) (fun j hj ↦ ?_)
      by_cases hj_mem_sA : j ∈ sA
      · exact Finset.le_sup'_of_le (s := sA) (f := fun i ↦ c i y) hj_mem_sA le_rfl
      · have hj_mem_t : j ∈ t := by
          simpa [t, Finset.mem_filter] using And.intro hj hj_mem_sA
        let j' : ↑t := ⟨j, hj_mem_t⟩
        have hyj : y ∈ Metric.closedBall x (ε j') := by
          exact Metric.closedBall_subset_closedBall (Finset.inf'_le _ (Finset.mem_univ j')) hy
        exact (hInactive j' y hyj).le
    have hactive_le_max :
        sA.sup' hsA (fun i ↦ c i y) ≤ s.sup' hs (fun j ↦ c j y) := by
      refine Finset.sup'_le hsA (fun i ↦ c i y) (fun i hi ↦ ?_)
      have hi_mem_s : i ∈ s := (hsA_active i).1 hi |>.1
      exact Finset.le_sup'_of_le (s := s) (f := fun j ↦ c j y) hi_mem_s le_rfl
    exact le_antisymm hmax_le_active hactive_le_max
  · have hsA_eq : sA = s := by
      ext j
      constructor
      · intro hj
        exact ((hsA_active j).1 hj).1
      · intro hj
        by_contra hj_not_mem_sA
        exact ht ⟨j, by simpa [t, Finset.mem_filter] using And.intro hj hj_not_mem_sA⟩
    refine ⟨1, zero_lt_one, ?_⟩
    intro y hy
    simp [hsA_eq]

/-- After rewriting the nearby finite maximum by an explicit
active selector, the fixed-base quotient is eventually bounded by the selector supremum of the
branch quotients. -/
private theorem pointwiseMax_constantBaseQuotient_eventually_le_active_selector_sup
    [DecidableEq ι]
    {sA : Finset ι}
    (hsA : sA.Nonempty)
    (hsA_active : ∀ i, i ∈ sA ↔ i ∈ activeIndices s c x)
    (hC1 : ∀ i ∈ s, ContDiffAt ℝ 1 (c i) x)
    (d : E) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ((s.sup' hs (fun j ↦ c j (x + t • d)) - s.sup' hs (fun j ↦ c j x)) / t : ℝ) ≤
        sA.sup' hsA (fun i ↦ ((c i (x + t • d) - c i x) / t : ℝ)) := by
  rcases pointwiseMax_eq_activeSup_on_closedBall
      (s := s) (hs := hs) (c := c) (x := x)
      (sA := sA) hsA hsA_active hC1 with ⟨ε, hε, hactive_eq⟩
  have hball :
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), x + t • d ∈ Metric.closedBall x ε := by
    have hsmul : ContinuousAt (fun t : ℝ ↦ t • d) (0 : ℝ) :=
      (continuous_id.smul continuous_const).continuousAt
    have hcont : ContinuousAt (fun t : ℝ ↦ x + t • d) (0 : ℝ) :=
      -- The source-faithful active-selector formula applies once the line segment stays in the
      -- closed ball where inactive branches remain dominated.
      continuous_const.continuousAt.add hsmul
    have hmem_pre :
        (fun t : ℝ ↦ x + t • d) ⁻¹'
            Metric.closedBall ((fun t : ℝ ↦ x + t • d) 0) ε ∈ nhds (0 : ℝ) :=
      hcont (Metric.closedBall_mem_nhds ((fun t : ℝ ↦ x + t • d) 0) hε)
    have hmem : {t : ℝ | x + t • d ∈ Metric.closedBall x ε} ∈ nhds (0 : ℝ) := by
      simpa [Set.preimage, zero_smul] using hmem_pre
    exact nhdsWithin_le_nhds hmem
  filter_upwards [self_mem_nhdsWithin, hball] with t ht hy
  have hnear_eq : s.sup' hs (fun j ↦ c j (x + t • d)) = sA.sup' hsA (fun i ↦ c i (x + t • d)) :=
    hactive_eq (x + t • d) hy
  have hbase_eq : s.sup' hs (fun j ↦ c j x) = sA.sup' hsA (fun i ↦ c i x) :=
    hactive_eq x (Metric.mem_closedBall_self hε.le)
  rcases Finset.exists_mem_eq_sup' hsA (fun i ↦ c i (x + t • d)) with ⟨i_t, hi_t, hi_t_eq⟩
  have hbase_ge : c i_t x ≤ sA.sup' hsA (fun i ↦ c i x) :=
    Finset.le_sup'_of_le (s := sA) (f := fun i ↦ c i x) hi_t le_rfl
  have hnum_le :
      sA.sup' hsA (fun i ↦ c i (x + t • d)) - sA.sup' hsA (fun i ↦ c i x) ≤
        c i_t (x + t • d) - c i_t x := by
    -- Choose the active branch attaining the nearby selector supremum and compare with the base
    -- selector supremum, which is at least the same branch evaluated at `x`.
    rw [hi_t_eq]
    linarith
  have hdiv_le :
      ((sA.sup' hsA (fun i ↦ c i (x + t • d)) - sA.sup' hsA (fun i ↦ c i x)) / t : ℝ) ≤
        ((c i_t (x + t • d) - c i_t x) / t : ℝ) := by
    -- Positive times preserve the inequality after dividing the fixed-base quotient by `t`.
    exact div_le_div_of_nonneg_right hnum_le ht.le
  calc
    ((s.sup' hs (fun j ↦ c j (x + t • d)) - s.sup' hs (fun j ↦ c j x)) / t : ℝ)
        = ((sA.sup' hsA (fun i ↦ c i (x + t • d)) - sA.sup' hsA (fun i ↦ c i x)) / t : ℝ) := by
            rw [hnear_eq, hbase_eq]
    _ ≤ ((c i_t (x + t • d) - c i_t x) / t : ℝ) := hdiv_le
    _ ≤ sA.sup' hsA (fun i ↦ ((c i (x + t • d) - c i x) / t : ℝ)) := by
          exact Finset.le_sup'_of_le
            (s := sA)
            (f := fun i ↦ ((c i (x + t • d) - c i x) / t : ℝ))
            hi_t le_rfl

/-- On the full Clarke pair filter, once the nearby finite
maximum is controlled by an explicit active selector `sA`, its quotient is bounded above by the
selector supremum of the branch quotients. -/
private theorem pointwiseMax_clarkeQuotient_eventually_le_active_selector_sup
    [DecidableEq ι]
    {sA : Finset ι}
    (hsA : sA.Nonempty)
    (hsA_active : ∀ i, i ∈ sA ↔ i ∈ activeIndices s c x)
    (hC1 : ∀ i ∈ s, ContDiffAt ℝ 1 (c i) x)
    (d : E) :
    ∀ᶠ p in nhdsWithin ((x : E), (0 : ℝ)) (clarkeDirectionalDerivWithinDomain Set.univ d),
      (((s.sup' hs (fun j ↦ c j (p.1 + p.2 • d)) - s.sup' hs (fun j ↦ c j p.1)) / p.2 : ℝ) ≤
        sA.sup' hsA (fun i ↦ ((c i (p.1 + p.2 • d) - c i p.1) / p.2 : ℝ))) := by
  rcases pointwiseMax_eq_activeSup_on_closedBall
      (s := s) (hs := hs) (c := c) (x := x)
      (sA := sA) hsA hsA_active hC1 with ⟨ε, hε, hactive_eq⟩
  have hmem :
      ∀ᶠ p in
          nhdsWithin ((x : E), (0 : ℝ)) (clarkeDirectionalDerivWithinDomain Set.univ d),
        p.1 ∈ Metric.closedBall x (ε / 2) ∧
          p.1 + p.2 • d ∈ Metric.closedBall x (ε / 2) := by
    -- Keep both endpoints inside the closed ball where the active-selector description holds.
    simpa using
      eventuallyMemClosedBallEndpoints_of_closedBallLipschitz x d
        (show 0 < ε / 2 by linarith)
  filter_upwards [self_mem_nhdsWithin, hmem] with p hp hp_mem
  have hp_pos : 0 < p.2 := (mem_clarkeDirectionalDerivWithinDomain.mp hp).2.1
  have hy :
      p.1 ∈ Metric.closedBall x ε :=
    Metric.closedBall_subset_closedBall (show ε / 2 ≤ ε by linarith) hp_mem.1
  have hstep :
      p.1 + p.2 • d ∈ Metric.closedBall x ε :=
    Metric.closedBall_subset_closedBall (show ε / 2 ≤ ε by linarith) hp_mem.2
  have htop :
      s.sup' hs (fun j ↦ c j (p.1 + p.2 • d)) =
        sA.sup' hsA (fun i ↦ c i (p.1 + p.2 • d)) :=
    hactive_eq _ hstep
  have hbase :
      s.sup' hs (fun j ↦ c j p.1) =
        sA.sup' hsA (fun i ↦ c i p.1) :=
    hactive_eq _ hy
  rcases Finset.exists_mem_eq_sup' hsA (fun i ↦ c i (p.1 + p.2 • d)) with ⟨i, hi, hi_eq⟩
  have hbase_ge : c i p.1 ≤ sA.sup' hsA (fun j ↦ c j p.1) :=
    Finset.le_sup'_of_le (s := sA) (f := fun j ↦ c j p.1) hi le_rfl
  have hnum_le :
      sA.sup' hsA (fun i ↦ c i (p.1 + p.2 • d)) - sA.sup' hsA (fun i ↦ c i p.1) ≤
        c i (p.1 + p.2 • d) - c i p.1 := by
    -- Choose the branch attaining the top selector value at the stepped point.
    rw [hi_eq]
    linarith
  have hdiv_le :
      ((sA.sup' hsA (fun i ↦ c i (p.1 + p.2 • d)) - sA.sup' hsA (fun i ↦ c i p.1)) / p.2 : ℝ) ≤
        ((c i (p.1 + p.2 • d) - c i p.1) / p.2 : ℝ) := by
    exact div_le_div_of_nonneg_right hnum_le hp_pos.le
  calc
    (((s.sup' hs (fun j ↦ c j (p.1 + p.2 • d)) - s.sup' hs (fun j ↦ c j p.1)) / p.2 : ℝ))
        = ((sA.sup' hsA (fun i ↦ c i (p.1 + p.2 • d)) - sA.sup' hsA (fun i ↦ c i p.1)) / p.2 :
            ℝ) := by
            rw [htop, hbase]
    _ ≤ ((c i (p.1 + p.2 • d) - c i p.1) / p.2 : ℝ) := hdiv_le
    _ ≤ sA.sup' hsA (fun j ↦ ((c j (p.1 + p.2 • d) - c j p.1) / p.2 : ℝ)) := by
          exact Finset.le_sup'_of_le
            (s := sA)
            (f := fun j ↦ ((c j (p.1 + p.2 • d) - c j p.1) / p.2 : ℝ))
            hi
            le_rfl

/-- The Clarke directional derivative of the finite maximum
is bounded by the support function of the active gradients at `x`. -/
private theorem clarkeDirectionalDerivReal_pointwiseMax_le_active_sup
    [DecidableEq ι]
    {sA : Finset ι}
    (hsA : sA.Nonempty)
    (hsA_active : ∀ i, i ∈ sA ↔ i ∈ activeIndices s c x)
    (hC1 : ∀ i ∈ s, ContDiffAt ℝ 1 (c i) x)
    (d : E) :
    clarkeDirectionalDerivReal (fun y ↦ s.sup' hs (fun j ↦ c j y)) x d ≤
      sA.sup' hsA (fun i ↦ (toDual ℝ E (gradient (c i) x)) d) := by
  let l : Filter (E × ℝ) :=
    nhdsWithin ((x : E), (0 : ℝ)) (clarkeDirectionalDerivWithinDomain Set.univ d)
  let qMax : E × ℝ → EReal :=
    fun p ↦
      ((((s.sup' hs (fun j ↦ c j (p.1 + p.2 • d))) - (s.sup' hs (fun j ↦ c j p.1))) / p.2 : ℝ) :
        EReal)
  let qSup : E × ℝ → EReal :=
    fun p ↦
      ((sA.sup' hsA (fun i ↦ ((c i (p.1 + p.2 • d) - c i p.1) / p.2 : ℝ)) : ℝ) : EReal)
  have hqMax_le :
      qMax ≤ᶠ[l] qSup := by
    -- The full pair quotient of the maximum is eventually dominated by the selector supremum.
    filter_upwards
      [pointwiseMax_clarkeQuotient_eventually_le_active_selector_sup
        (s := s) (hs := hs) (c := c) (x := x)
        (sA := sA) hsA hsA_active hC1 d] with p hp
    change
      ((((s.sup' hs (fun j ↦ c j (p.1 + p.2 • d))) - (s.sup' hs (fun j ↦ c j p.1))) / p.2 : ℝ) :
        EReal) ≤
        (((sA.sup' hsA (fun i ↦ ((c i (p.1 + p.2 • d) - c i p.1) / p.2 : ℝ)) : ℝ)) : EReal)
    exact_mod_cast hp
  have hbranch :
      ∀ i ∈ sA,
        Filter.Tendsto
          (fun p : E × ℝ ↦ ((c i (p.1 + p.2 • d) - c i p.1) / p.2 : ℝ))
          l
          (nhds ((toDual ℝ E (gradient (c i) x)) d)) := by
    intro i hi
    -- Each active branch is smooth, so its full pair quotient tends to the gradient pairing.
    simpa only [toDual_gradient] using
      ((hC1 i ((hsA_active i).1 hi).1).clarkeQuotient_tendsto_fderiv (d := d))
  have hqSup_tendsto :
      Filter.Tendsto
        (fun p : E × ℝ ↦ sA.sup' hsA (fun i ↦ ((c i (p.1 + p.2 • d) - c i p.1) / p.2 : ℝ)))
        l
        (nhds (sA.sup' hsA (fun i ↦ (toDual ℝ E (gradient (c i) x)) d))) := by
    -- The finite supremum preserves convergence along the common Clarke pair filter.
    exact Filter.Tendsto.finset_sup'_nhds_apply hsA hbranch
  have hqSup_tendstoE :
      Filter.Tendsto qSup l
        (nhds (((sA.sup' hsA (fun i ↦ (toDual ℝ E (gradient (c i) x)) d) : ℝ)) : EReal)) := by
    exact (EReal.tendsto_coe).2 hqSup_tendsto
  have hl_ne : l.NeBot := wholeSpaceClarkePairFilter_neBot x d
  have hqMax_limsup_le :
      Filter.limsup qMax l ≤
        (((sA.sup' hsA (fun i ↦ (toDual ℝ E (gradient (c i) x)) d) : ℝ)) : EReal) := by
    calc
      Filter.limsup qMax l ≤ Filter.limsup qSup l := Filter.limsup_le_limsup hqMax_le
      _ = (((sA.sup' hsA (fun i ↦ (toDual ℝ E (gradient (c i) x)) d) : ℝ)) : EReal) := by
          simpa [qSup] using @Filter.Tendsto.limsup_eq EReal (E × ℝ) _ _ _ l _ _ hl_ne hqSup_tendstoE
  have hlocal :
      LocallyLipschitzAt (fun y ↦ s.sup' hs (fun j ↦ c j y)) x :=
    locallyLipschitzAt_pointwiseMax_of_contDiffAt s hs c x hC1
  have hrealE :
      (((clarkeDirectionalDerivReal (fun y ↦ s.sup' hs (fun j ↦ c j y)) x d : ℝ)) : EReal) ≤
        (((sA.sup' hsA (fun i ↦ (toDual ℝ E (gradient (c i) x)) d) : ℝ)) : EReal) := by
    calc
      (((clarkeDirectionalDerivReal (fun y ↦ s.sup' hs (fun j ↦ c j y)) x d : ℝ)) : EReal)
          = (fun y ↦ s.sup' hs (fun j ↦ c j y))ᵒ(x; d) := by
            rw [coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt
              (fun y ↦ s.sup' hs (fun j ↦ c j y)) x d hlocal]
      _ = Filter.limsup qMax l := by
            simpa [qMax, l] using
              (clarkeDirectionalDeriv_eq_limsup (fun y ↦ s.sup' hs (fun j ↦ c j y)) x d)
      _ ≤ (((sA.sup' hsA (fun i ↦ (toDual ℝ E (gradient (c i) x)) d) : ℝ)) : EReal) :=
        hqMax_limsup_le
  exact_mod_cast hrealE

/-- Every active branch gradient is already a Clarke
generalized gradient of the finite pointwise maximum. -/
theorem active_gradient_mem_clarkeDifferential_pointwiseMax
    {i : ι}
    (hC1 : ∀ j ∈ s, ContDiffAt ℝ 1 (c j) x)
    (hi : i ∈ activeIndices s c x) :
    toDual ℝ E (gradient (c i) x) ∈
      clarkeDifferential (fun y ↦ s.sup' hs (fun j ↦ c j y)) x := by
  rw [mem_clarkeDifferential_iff]
  intro d
  change
    ((((toDual ℝ E (gradient (c i) x)) d : ℝ) : EReal) ≤
      (fun y ↦ s.sup' hs (fun j ↦ c j y))ᵒ(x; d))
  let qBranch : ℝ → EReal :=
    fun t ↦ (((c i (x + t • d) - c i x) / t : ℝ) : EReal)
  let qMax : ℝ → EReal :=
    fun t ↦
      ((((s.sup' hs (fun j ↦ c j (x + t • d))) - (s.sup' hs (fun j ↦ c j x))) / t : ℝ) : EReal)
  have hqBranch_tendsto :
      Filter.Tendsto qBranch (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (((toDual ℝ E (gradient (c i) x)) d : ℝ) : EReal)) := by
    apply (EReal.tendsto_coe).2
    simpa only [toDual_gradient] using
      ((hC1 i hi.1).constantBaseQuotient_tendsto_fderiv (d := d))
  have hqBranch_le :
      qBranch ≤ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)] qMax := by
    -- Active equality at the base point turns the pointwise branch domination into a quotient
    -- domination along the fixed-base path.
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have hbranch_le :
        c i (x + t • d) ≤ s.sup' hs (fun j ↦ c j (x + t • d)) :=
      Finset.le_sup'_of_le (s := s) (f := fun j ↦ c j (x + t • d)) hi.1 le_rfl
    have hnum_le :
        c i (x + t • d) - c i x ≤
          s.sup' hs (fun j ↦ c j (x + t • d)) - s.sup' hs (fun j ↦ c j x) := by
      rw [sup'_eq_of_mem_activeIndices (s := s) (hs := hs) (c := c) (x := x) hi]
      exact sub_le_sub_right hbranch_le _
    have hdiv_le :
        (c i (x + t • d) - c i x) / t ≤
          ((s.sup' hs (fun j ↦ c j (x + t • d))) - (s.sup' hs (fun j ↦ c j x))) / t := by
      exact div_le_div_of_nonneg_right hnum_le ht_pos.le
    change
      ((((c i (x + t • d) - c i x) / t : ℝ) : EReal) ≤
        ((((s.sup' hs (fun j ↦ c j (x + t • d))) - (s.sup' hs (fun j ↦ c j x))) / t : ℝ) :
          EReal))
    exact_mod_cast hdiv_le
  have hqBranch_limsup_le :
      Filter.limsup qBranch (nhdsWithin (0 : ℝ) (Set.Ioi 0)) ≤
        Filter.limsup qMax (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    exact Filter.limsup_le_limsup hqBranch_le
  have hqBranch_limsup_eq :
      Filter.limsup qBranch (nhdsWithin (0 : ℝ) (Set.Ioi 0)) =
        (((toDual ℝ E (gradient (c i) x)) d : ℝ) : EReal) := by
    simpa [qBranch] using hqBranch_tendsto.limsup_eq
  -- The branch limit is below the fixed-base max limsup, and that limsup is below the full
  -- Clarke directional derivative of the maximum.
  calc
    (((toDual ℝ E (gradient (c i) x)) d : ℝ) : EReal) =
        Filter.limsup qBranch (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
          symm
          exact hqBranch_limsup_eq
    _ ≤ Filter.limsup qMax (nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
      hqBranch_limsup_le
    _ ≤ (fun y ↦ s.sup' hs (fun j ↦ c j y))ᵒ(x; d) := by
      simpa [qMax] using
        constantBaseQuotient_limsup_le_clarkeDirectionalDeriv
          (f := fun y ↦ s.sup' hs (fun j ↦ c j y)) x d

/-- If `c i` is continuously differentiable at `x` for every
`i` in a nonempty finite family `s` and `f(x) = max_(i ∈ s) c i x`, then the Clarke
differential `∂ f(x)` is the convex hull of the active gradients `∇ c_i(x)` at the indices
attaining the maximum value. -/
theorem clarkeDifferential_pointwiseMax
    (hC1 : ∀ i ∈ s, ContDiffAt ℝ 1 (c i) x) :
    clarkeDifferential (fun y ↦ s.sup' hs (fun i ↦ c i y)) x =
      convexHull ℝ
        ((fun i ↦ toDual ℝ E (gradient (c i) x)) '' activeIndices s c x)
      := by
  classical
  let sA : Finset ι := s.filter (fun i ↦ i ∈ activeIndices s c x)
  have hsA : sA.Nonempty := by
    rcases activeIndices_nonempty (E := E) s hs c x with ⟨i, hi⟩
    exact ⟨i, by simpa [sA, Finset.mem_filter] using And.intro hi.1 hi⟩
  have hsA_active : ∀ i, i ∈ sA ↔ i ∈ activeIndices s c x := by
    intro i
    constructor
    · intro hi
      exact (Finset.mem_filter.mp hi).2
    · intro hi
      exact Finset.mem_filter.mpr ⟨hi.1, hi⟩
  have hlocal :
      LocallyLipschitzAt (fun y ↦ s.sup' hs (fun j ↦ c j y)) x :=
    locallyLipschitzAt_pointwiseMax_of_contDiffAt s hs c x hC1
  apply Set.Subset.antisymm
  · intro ξ hξ
    let activeGradients : Set (StrongDual ℝ E) :=
      ((fun i ↦ toDual ℝ E (gradient (c i) x)) '' activeIndices s c x)
    let S : Set (WeakDual ℝ E) := StrongDual.toWeakDual '' convexHull ℝ activeGradients
    have h_conv : Convex ℝ S := by
      -- Push the convex hull through the weak-dual embedding to reach the halfspace criterion.
      simpa [S, activeGradients] using
        (convex_convexHull ℝ activeGradients).linear_image
          ((StrongDual.toWeakDual : (StrongDual ℝ E) ≃ₗ[ℝ] (WeakDual ℝ E)).toLinearMap)
    have h_closed : IsClosed S := by
      -- The finite active-gradient hull is compact, hence its weak-dual image is closed.
      have hfinite : activeGradients.Finite :=
        finite_activeGradients (E := E) s c x
      have hcompact :
          IsCompact (convexHull ℝ activeGradients) :=
        hfinite.isCompact_convexHull (𝕜 := ℝ)
      simpa [S] using
        (hcompact.image NormedSpace.Dual.toWeakDual_continuous).isClosed
    have hξ_mem : StrongDual.toWeakDual ξ ∈ S := by
      rw [WeakDual.mem_closedConvex_iff_eval h_conv h_closed]
      intro d
      have hsupport :
          ξ d ≤ sA.sup' hsA (fun i ↦ (toDual ℝ E (gradient (c i) x)) d) := by
        have hξE : (((ξ d : ℝ)) : EReal) ≤ (fun y ↦ s.sup' hs (fun j ↦ c j y))ᵒ(x; d) :=
          (mem_clarkeDifferential_iff (fun y ↦ s.sup' hs (fun j ↦ c j y)) x ξ).1 hξ d
        have hsupE :
            (((ξ d : ℝ)) : EReal) ≤
              (((sA.sup' hsA (fun i ↦ (toDual ℝ E (gradient (c i) x)) d) : ℝ)) : EReal) := by
          calc
            (((ξ d : ℝ)) : EReal) ≤ (fun y ↦ s.sup' hs (fun j ↦ c j y))ᵒ(x; d) := hξE
            _ = (((clarkeDirectionalDerivReal (fun y ↦ s.sup' hs (fun j ↦ c j y)) x d : ℝ)) :
                  EReal) := by
                  symm
                  exact coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt
                    (fun y ↦ s.sup' hs (fun j ↦ c j y)) x d hlocal
            _ ≤ (((sA.sup' hsA (fun i ↦ (toDual ℝ E (gradient (c i) x)) d) : ℝ)) : EReal) := by
                  exact_mod_cast clarkeDirectionalDerivReal_pointwiseMax_le_active_sup
                    (s := s) (hs := hs) (c := c) (x := x)
                    (sA := sA) hsA hsA_active hC1 d
        exact_mod_cast hsupE
      rcases Finset.exists_mem_eq_sup' hsA
          (fun i ↦ (toDual ℝ E (gradient (c i) x)) d) with ⟨i, hi, hi_eq⟩
      refine ⟨StrongDual.toWeakDual (toDual ℝ E (gradient (c i) x)), ?_, ?_⟩
      · refine ⟨toDual ℝ E (gradient (c i) x), ?_, rfl⟩
        refine subset_convexHull ℝ activeGradients ?_
        exact ⟨i, (hsA_active i).1 hi, rfl⟩
      · change ξ d ≤ (toDual ℝ E (gradient (c i) x)) d
        have hsup_eq :
            sA.sup' hsA (fun j ↦ (toDual ℝ E (gradient (c j) x)) d) =
              (toDual ℝ E (gradient (c i) x)) d := by
          simpa using hi_eq
        rw [← hsup_eq]
        exact hsupport
    rcases hξ_mem with ⟨η, hη, hηeq⟩
    exact (StrongDual.toWeakDual_inj _ _).1 hηeq ▸ hη
  · -- Every active gradient belongs to the Clarke differential, and convexity closes the hull.
    refine convexHull_min ?_ ?_
    · rintro _ ⟨i, hi, rfl⟩
      exact active_gradient_mem_clarkeDifferential_pointwiseMax
        (s := s) (hs := hs) (c := c) (x := x) hC1 hi
    · exact
        convex_clarkeDifferential_of_locallyLipschitzAt
          (fun y ↦ s.sup' hs (fun j ↦ c j y)) x hlocal

end
