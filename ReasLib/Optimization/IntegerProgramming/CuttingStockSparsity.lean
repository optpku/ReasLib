/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.CuttingStockOptimality
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Sparse optimal cutting-stock assignments

When each item width is positive and fits on a roll, some roll-count
minimizer uses at most `∑ i, log₂ (b i + 1)` distinct patterns, where
`b i` is the demand for item `i`. Among exact-demand optima, choose one
with minimum support. Equal production vectors from distinct subsets of
the active patterns would permit an exchange reducing that support.
Counting the possible production vectors gives the logarithmic bound.
-/

public section

noncomputable section

open scoped BigOperators

namespace CuttingStock

variable {m : ℕ}

/-- The coordinatewise subset-sum map on active patterns. -/
private def subsetSum
    {w : Fin m → ℕ} {W : ℕ}
    (U : Finset (patterns W w)) : Fin m → ℕ :=
  fun i ↦ U.sum (fun s ↦ s.1 i)

/-- Every subset of the active support contributes at most the exact
demand in each coordinate. -/
private lemma subsetSum_le_of_exactDemand
    {w : Fin m → ℕ} {W : ℕ}
    {b : Fin m → ℕ} {x : Assignment W w}
    (hx : ExactDemand b x)
    {U : Finset (patterns W w)}
    (hU : U ⊆ x.support) (i : Fin m) :
    subsetSum U i ≤ b i := by
  -- First compare each selected pattern with the same pattern weighted by its positive
  -- multiplicity, then enlarge the finite sum from `U` to the full support.
  calc
    subsetSum U i = U.sum (fun s : patterns W w ↦ s.1 i) := rfl
    _ ≤ U.sum (fun s : patterns W w ↦ s.1 i * x s) := by
      refine Finset.sum_le_sum ?_
      intro s hs
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hU hs)))
    _ ≤ x.support.sum (fun s : patterns W w ↦ s.1 i * x s) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hU ?_
      intro s hs_support hs_not_mem
      exact Nat.zero_le _
    _ = b i := ExactDemand.coordinateSum_eq hx i

/-- Collision-free subset sums on the active support force the support
cardinality bound from the Eisenbrand-Shmonin counting argument. -/
private lemma card_support_le_log_of_injOn
    {w : Fin m → ℕ} {W : ℕ}
    {b : Fin m → ℕ} {x : Assignment W w}
    (hx : ExactDemand b x)
    (hinj :
      Set.InjOn
        (fun U : Finset (patterns W w) ↦ subsetSum U)
        (x.support.powerset : Set (Finset (patterns W w)))) :
    (x.support.card : ℝ) ≤
      ∑ i, Real.logb 2 ((b i : ℝ) + 1) := by
  classical
  let subsetSumFin :
      {U // U ∈ x.support.powerset} → ∀ i, Fin (b i + 1) :=
    fun U i ↦
      ⟨subsetSum U.1 i,
        Nat.lt_succ_of_le
          (subsetSum_le_of_exactDemand hx (Finset.mem_powerset.mp U.2) i)⟩
  have hsubsetSumFin_injective : Function.Injective subsetSumFin := by
    intro U V hUV
    apply Subtype.ext
    -- Equality in the finite codomain recovers equality of the underlying subset-sum vectors.
    apply hinj U.2 V.2
    funext i
    exact congrArg Fin.val (congrArg (fun f ↦ f i) hUV)
  have hsubset_card := Fintype.card_le_of_injective subsetSumFin hsubsetSumFin_injective
  have hpow_nat : 2 ^ x.support.card ≤ ∏ i : Fin m, (b i + 1) := by
    simpa only [Fintype.card_coe, Finset.card_powerset, Fintype.card_pi, Fintype.card_fin]
      using hsubset_card
  have hpow_real : (((2 ^ x.support.card : ℕ) : ℝ)) ≤ ∏ i : Fin m, ((b i : ℝ) + 1) := by
    exact_mod_cast hpow_nat
  have hlog_le :
      Real.logb 2 (((2 ^ x.support.card : ℕ) : ℝ)) ≤
        Real.logb 2 (∏ i : Fin m, ((b i : ℝ) + 1)) := by
    -- Apply monotonicity of `logb 2` on positive reals to the counted cardinality inequality.
    exact Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num) (by positivity) hpow_real
  have hlog_prod :
      Real.logb 2 (∏ i : Fin m, ((b i : ℝ) + 1)) =
        ∑ i, Real.logb 2 ((b i : ℝ) + 1) := by
    -- Convert the logarithm of the product bound into a sum of coordinatewise logarithms.
    exact Real.logb_prod (b := 2)
      (s := Finset.univ)
      (f := fun i : Fin m ↦ (b i : ℝ) + 1)
      (fun i _ ↦ by positivity)
  -- Rewrite the left logarithm as `logb 2 (2 ^ |support|) = |support|` and finish.
  calc
    (x.support.card : ℝ) = Real.logb 2 (((2 ^ x.support.card : ℕ) : ℝ)) := by
      rw [show (((2 ^ x.support.card : ℕ) : ℝ)) = (2 : ℝ) ^ x.support.card by norm_num]
      rw [Real.logb_pow]
      norm_num
    _ ≤ Real.logb 2 (∏ i : Fin m, ((b i : ℝ) + 1)) := hlog_le
    _ = ∑ i, Real.logb 2 ((b i : ℝ) + 1) := hlog_prod

/-- Among exact optimal usages, one can minimize support cardinality. -/
lemma exists_exact_optimal_assignment_minimizing_support
    (w : Fin m → ℕ) (W : ℕ) (b : Fin m → ℕ)
    (hw_le : ∀ i, w i ≤ W) :
    ∃ x : Assignment W w,
      IsOptimal b x ∧
        ExactDemand b x ∧
          ∀ y : Assignment W w,
            IsOptimal b y → ExactDemand b y → x.support.card ≤ y.support.card := by
  classical
  let P : ℕ → Prop := fun t ↦
    ∃ x : Assignment W w, IsOptimal b x ∧ ExactDemand b x ∧ x.support.card = t
  have hP : ∃ t, P t := by
    -- Exact optimal usages are nonempty by the delivery-mass minimization argument.
    obtain ⟨x, hxOptimal, hxExact⟩ := exists_exact_optimal_assignment w W b hw_le
    exact ⟨x.support.card, x, hxOptimal, hxExact, rfl⟩
  rcases Nat.find_spec hP with ⟨x, hxOptimal, hxExact, hxCard⟩
  refine ⟨x, hxOptimal, hxExact, ?_⟩
  intro y hyOptimal hyExact
  have hmin : Nat.find hP ≤ y.support.card := by
    exact Nat.find_min' hP ⟨y, hyOptimal, hyExact, rfl⟩
  simpa [hxCard] using hmin

/-- If every pattern in `U` appears at least `ξ` times in `x`, then the
constant subusage on `U` is bounded by `x`. -/
private lemma constantIndicator_le
    {w : Fin m → ℕ} {W : ℕ}
    (x : Assignment W w)
    {U : Finset (patterns W w)} {ξ : ℕ}
    (hξ : ∀ s ∈ U, ξ ≤ x s) :
    Finsupp.indicator U (fun _ _ ↦ ξ) ≤ x := by
  classical
  -- Evaluate the supported correction pointwise and split on membership in `U`.
  intro s
  by_cases hsU : s ∈ U
  · simpa [Finsupp.indicator_apply, hsU] using hξ s hsU
  · simp [Finsupp.indicator_apply, hsU]

/-- Additive statistics on the constant subusage reduce to a finite sum
over the supporting family. -/
private lemma sum_constantIndicator
    {w : Fin m → ℕ} {W : ℕ}
    (U : Finset (patterns W w)) (ξ : ℕ)
    (g : patterns W w → ℕ → ℕ)
    (hg0 : ∀ s, g s 0 = 0)
    (hadd : ∀ s a₁ a₂, g s (a₁ + a₂) = g s a₁ + g s a₂) :
    (Finsupp.indicator U (fun _ _ ↦ ξ)).sum g = U.sum (fun s ↦ g s ξ) := by
  rw [Finsupp.indicator_eq_sum_single, ← Finsupp.sum_finsetSum_index hg0 hadd]
  exact Finset.sum_congr rfl fun s _ ↦ Finsupp.sum_single_index (hg0 s)

/-- The coordinate-delivery statistic of a constant subusage is the
common multiplicity times the subset-sum vector. -/
private lemma constantIndicator_coordinateSum
    {w : Fin m → ℕ} {W : ℕ}
    (U : Finset (patterns W w)) (ξ : ℕ) (i : Fin m) :
    (Finsupp.indicator U (fun _ _ ↦ ξ)).sum (fun s n ↦ s.1 i * n) = ξ * subsetSum U i := by
  -- Collapse the constant subusage to a plain finite sum and factor out the common multiplicity.
  rw [sum_constantIndicator]
  · simp [subsetSum, Finset.mul_sum, Nat.mul_comm]
  · intro s
    simp
  · intro s a₁ a₂
    exact Nat.left_distrib _ _ _

/-- Assigning multiplicity `ξ` to each pattern of `U` uses `U.card * ξ` rolls. -/
private lemma constantIndicator_objectiveSum
    {w : Fin m → ℕ} {W : ℕ}
    (U : Finset (patterns W w)) (ξ : ℕ) :
    (Finsupp.indicator U (fun _ _ ↦ ξ)).sum (fun _ n ↦ n) = U.card * ξ := by
  -- A constant subusage contributes the same multiplicity `ξ` at each point of `U`.
  rw [sum_constantIndicator]
  · simp
  · intro s
    rfl
  · intro s a₁ a₂
    rfl

/-- Replacing a bounded subusage `δ₁ ≤ x` by another subusage `δ₂`
with the same additive statistic preserves the total statistic of `x`. -/
private lemma exchange_sum_eq_of_le
    {w : Fin m → ℕ} {W : ℕ}
    (x δ₁ δ₂ : Assignment W w)
    (hδ₁ : δ₁ ≤ x)
    (g : patterns W w → ℕ → ℕ)
    (hg0 : ∀ s, g s 0 = 0)
    (hadd : ∀ s a₁ a₂, g s (a₁ + a₂) = g s a₁ + g s a₂)
    (hstat : δ₁.sum g = δ₂.sum g) :
    (x - δ₁ + δ₂).sum g = x.sum g := by
  -- Expand both totals across the same base usage `x - δ₁`.
  calc
    (x - δ₁ + δ₂).sum g = (x - δ₁).sum g + δ₂.sum g := by
      rw [Finsupp.sum_add_index' hg0 hadd]
    _ = (x - δ₁).sum g + δ₁.sum g := by rw [hstat]
    _ = (x - δ₁ + δ₁).sum g := by
      rw [Finsupp.sum_add_index' hg0 hadd]
    _ = x.sum g := by rw [tsub_add_cancel_of_le hδ₁]

/-- Replacing a bounded subusage `δ₁ ≤ x` by another subusage `δ₂`
whose additive statistic is smaller cannot increase the total statistic of `x`. -/
private lemma exchange_sum_le_of_le
    {w : Fin m → ℕ} {W : ℕ}
    (x δ₁ δ₂ : Assignment W w)
    (hδ₁ : δ₁ ≤ x)
    (g : patterns W w → ℕ → ℕ)
    (hg0 : ∀ s, g s 0 = 0)
    (hadd : ∀ s a₁ a₂, g s (a₁ + a₂) = g s a₁ + g s a₂)
    (hstat : δ₂.sum g ≤ δ₁.sum g) :
    (x - δ₁ + δ₂).sum g ≤ x.sum g := by
  -- Compare both totals after expanding along the same base usage `x - δ₁`.
  calc
    (x - δ₁ + δ₂).sum g = (x - δ₁).sum g + δ₂.sum g := by
      rw [Finsupp.sum_add_index' hg0 hadd]
    _ ≤ (x - δ₁).sum g + δ₁.sum g := by
      exact Nat.add_le_add_left hstat _
    _ = (x - δ₁ + δ₁).sum g := by
      rw [Finsupp.sum_add_index' hg0 hadd]
    _ = x.sum g := by rw [tsub_add_cancel_of_le hδ₁]

/-- Evaluating an exchanged usage is pointwise subtraction followed by
addition. -/
private lemma exchange_apply
    {w : Fin m → ℕ} {W : ℕ}
    (x δ₁ δ₂ : Assignment W w)
    (t : patterns W w) :
    (x - δ₁ + δ₂) t = (x t - δ₁ t) + δ₂ t := by
  rw [Finsupp.add_apply, Finsupp.tsub_apply]

/-- If the exchanged-out multiplicity equals the original multiplicity and
the exchanged-in multiplicity vanishes at `t`, then the exchanged usage also vanishes at `t`. -/
private lemma exchange_apply_eq_zero_of_cancel
    {w : Fin m → ℕ} {W : ℕ}
    (x δ₁ δ₂ : Assignment W w)
    (t : patterns W w)
    (hδ₁ : δ₁ t = x t)
    (hδ₂ : δ₂ t = 0) :
    (x - δ₁ + δ₂) t = 0 := by
  rw [exchange_apply, hδ₁, tsub_self, hδ₂]

/-- If all three usage vectors vanish at `t`, then the exchanged usage
also vanishes at `t`. -/
private lemma exchange_apply_eq_zero_of_zero
    {w : Fin m → ℕ} {W : ℕ}
    (x δ₁ δ₂ : Assignment W w)
    (t : patterns W w)
    (hx : x t = 0)
    (hδ₁ : δ₁ t = 0)
    (hδ₂ : δ₂ t = 0) :
    (x - δ₁ + δ₂) t = 0 := by
  rw [exchange_apply, hx, hδ₁, hδ₂]

/-- Equal support subset sums remain equal after disjointizing by
set-theoretic difference. -/
private lemma subsetSum_sdiff_eq_of_eq
    {w : Fin m → ℕ} {W : ℕ}
    {U V : Finset (patterns W w)}
    (hEq : subsetSum U = subsetSum V) :
    subsetSum (U \ V) = subsetSum (V \ U) := by
  -- Separate both subset sums into their disjoint part plus the common intersection.
  funext i
  have hUi :
      subsetSum U i =
        subsetSum (U \ V) i + subsetSum (U ∩ V) i := by
    simpa [subsetSum] using
      (Finset.sum_sdiff (s₁ := U ∩ V) (s₂ := U) (f := fun s ↦ s.1 i) (Finset.inter_subset_left : U ∩ V ⊆ U)).symm
  have hVi :
      subsetSum V i =
        subsetSum (V \ U) i + subsetSum (U ∩ V) i := by
    simpa [subsetSum, Finset.inter_comm] using
      (Finset.sum_sdiff (s₁ := V ∩ U) (s₂ := V) (f := fun s ↦ s.1 i) (Finset.inter_subset_left : V ∩ U ⊆ V)).symm
  have hEqi : subsetSum U i = subsetSum V i := congrArg (fun f ↦ f i) hEq
  have hcancel :
      subsetSum (U \ V) i + subsetSum (U ∩ V) i =
        subsetSum (V \ U) i + subsetSum (U ∩ V) i := by
    rw [← hUi, ← hVi, hEqi]
  exact Nat.add_right_cancel hcancel

/-- A disjoint support-subset collision on an exact optimal usage can be
exchanged to produce another exact optimal usage with strictly smaller support. -/
private lemma exists_smaller_support_of_disjoint_collision
    {w : Fin m → ℕ} {W : ℕ} {b : Fin m → ℕ}
    {x : Assignment W w}
    (hxOptimal : IsOptimal b x) (hxExact : ExactDemand b x)
    {U V : Finset (patterns W w)}
    (hU : U ⊆ x.support) (hV : V ⊆ x.support)
    (hDisj : Disjoint U V) (hUne : U.Nonempty)
    (hEq : subsetSum U = subsetSum V)
    (hCard : V.card ≤ U.card) :
    ∃ y : Assignment W w,
      IsOptimal b y ∧ ExactDemand b y ∧ y.support.card < x.support.card := by
  classical
  let ξ : ℕ := (U.image x).min' (by
    rcases hUne with ⟨s, hs⟩
    exact ⟨x s, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩)
  let δU : Assignment W w := Finsupp.indicator U (fun _ _ ↦ ξ)
  let δV : Assignment W w := Finsupp.indicator V (fun _ _ ↦ ξ)
  let y : Assignment W w := x - δU + δV
  have hξ_le : ∀ s ∈ U, ξ ≤ x s := by
    intro s hs
    -- The chosen multiplicity `ξ` is the minimum value of `x` on `U`.
    have hsImage : x s ∈ U.image x := Finset.mem_image.mpr ⟨s, hs, rfl⟩
    simpa [ξ] using Finset.min'_le (U.image x) (x s) hsImage
  have hs0_image : ξ ∈ U.image x := by
    -- The minimum value is attained on the finite image `U.image x`.
    simpa [ξ] using
      Finset.min'_mem
        (U.image x)
        (by
          rcases hUne with ⟨s, hs⟩
          exact ⟨x s, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩)
  obtain ⟨s0, hs0U, hs0ξ⟩ := Finset.mem_image.mp hs0_image
  have hs0Support : s0 ∈ x.support := hU hs0U
  have hδU_le : δU ≤ x := by
    -- Every pattern in `U` appears at least `ξ` times in `x`.
    exact constantIndicator_le x hξ_le
  have hyCoordinateSum :
      ∀ i, y.sum (fun s n ↦ s.1 i * n) = x.sum (fun s n ↦ s.1 i * n) := by
    intro i
    have hstat :
        δU.sum (fun s n ↦ s.1 i * n) = δV.sum (fun s n ↦ s.1 i * n) := by
      -- The exchanged subusages deliver the same coordinate totals by the subset-sum collision.
      have hEqi : subsetSum U i = subsetSum V i := congrArg (fun f ↦ f i) hEq
      dsimp only [δU, δV]
      rw [constantIndicator_coordinateSum, constantIndicator_coordinateSum, hEqi]
    simpa [y] using
      exchange_sum_eq_of_le
        x
        δU
        δV
        hδU_le
        (fun s n ↦ s.1 i * n)
        (by
          intro s
          simp)
        (by
          intro s a₁ a₂
          exact Nat.left_distrib _ _ _)
        hstat
  have hyExact : ExactDemand b y := by
    intro i
    -- Convert the preserved subtype-support coordinate sums back to `ExactDemand`.
    calc
      y.patternCount.sum (fun s n ↦ s i * n) =
          y.activePatterns.sum (fun s ↦ s i * y.patternCount s) :=
        Assignment.patternCount_sum_eq_activePatterns_sum y i
      _ = y.sum (fun s n ↦ s.1 i * n) :=
        (Assignment.coordinateSum_eq_activePatterns_sum y i).symm
      _ = x.sum (fun s n ↦ s.1 i * n) := hyCoordinateSum i
      _ = b i := ExactDemand.coordinateSum_eq hxExact i
  have hyObjectiveLe : objective y ≤ objective x := by
    -- The larger support side loses `ξ` copies while the smaller side gains `ξ` copies.
    have hsum_le : y.sum (fun _ n ↦ n) ≤ x.sum (fun _ n ↦ n) := by
      have hstat :
          δV.sum (fun _ n ↦ n) ≤ δU.sum (fun _ n ↦ n) := by
        dsimp only [δU, δV]
        rw [constantIndicator_objectiveSum, constantIndicator_objectiveSum]
        exact Nat.mul_le_mul_right ξ hCard
      simpa [y] using
        exchange_sum_le_of_le
          x
          δU
          δV
          hδU_le
          (fun _ n ↦ n)
          (by
            intro s
            rfl)
          (by
            intro s a₁ a₂
            rfl)
          hstat
    calc
      objective y = y.sum (fun _ n ↦ n) := objective_eq_sum y
      _ ≤ x.sum (fun _ n ↦ n) := hsum_le
      _ = objective x := (objective_eq_sum x).symm
  have hs0_not_mem_V : s0 ∉ V := by
    -- The collision families are disjoint, so the minimizing pattern is removed but not re-added.
    intro hs0V
    exact (Finset.disjoint_left.mp hDisj hs0U hs0V).elim
  have hy_s0_zero : y s0 = 0 := by
    -- At `s0` the exchange subtracts exactly `ξ = x s0` and adds nothing back.
    have hδUs0 : δU s0 = ξ := by
      simp [δU, Finsupp.indicator_apply, hs0U]
    have hδVs0 : δV s0 = 0 := by
      simp [δV, Finsupp.indicator_apply, hs0_not_mem_V]
    have hδUs0' : δU s0 = x s0 := by
      simpa [hs0ξ] using hδUs0
    simpa [y] using
      exchange_apply_eq_zero_of_cancel x δU δV s0 hδUs0' hδVs0
  have hySupportSubset : y.support ⊆ x.support.erase s0 := by
    intro t ht
    have hyt_ne : y t ≠ 0 := Finsupp.mem_support_iff.mp ht
    have ht_mem_x : t ∈ x.support := by
      -- Outside `x.support`, both exchanged subusages also vanish, so `y` vanishes too.
      by_contra htx
      have hxt_zero : x t = 0 := by
        by_contra hxt_ne
        exact htx (Finsupp.mem_support_iff.mpr hxt_ne)
      have ht_not_mem_U : t ∉ U := by
        intro htU
        exact htx (hU htU)
      have ht_not_mem_V : t ∉ V := by
        intro htV
        exact htx (hV htV)
      have hδUt_zero : δU t = 0 := by
        simp [δU, Finsupp.indicator_apply, ht_not_mem_U]
      have hδVt_zero : δV t = 0 := by
        simp [δV, Finsupp.indicator_apply, ht_not_mem_V]
      have hyt_zero : y t = 0 := by
        simpa [y] using
          exchange_apply_eq_zero_of_zero x δU δV t hxt_zero hδUt_zero hδVt_zero
      exact hyt_ne hyt_zero
    have ht_ne_s0 : t ≠ s0 := by
      intro hts0
      exact hyt_ne (hts0 ▸ hy_s0_zero)
    exact Finset.mem_erase.mpr ⟨ht_ne_s0, ht_mem_x⟩
  have hySupportLt : y.support.card < x.support.card := by
    -- The exchanged usage is supported on a proper subset of `x.support`.
    have hySubset : y.support ⊆ x.support := by
      intro t ht
      exact (Finset.mem_erase.mp (hySupportSubset ht)).2
    have hs0_not_mem_y : s0 ∉ y.support := by
      simp [Finsupp.mem_support_iff, hy_s0_zero]
    have hySSubset : y.support ⊂ x.support := by
      exact (Finset.ssubset_iff_of_subset hySubset).2 ⟨s0, hs0Support, hs0_not_mem_y⟩
    exact Finset.card_lt_card hySSubset
  refine ⟨y, ?_, hyExact, hySupportLt⟩
  apply (isOptimal_iff b y).2
  constructor
  · exact hyExact.feasible
  · intro z hz
    -- Optimality is preserved because the exchange does not increase the objective.
    exact le_trans hyObjectiveLe (((isOptimal_iff b x).1 hxOptimal).2 z hz)

/-- An exact optimal usage with minimal support has injective support
subset sums on its powerset. -/
private lemma subsetSum_injOn_of_minimal_support
    {w : Fin m → ℕ} {W : ℕ} {b : Fin m → ℕ}
    {x : Assignment W w}
    (hxOptimal : IsOptimal b x) (hxExact : ExactDemand b x)
    (hxMinSupport :
      ∀ y : Assignment W w,
        IsOptimal b y → ExactDemand b y → x.support.card ≤ y.support.card) :
    Set.InjOn
      (fun U : Finset (patterns W w) ↦ subsetSum U)
      (x.support.powerset : Set (Finset (patterns W w))) := by
  classical
  intro U hUmem V hVmem hEq
  by_contra hne
  have hUsub : U ⊆ x.support := Finset.mem_powerset.mp hUmem
  have hVsub : V ⊆ x.support := Finset.mem_powerset.mp hVmem
  have hsdiffEq : subsetSum (U \ V) = subsetSum (V \ U) :=
    subsetSum_sdiff_eq_of_eq hEq
  have hdiff_nonempty : (U \ V).Nonempty ∨ (V \ U).Nonempty := by
    -- Distinct subsets must differ on at least one side after disjointization.
    by_cases hUV : U \ V = ∅
    · by_cases hVU : V \ U = ∅
      · have hUeqV : U = V := by
          exact Finset.Subset.antisymm
            (Finset.sdiff_eq_empty_iff_subset.mp hUV)
            (Finset.sdiff_eq_empty_iff_subset.mp hVU)
        exact (hne hUeqV).elim
      · exact Or.inr (Finset.nonempty_iff_ne_empty.mpr hVU)
    · exact Or.inl (Finset.nonempty_iff_ne_empty.mpr hUV)
  have hDisj : Disjoint (U \ V) (V \ U) := by
    -- The set differences are disjoint by construction.
    refine Finset.disjoint_left.mpr ?_
    intro s hsUV hsVU
    exact (Finset.mem_sdiff.mp hsUV).2 (Finset.mem_sdiff.mp hsVU).1
  have hUdiff : U \ V ⊆ x.support := by
    intro s hs
    exact hUsub (Finset.mem_sdiff.mp hs).1
  have hVdiff : V \ U ⊆ x.support := by
    intro s hs
    exact hVsub (Finset.mem_sdiff.mp hs).1
  cases Nat.le_total ((U \ V).card) ((V \ U).card) with
  | inl hCard =>
      have hVdiff_nonempty : (V \ U).Nonempty := by
        -- The larger disjointized side cannot be empty unless both are empty.
        by_contra hEmpty
        rcases hdiff_nonempty with hUne | hVne
        · have hUpos : 0 < (U \ V).card := Finset.card_pos.mpr hUne
          have hVzero : (V \ U).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hEmpty)
          rw [hVzero] at hCard
          exact (Nat.not_lt_of_ge hCard) hUpos
        · exact hEmpty hVne
      obtain ⟨y, hyOptimal, hyExact, hyLt⟩ :=
        exists_smaller_support_of_disjoint_collision
          hxOptimal
          hxExact
          hVdiff
          hUdiff
          hDisj.symm
          hVdiff_nonempty
          hsdiffEq.symm
          hCard
      exact (Nat.not_lt_of_ge (hxMinSupport y hyOptimal hyExact)) hyLt
  | inr hCard =>
      have hUdiff_nonempty : (U \ V).Nonempty := by
        -- Symmetrically, the larger first side cannot be empty unless both sides are empty.
        by_contra hEmpty
        rcases hdiff_nonempty with hUne | hVne
        · exact hEmpty hUne
        · have hVpos : 0 < (V \ U).card := Finset.card_pos.mpr hVne
          have hUzero : (U \ V).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hEmpty)
          rw [hUzero] at hCard
          exact (Nat.not_lt_of_ge hCard) hVpos
      obtain ⟨y, hyOptimal, hyExact, hyLt⟩ :=
        exists_smaller_support_of_disjoint_collision
          hxOptimal
          hxExact
          hUdiff
          hVdiff
          hDisj
          hUdiff_nonempty
          hsdiffEq
          hCard
      exact (Nat.not_lt_of_ge (hxMinSupport y hyOptimal hyExact)) hyLt

/-- If each item width is positive and at most the roll width, a roll-count-minimizing
cutting-stock assignment uses at most `∑ i, Real.logb 2 ((b i : ℝ) + 1)` distinct patterns. -/
theorem exists_optimal_assignment_card_activePatterns_le_log
    (w : Fin m → ℕ) (W : ℕ) (b : Fin m → ℕ)
    (_hw_pos : ∀ i, 0 < w i)
    (hw_le : ∀ i, w i ≤ W) :
    ∃ x : Assignment W w,
      IsOptimal b x ∧
        (x.activePatterns.card : ℝ) ≤
          ∑ i, Real.logb 2 ((b i : ℝ) + 1) := by
  obtain ⟨x, hxOptimal, hxExact, hxMinSupport⟩ :=
    exists_exact_optimal_assignment_minimizing_support w W b hw_le
  refine ⟨x, hxOptimal, ?_⟩
  have hinj :
      Set.InjOn
        (fun U : Finset (patterns W w) ↦ subsetSum U)
        (x.support.powerset : Set (Finset (patterns W w))) :=
    subsetSum_injOn_of_minimal_support hxOptimal hxExact hxMinSupport
  have hsupport :
      (x.support.card : ℝ) ≤ ∑ i, Real.logb 2 ((b i : ℝ) + 1) :=
    card_support_le_log_of_injOn hxExact hinj
  -- Rewrite the support-cardinality bound into the active raw-pattern count.
  simpa [Assignment.card_activePatterns] using hsupport

end CuttingStock
