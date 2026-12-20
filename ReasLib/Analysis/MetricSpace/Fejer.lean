/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.MetricSpace.DistanceToSets
public import ReasLib.Analysis.MetricSpace.Sequence
import ReasLib.Topology.MetricSpace.InfDist
public import ReasLib.Topology.Sequences

public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Fejér monotone sequences

A sequence is Fejér monotone with respect to a set when its distance
to each point of the set is nonincreasing. A nonempty target set gives
boundedness of the sequence and convergence of its distance to the set.
The distance between a term and any later term is at most twice the
earlier term's distance to the set.

In a complete pseudometric space with a nonempty closed target,
convergence to a point of the target, existence of a subsequential limit
in the target, and a zero lower limit of the distances to the target are
equivalent. A uniform contraction factor for those distances gives a
geometric error bound.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces* (2017), Chapter 5.
-/

@[expose] public section

universe u

section

variable {α : Type u} [PseudoMetricSpace α]

/-- A sequence `x` is Fejér monotone with respect to `S` if, for every `y ∈ S`, the distance
from `x (k + 1)` to `y` is at most the distance from `x k` to `y` for every natural index `k`. -/
def IsFejerMonotoneWithRespectTo (x : ℕ → α) (S : Set α) : Prop :=
  ∀ y ∈ S, ∀ k : ℕ, dist (x (k + 1)) y ≤ dist (x k) y

/-- If `x` is Fejér monotone with respect to `S`, then at each `c ∈ S` and natural index `n`,
the distance from `x (n + 1)` to `c` is at most the distance from `x n` to `c`. -/
theorem IsFejerMonotoneWithRespectTo.step {x : ℕ → α} {S : Set α}
    (h : IsFejerMonotoneWithRespectTo x S) (c : α) (hc : c ∈ S) (n : ℕ) :
    dist (x (n + 1)) c ≤ dist (x n) c :=
  h c hc n

/-- The Fejér monotonicity condition is equivalent to saying that, for each `y ∈ S`, the distance
profile `k ↦ dist (x k) y` is antitone. -/
theorem isFejerMonotoneWithRespectTo_iff_antitone_dist
    (x : ℕ → α) (S : Set α) :
    IsFejerMonotoneWithRespectTo x S ↔
      ∀ y ∈ S, Antitone (fun k ↦ dist (x k) y) := by
  constructor
  · intro hFejer y hyS
    -- For a fixed point `y ∈ S`, the one-step inequality makes the distance profile
    -- nonincreasing along successors, so mathlib upgrades it to an antitone sequence on `ℕ`.
    refine antitone_nat_of_succ_le ?_
    intro k
    exact hFejer y hyS k
  · intro hAntitone y hyS k
    -- Evaluating antitonicity at the successor relation recovers the displayed Fejér inequality.
    exact hAntitone y hyS (Nat.le_succ k)

/-- A Fejér-monotone sequence with at least one sequential cluster point converges to one
of its sequential cluster points if all its sequential cluster points belong to the reference
set. -/
theorem tendsto_to_limitPoint_of_isFejerMonotoneWithRespectTo
    {x : ℕ → α} {S : Set α}
    (hFejer : ∀ y ∈ S, ∀ k : ℕ, dist (x (k + 1)) y ≤ dist (x k) y)
    (hlimitPoints_subset : {y : α | MapClusterPt y Filter.atTop x} ⊆ S)
    (hlimitPoint : ∃ y : α, MapClusterPt y Filter.atTop x) :
    ∃ y : α, MapClusterPt y Filter.atTop x ∧ Filter.Tendsto x Filter.atTop (nhds y) := by
  obtain ⟨y, hyCluster⟩ := hlimitPoint
  have hyS : y ∈ S := hlimitPoints_subset hyCluster
  -- Since the chosen cluster point `y` belongs to `S`, Fejér monotonicity makes the
  -- distance profile to `y` nonincreasing along the entire sequence.
  have hAnti : Antitone (fun k ↦ dist (x k) y) :=
    (isFejerMonotoneWithRespectTo_iff_antitone_dist x S).mp hFejer y hyS
  have hSubseq : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Filter.Tendsto (fun n ↦ dist (x (ψ n)) y) Filter.atTop (nhds 0) :=
    subseq_dist_tendsto_zero_of_mapClusterPt hyCluster
  -- The chosen cluster point is reached by a subsequence, and antitonicity upgrades that
  -- subsequential distance limit to full convergence of the original sequence.
  refine ⟨y, hyCluster, ?_⟩
  exact tendsto_of_antitone_dist_subseq_tendsto_zero hAnti hSubseq

end

/-- If a real sequence `x` is Fejér monotone with respect to `C`, then for each `c ∈ C`
and natural index `n`, its absolute distance to `c` does not increase from `n` to `n + 1`. -/
theorem IsFejerMonotoneWithRespectTo.abs_sub_step {C : Set ℝ} {x : ℕ → ℝ}
    (hx_fejer : IsFejerMonotoneWithRespectTo x C) {c : ℝ} (hc : c ∈ C) (n : ℕ) :
    |x (n + 1) - c| ≤ |x n - c| := by
  simpa only [Real.dist_eq] using hx_fejer.step c hc n

open Set

/-- A monotone real sequence bounded above is Fejér monotone with respect to the closed upper
ray starting at the supremum of its range. -/
theorem isFejerMonotoneWithRespectTo_Ici_sSup_range {x : ℕ → ℝ}
    (hx_mono : Monotone x) (hx_bdd : BddAbove (range x)) :
    IsFejerMonotoneWithRespectTo x (Ici (sSup (range x))) := by
  intro c hc n
  -- Since `x n ≤ x (n + 1) ≤ sSup (range x) ≤ c`, the next term lies in `[x n, c]`.
  -- Moving within this interval toward its right endpoint decreases the distance to `c`.
  apply Real.dist_right_le_of_mem_uIcc
  exact Icc_subset_uIcc
    ⟨hx_mono (Nat.le_succ n), (le_csSup hx_bdd (mem_range_self (n + 1))).trans hc⟩

/-- An antitone real sequence bounded below is Fejér monotone with respect to the closed lower
ray ending at the infimum of its range. -/
theorem isFejerMonotoneWithRespectTo_Iic_sInf_range {x : ℕ → ℝ}
    (hx_anti : Antitone x) (hx_bdd : BddBelow (range x)) :
    IsFejerMonotoneWithRespectTo x (Iic (sInf (range x))) := by
  intro c hc n
  -- Since `c ≤ sInf (range x) ≤ x (n + 1) ≤ x n`, the next term lies in `[c, x n]`.
  -- Moving within this interval toward its left endpoint decreases the distance to `c`.
  simpa only [dist_comm c] using
    Real.dist_left_le_of_mem_uIcc (x := c) (y := x (n + 1)) (z := x n)
      (Icc_subset_uIcc
        ⟨hc.trans (csInf_le hx_bdd (mem_range_self (n + 1))), hx_anti (Nat.le_succ n)⟩)

/-- For a monotone real sequence bounded above, the absolute distance to any point in the
closed upper ray starting at the supremum of its range does not increase at a successor step. -/
theorem Real.abs_sub_succ_le_of_mem_Ici_sSup_range {x : ℕ → ℝ}
    (hx_mono : Monotone x) (hx_bdd : BddAbove (range x)) {c : ℝ}
    (hc : c ∈ Ici (sSup (range x))) (n : ℕ) :
    |x (n + 1) - c| ≤ |x n - c| :=
  (isFejerMonotoneWithRespectTo_Ici_sSup_range hx_mono hx_bdd).abs_sub_step hc n

/-- For an antitone real sequence bounded below, the absolute distance to any point in the
closed lower ray ending at the infimum of its range does not increase at a successor step. -/
theorem Real.abs_sub_succ_le_of_mem_Iic_sInf_range {x : ℕ → ℝ}
    (hx_anti : Antitone x) (hx_bdd : BddBelow (range x)) {c : ℝ}
    (hc : c ∈ Iic (sInf (range x))) (n : ℕ) :
    |x (n + 1) - c| ≤ |x n - c| :=
  (isFejerMonotoneWithRespectTo_Iic_sInf_range hx_anti hx_bdd).abs_sub_step hc n

section

open Filter
open scoped Topology

variable {X : Type u} [PseudoMetricSpace X]
variable {C : Set X} {u : ℕ → X}

/-- The distance from a Fejér-monotone sequence to a fixed point of
`C` is antitone. -/
theorem IsFejerMonotoneWithRespectTo.dist_antitone_of_mem (h : IsFejerMonotoneWithRespectTo u C)
    {x : X} (hx : x ∈ C) :
    Antitone (fun n ↦ dist (u n) x) :=
  (isFejerMonotoneWithRespectTo_iff_antitone_dist u C).mp h x hx

/-- Every term of a Fejér-monotone sequence stays in the closed ball
centered at a chosen point of `C` with radius its initial distance to that point. -/
theorem IsFejerMonotoneWithRespectTo.range_subset_closedBall_of_mem (h : IsFejerMonotoneWithRespectTo u C)
    {x : X} (hx : x ∈ C) :
    Set.range u ⊆ Metric.closedBall x (dist (u 0) x) := by
  intro y hy
  rcases hy with ⟨n, rfl⟩
  -- Antitonicity bounds the `n`th iterate by the initial distance to `x`.
  exact Metric.mem_closedBall.2 ((h.dist_antitone_of_mem hx) (Nat.zero_le n))

/-- For a Fejér-monotone sequence with respect to nonempty `C`, the infimum distance to
`C` does not increase at a successor step. -/
theorem IsFejerMonotoneWithRespectTo.infDist_succ_le (h : IsFejerMonotoneWithRespectTo u C)
    (hC : C.Nonempty) (n : ℕ) :
    Metric.infDist (u (n + 1)) C ≤ Metric.infDist (u n) C := by
  -- Compare `Metric.infDist (u (n + 1)) C` to the distance from `u n` to an arbitrary point of `C`.
  refine (Metric.le_infDist hC).2 (fun x hx ↦ ?_)
  exact (Metric.infDist_le_dist_of_mem hx).trans (h.step x hx n)

/-- For a Fejér-monotone sequence with respect to nonempty `C`, half the distance from
`u n` to any later term is at most the infimum distance from `u n` to `C`. -/
theorem IsFejerMonotoneWithRespectTo.half_dist_le_infDist (h : IsFejerMonotoneWithRespectTo u C)
    (hC : C.Nonempty) (m n : ℕ) :
    dist (u (n + m)) (u n) / 2 ≤ Metric.infDist (u n) C := by
  -- It suffices to prove the bound against every point of `C` and then take the infimum.
  refine (Metric.le_infDist hC).2 (fun x hx ↦ ?_)
  have htail : dist (u (n + m)) x ≤ dist (u n) x :=
    (h.dist_antitone_of_mem hx) (Nat.le_add_right n m)
  have hdist :
      dist (u (n + m)) (u n) ≤ 2 * dist (u n) x := by
    -- The triangle inequality and Fejér monotonicity reduce the forward difference to one radius.
    calc
      dist (u (n + m)) (u n) ≤ dist (u (n + m)) x + dist (u n) x :=
        dist_triangle_right _ _ _
      _ ≤ dist (u n) x + dist (u n) x :=
        add_le_add htail le_rfl
      _ = 2 * dist (u n) x := by ring
  linarith

-- Proof sketch: choose a point of `C`, use Fejér monotonicity to bound every term by the initial
-- distance to that point, and then bound the whole range by a fixed ball.
/-- A Fejér-monotone sequence with respect to a nonempty set is bounded. -/
theorem IsFejerMonotoneWithRespectTo.isBounded (h : IsFejerMonotoneWithRespectTo u C)
    (hC : C.Nonempty) :
    Bornology.IsBounded (Set.range u) := by
  rcases hC with ⟨x, hx⟩
  -- Bounding the range by one closed ball gives boundedness immediately.
  exact Metric.isBounded_closedBall.subset (h.range_subset_closedBall_of_mem hx)

-- Proof sketch: for a fixed `x ∈ C`, the sequence `n ↦ dist (u n) x` is decreasing by Fejér
-- monotonicity and bounded below by `0`, hence it converges in `ℝ`.
/-- If `u` is Fejér monotone with respect to `C`, then for each `x ∈ C` the sequence
`n ↦ dist (u n) x` converges in ℝ. -/
theorem FejerMonotone.dist_tendsto (h : IsFejerMonotoneWithRespectTo u C)
    {x : X} (hx : x ∈ C) :
    ∃ l : ℝ, Tendsto (fun n ↦ dist (u n) x) atTop (𝓝 l) := by
  refine ⟨sInf ((fun n ↦ dist (u n) x) '' Set.Ici 0), ?_⟩
  -- The distance sequence is antitone and bounded below by `0`,
  -- so real monotone convergence applies.
  refine Real.tendsto_atTop_csInf_of_antitoneOn_bddBelow_nat_Ici (k := 0) ?_ ?_
  · intro m _ n _ hmn
    exact (h.dist_antitone_of_mem hx) hmn
  · refine ⟨0, ?_⟩
    rintro _ ⟨n, _, rfl⟩
    exact dist_nonneg

-- Proof sketch: Fejér monotonicity gives `Metric.infDist (u (n + 1)) C ≤ dist (u (n + 1)) x` for
-- every `x ∈ C`, and taking the infimum over `x` yields monotonicity of
-- `n ↦ Metric.infDist (u n) C`.
/-- If `u` is Fejér monotone with respect to `C`, the infimum distance profile
`n ↦ Metric.infDist (u n) C` is antitone, including when `C` is empty. -/
theorem IsFejerMonotoneWithRespectTo.infDist_antitone (h : IsFejerMonotoneWithRespectTo u C)
    :
    Antitone (fun n ↦ Metric.infDist (u n) C) := by
  by_cases hC : C.Nonempty
  · -- The successor-step estimate determines antitonicity on `ℕ`.
    exact antitone_nat_of_succ_le (fun n ↦ h.infDist_succ_le hC n)
  · have hCempty : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hC
    -- For the empty set, `Metric.infDist` is constantly zero.
    simpa [hCempty, Metric.infDist_empty] using
      (antitone_const : Antitone fun _ : ℕ ↦ (0 : ℝ))

-- Proof sketch: the sequence `n ↦ Metric.infDist (u n) C` is decreasing by the previous clause
-- and bounded below by `0`, so monotone convergence in `ℝ` gives a limit.
/-- If `u` is Fejér monotone with respect to `C`, the infimum distance profile
`n ↦ Metric.infDist (u n) C` converges in ℝ. -/
theorem IsFejerMonotoneWithRespectTo.infDist_tendsto (h : IsFejerMonotoneWithRespectTo u C)
    :
    ∃ l : ℝ, Tendsto (fun n ↦ Metric.infDist (u n) C) atTop (𝓝 l) := by
  refine ⟨sInf ((fun n ↦ Metric.infDist (u n) C) '' Set.Ici 0), ?_⟩
  -- Apply monotone convergence to the antitone infimum-distance sequence.
  refine Real.tendsto_atTop_csInf_of_antitoneOn_bddBelow_nat_Ici (k := 0) ?_ ?_
  · intro m _ n _ hmn
    exact h.infDist_antitone hmn
  · refine ⟨0, ?_⟩
    rintro _ ⟨n, _, rfl⟩
    exact Metric.infDist_nonneg

-- Proof sketch: apply the triangle inequality with an arbitrary `x ∈ C`, bound both terms by
-- `dist (u n) x` using repeated Fejér monotonicity, and then take the infimum over `x ∈ C`.
/-- For a Fejér-monotone sequence with respect to nonempty `C`, the distance from
`u n` to any later term is at most twice the infimum distance from `u n` to `C`. -/
theorem IsFejerMonotoneWithRespectTo.dist_le_two_mul_infDist (h : IsFejerMonotoneWithRespectTo u C)
    (hC : C.Nonempty) (m n : ℕ) :
    dist (u (n + m)) (u n) ≤ 2 * Metric.infDist (u n) C := by
  -- First bound the half-distance by the infimum distance, then clear the factor `1 / 2`.
  have hhalf := h.half_dist_le_infDist hC m n
  linarith

end

section

open Filter
open scoped Topology

variable {X : Type u} [PseudoMetricSpace X]
variable {C : Set X} {xₙ : ℕ → X}

private lemma liminf_infDist_eq_zero_of_subsequence
    {z : X} (hz : z ∈ C) (hcluster : HasSubsequenceTendstoTo xₙ z) :
    liminf (fun n ↦ (Metric.infDist (xₙ n) C : EReal)) atTop = 0 := by
  rcases hcluster.exists_subseq_tendsto with ⟨φ, hφmono, hφtendsto⟩
  -- The subsequence converging to `z` makes its pointwise distances to `C` converge to `0`.
  have hdist_tendsto : Tendsto (fun n ↦ dist (xₙ (φ n)) z) atTop (𝓝 0) := by
    simpa [Function.comp] using (tendsto_iff_dist_tendsto_zero.1 hφtendsto)
  have hinf_tendsto : Tendsto (fun n ↦ Metric.infDist (xₙ (φ n)) C) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ Metric.infDist_nonneg) ?_ hdist_tendsto
    intro n
    exact Metric.infDist_le_dist_of_mem hz
  have hsub_liminf :
      liminf (fun n ↦ (Metric.infDist (xₙ (φ n)) C : EReal)) atTop = 0 := by
    have hsub_ereal :
        Tendsto (fun n ↦ (Metric.infDist (xₙ (φ n)) C : EReal)) atTop (𝓝 (0 : EReal)) := by
      simpa only [Function.comp_def, EReal.coe_zero] using
        (continuous_coe_real_ereal.tendsto 0).comp hinf_tendsto
    simpa using hsub_ereal.liminf_eq
  have hnonneg :
      (0 : EReal) ≤ liminf (fun n ↦ (Metric.infDist (xₙ n) C : EReal)) atTop := by
    exact
      Filter.le_liminf_of_le (f := atTop)
        (u := fun n ↦ (Metric.infDist (xₙ n) C : EReal)) (a := (0 : EReal))
        (hf := by isBoundedDefault)
        (h := Filter.Eventually.of_forall fun n ↦ by
          simpa using
            (show (0 : ℝ) ≤ Metric.infDist (xₙ n) C from Metric.infDist_nonneg))
  have hle_subseq :
      liminf (fun n ↦ (Metric.infDist (xₙ n) C : EReal)) atTop ≤
        liminf (fun n ↦ (Metric.infDist (xₙ (φ n)) C : EReal)) atTop := by
    exact hφmono.tendsto_atTop.liminf_le_liminf_comp
      (u := fun n ↦ (Metric.infDist (xₙ n) C : EReal))
  -- Nonnegativity and the zero subsequence limit bound the full liminf.
  exact le_antisymm (hsub_liminf ▸ hle_subseq) hnonneg

private lemma IsFejerMonotoneWithRespectTo.infDist_tendsto_zero_of_liminf_eq_zero
    (hxₙ : IsFejerMonotoneWithRespectTo xₙ C)
    (hliminf : liminf (fun n ↦ (Metric.infDist (xₙ n) C : EReal)) atTop = 0) :
    Tendsto (fun n ↦ Metric.infDist (xₙ n) C) atTop (𝓝 0) := by
  rcases hxₙ.infDist_tendsto with ⟨l, hl⟩
  -- The real distance sequence converges, and the liminf identifies its limit.
  have hereal :
      Tendsto (fun n ↦ (Metric.infDist (xₙ n) C : EReal)) atTop (𝓝 (l : EReal)) := by
    exact (continuous_coe_real_ereal.tendsto l).comp hl
  have hliminf_real :
      liminf (fun n ↦ (Metric.infDist (xₙ n) C : EReal)) atTop = (l : EReal) := by
    simpa using hereal.liminf_eq
  have hl_zero_ereal : (l : EReal) = 0 := by
    simpa [hliminf_real] using hliminf
  have hl_zero : l = 0 := by
    exact EReal.coe_eq_zero.mp hl_zero_ereal
  simpa [hl_zero] using hl

/-- A Fejér-monotone sequence with respect to a nonempty set is Cauchy if its infimum
distances to the set tend to zero. -/
theorem IsFejerMonotoneWithRespectTo.cauchySeq_of_infDist_tendsto_zero
    (hxₙ : IsFejerMonotoneWithRespectTo xₙ C) (hC_nonempty : C.Nonempty)
    (hzero : Tendsto (fun n ↦ Metric.infDist (xₙ n) C) atTop (𝓝 0)) :
    CauchySeq xₙ := by
  have htail :
      ∀ n m : ℕ, n ≤ m → dist (xₙ n) (xₙ m) ≤ 2 * Metric.infDist (xₙ n) C := by
    intro n m hnm
    rcases Nat.exists_eq_add_of_le hnm with ⟨k, rfl⟩
    -- Rewrite the tail index as `n + k` to apply the Fejér tail estimate.
    calc
      dist (xₙ n) (xₙ (n + k)) = dist (xₙ (n + k)) (xₙ n) := dist_comm _ _
      _ ≤ 2 * Metric.infDist (xₙ n) C := hxₙ.dist_le_two_mul_infDist hC_nonempty k n
  have htwo_zero : Tendsto (fun n ↦ 2 * Metric.infDist (xₙ n) C) atTop (𝓝 0) := by
    -- The Cauchy bound uses the doubled distance sequence.
    simpa [two_mul] using hzero.add hzero
  exact cauchySeq_of_le_tendsto_0' (fun n ↦ 2 * Metric.infDist (xₙ n) C) htail htwo_zero

/-- If a sequence is Fejér monotone with respect to a nonempty set `C` and converges to `x`,
the distance from each term to `x` is at most twice its infimum distance to `C`. -/
theorem IsFejerMonotoneWithRespectTo.dist_le_two_mul_infDist_of_tendsto
    (hxₙ : IsFejerMonotoneWithRespectTo xₙ C) (hC_nonempty : C.Nonempty) {x : X}
    (hxlim : Tendsto xₙ atTop (𝓝 x)) :
    ∀ n, dist (xₙ n) x ≤ 2 * Metric.infDist (xₙ n) C := by
  intro n
  have htail : Tendsto (fun m ↦ xₙ (n + m)) atTop (𝓝 x) := by
    -- Convergence of the full sequence implies convergence of every tail.
    simpa [Function.comp_def, Nat.add_comm] using hxlim.comp (tendsto_add_atTop_nat n)
  have hdist_tendsto :
      Tendsto (fun m ↦ dist (xₙ n) (xₙ (n + m))) atTop (𝓝 (dist (xₙ n) x)) := by
    -- Continuity of the distance function transports the tail convergence.
    exact ((continuous_const.dist continuous_id).tendsto x).comp htail
  have hbound :
      ∀ᶠ m in atTop, dist (xₙ n) (xₙ (n + m)) ∈ Set.Iic (2 * Metric.infDist (xₙ n) C) := by
    refine Filter.Eventually.of_forall (fun m ↦ ?_)
    simpa [Set.mem_Iic, dist_comm] using
      IsFejerMonotoneWithRespectTo.dist_le_two_mul_infDist hxₙ hC_nonempty m n
  -- The upper bound is closed, so it survives under the limit `m → ∞`.
  simpa [Set.mem_Iic] using isClosed_Iic.mem_of_tendsto hdist_tendsto hbound

variable [CompleteSpace X]

/-- For a Fejér-monotone sequence with respect to a nonempty closed set `C` in a
complete pseudometric space, strong convergence to a point of `C`, existence of a strong sequential
cluster point in `C`, and vanishing lower limit of the distance sequence
`n ↦ Metric.infDist (xₙ n) C` are equivalent. -/
theorem IsFejerMonotoneWithRespectTo.convergence_tfae
    (hxₙ : IsFejerMonotoneWithRespectTo xₙ C) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) :
    List.TFAE [
      ∃ z ∈ C, Tendsto xₙ atTop (𝓝 z),
      ∃ z ∈ C, HasSubsequenceTendstoTo xₙ z,
      liminf (fun n ↦ (Metric.infDist (xₙ n) C : EReal)) atTop = 0
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨z, hzC, hz⟩
    -- A convergent sequence has its limit as a sequential cluster point via the identity
    -- subsequence.
    exact ⟨z, hzC, ⟨id, strictMono_id, hz.comp tendsto_id⟩⟩
  tfae_have 2 → 3 := by
    rintro ⟨z, hzC, hcluster⟩
    -- The cluster-point subsequence forces the distance liminf to be `0`.
    exact liminf_infDist_eq_zero_of_subsequence hzC hcluster
  tfae_have 3 → 1 := by
    intro hliminf
    -- First upgrade the liminf information to pointwise distance convergence.
    have hinf_zero :
        Tendsto (fun n ↦ Metric.infDist (xₙ n) C) atTop (𝓝 0) :=
      hxₙ.infDist_tendsto_zero_of_liminf_eq_zero hliminf
    -- Then the Fejér two-point estimate gives a Cauchy sequence.
    have hcauchy : CauchySeq xₙ :=
      hxₙ.cauchySeq_of_infDist_tendsto_zero hC_nonempty hinf_zero
    rcases cauchySeq_tendsto_of_complete hcauchy with ⟨z, hz⟩
    -- Vanishing distance to the closed set identifies the limit point as belonging to `C`.
    have hzC : z ∈ C :=
      Metric.mem_of_tendsto_of_infDist_tendsto_zero hz hinf_zero hC_closed hC_nonempty
    exact ⟨z, hzC, hz⟩
  tfae_finish

variable {κ : ℝ}

/-- Let `C` be a nonempty closed subset of a complete pseudometric space, and let `xₙ` be
Fejér monotone with respect to `C`. If the infimum distances to `C` contract at each step by
a factor `0 ≤ κ < 1`, then `xₙ` converges strongly to some `x ∈ C` with
`dist (xₙ n) x ≤ 2 * κ ^ n * Metric.infDist (xₙ 0) C` for every `n`. -/
theorem IsFejerMonotoneWithRespectTo.exists_tendsto_geometric_of_infDist_contracts
    (hxₙ : IsFejerMonotoneWithRespectTo xₙ C) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hκ_nonneg : 0 ≤ κ) (hκ_lt_one : κ < 1)
    (hdist : ∀ n, Metric.infDist (xₙ (n + 1)) C ≤ κ * Metric.infDist (xₙ n) C) :
    ∃ x ∈ C,
      Tendsto xₙ atTop (𝓝 x) ∧
      ∀ n, dist (xₙ n) x ≤ 2 * κ ^ n * Metric.infDist (xₙ 0) C := by
  have hgeom := Metric.infDist_le_geometric_of_contracts hκ_nonneg hdist
  have hzero :
      Tendsto (fun n ↦ Metric.infDist (xₙ n) C) atTop (𝓝 0) :=
    Metric.tendsto_infDist_zero_of_contracts hκ_nonneg hκ_lt_one hdist
  have hzero_ereal :
      Tendsto (fun n ↦ (Metric.infDist (xₙ n) C : EReal)) atTop (𝓝 (0 : EReal)) := by
    -- Transport the limit to `EReal` for the liminf criterion.
    simpa only [Function.comp_def, EReal.coe_zero] using
      (continuous_coe_real_ereal.tendsto 0).comp hzero
  have hliminf :
      liminf (fun n ↦ (Metric.infDist (xₙ n) C : EReal)) atTop = 0 := by
    simpa using hzero_ereal.liminf_eq
  have htfae :=
    IsFejerMonotoneWithRespectTo.convergence_tfae hxₙ hC_nonempty hC_closed
  rcases (List.TFAE.out htfae 3 1).mp hliminf with ⟨x, hxC, hxlim⟩
  refine ⟨x, hxC, hxlim, ?_⟩
  intro n
  have hlimit_bound :
      dist (xₙ n) x ≤ 2 * Metric.infDist (xₙ n) C :=
    IsFejerMonotoneWithRespectTo.dist_le_two_mul_infDist_of_tendsto hxₙ hC_nonempty hxlim n
  -- First compare `dist (xₙ n) x` to `Metric.infDist (xₙ n) C`, then insert the geometric decay.
  calc
    dist (xₙ n) x ≤ 2 * Metric.infDist (xₙ n) C := hlimit_bound
    _ ≤ 2 * (κ ^ n * Metric.infDist (xₙ 0) C) :=
      mul_le_mul_of_nonneg_left (hgeom n) zero_le_two
    _ = 2 * κ ^ n * Metric.infDist (xₙ 0) C := (mul_assoc _ _ _).symm

end
