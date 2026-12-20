/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Convergence of real-valued function sequences

Pointwise convergence has an epsilon criterion in which the threshold
index can depend on the input. Uniform convergence uses a common threshold
and, for bounded functions, is equivalent to the supremum of the absolute
errors tending to zero. A sequence of bounded real-valued functions has a
uniform limit exactly when it is uniformly Cauchy.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 6.1.
-/

universe u

open Filter
open scoped Topology
open scoped BigOperators

public section

namespace ReasLib.Analysis.SpecificLimits

/-- Pointwise convergence of a sequence of real-valued functions on an index type. -/
def pointwiseConverges {S : Type u} (f : ℕ → S → ℝ) (g : S → ℝ) : Prop :=
  ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))

/-- Pointwise convergence is equivalent to the epsilon absolute-difference criterion. -/
theorem pointwiseConverges_iff_abs_sub_lt {S : Type u} (f : ℕ → S → ℝ)
    (g : S → ℝ) :
    pointwiseConverges f g ↔
      ∀ x : S, ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, |f n x - g x| < ε := by
  unfold pointwiseConverges
  constructor
  · intro h x ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (h x) ε hε
    refine ⟨N, ?_⟩
    intro n hn
    simpa [Real.dist_eq] using hN n hn
  · intro h x
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    obtain ⟨N, hN⟩ := h x ε hε
    refine ⟨N, ?_⟩
    intro n hn
    simpa [Real.dist_eq] using hN n hn

/-- Uniform convergence of real-valued functions expressed by a common epsilon bound. -/
def uniformConverges {S : Type u} (f : ℕ → S → ℝ) (g : S → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ x : S, |f n x - g x| < ε

/-- Uniform convergence implies pointwise convergence. -/
theorem uniformConverges.pointwiseConverges {S : Type u} (f : ℕ → S → ℝ)
    (g : S → ℝ) (h : uniformConverges f g) : pointwiseConverges f g := by
  refine (pointwiseConverges_iff_abs_sub_lt f g).2 ?_
  intro x ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, ?_⟩
  intro n hn
  exact hN n hn x

/-- Supremum of absolute values of a function over a set. -/
noncomputable def uniformNormOn {S : Type u} (A : Set S) (f : S → ℝ) : ℝ :=
  sSup ((fun x => |f x|) '' A)

/-- Uniform convergence is equivalent to convergence to zero of the supremum
norm of the pointwise differences, assuming each difference is bounded above. -/
theorem uniformConverges_iff_uniformNormOn_tendsto_zero {S : Type u}
    (f : ℕ → S → ℝ) (g : S → ℝ)
    (hbounded : ∀ n, BddAbove ((fun x => |f n x - g x|) '' (Set.univ : Set S))) :
    uniformConverges f g ↔
      Tendsto (fun n => uniformNormOn (Set.univ : Set S) (fun x => f n x - g x))
        atTop (𝓝 0) := by
  have abs_sub_le_uniformNormOn_univ :
      ∀ n x, |f n x - g x| ≤
        uniformNormOn (Set.univ : Set S) (fun x => f n x - g x) := by
    intro n x
    unfold uniformNormOn
    refine le_csSup (hbounded n) ?_
    refine ⟨x, ?_, rfl⟩
    simp
  have uniformNormOn_le_of_forall_abs_le :
      ∀ n ε, 0 ≤ ε → (∀ x, |f n x - g x| ≤ ε) →
        uniformNormOn (Set.univ : Set S) (fun x => f n x - g x) ≤ ε := by
    intro n ε hε hbound
    unfold uniformNormOn
    refine Real.sSup_le ?_ hε
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact hbound x
  have uniformNormOn_nonneg :
      ∀ n, 0 ≤ uniformNormOn (Set.univ : Set S) (fun x => f n x - g x) := by
    intro n
    unfold uniformNormOn
    refine Real.sSup_nonneg ?_
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact abs_nonneg _
  constructor
  · intro hconv
    refine (Metric.tendsto_nhds.2 ?_)
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    rcases hconv (ε / 2) hε2 with ⟨N, hN⟩
    refine (eventually_atTop.2 ?_)
    refine ⟨N, ?_⟩
    intro n hn
    have hbound :
        uniformNormOn (Set.univ : Set S) (fun x => f n x - g x) ≤ ε / 2 := by
      refine uniformNormOn_le_of_forall_abs_le n (ε / 2) (le_of_lt hε2) ?_
      intro x
      exact le_of_lt (hN n hn x)
    have hnonneg := uniformNormOn_nonneg n
    have hlt : uniformNormOn (Set.univ : Set S) (fun x => f n x - g x) < ε := by
      have hhalf : ε / 2 < ε := by linarith
      exact lt_of_le_of_lt hbound hhalf
    simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hlt
  · intro htend ε hε
    have h_event :
        ∀ᶠ n in atTop,
          dist (uniformNormOn (Set.univ : Set S) (fun x => f n x - g x)) 0 < ε :=
      (Metric.tendsto_nhds.1 htend) ε hε
    rcases (eventually_atTop.1 h_event) with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hn x
    have hdist :
        dist (uniformNormOn (Set.univ : Set S) (fun x => f n x - g x)) 0 < ε :=
      hN n hn
    have hnonneg := uniformNormOn_nonneg n
    have hlt :
        uniformNormOn (Set.univ : Set S) (fun x => f n x - g x) < ε := by
      simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hdist
    have hbound :
        |f n x - g x| ≤
          uniformNormOn (Set.univ : Set S) (fun x => f n x - g x) :=
      abs_sub_le_uniformNormOn_univ n x
    exact lt_of_le_of_lt hbound hlt

/-- A sequence of functions is uniformly Cauchy when its uniform norm
differences are eventually smaller than every positive real tolerance. -/
def uniformlyCauchy {S : Type u} (f : ℕ → S → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N,
    uniformNormOn (Set.univ : Set S) (fun x => f m x - f k x) < ε

/-- For bounded real-valued functions, uniform Cauchy convergence is equivalent
to existence of a function that is their uniform limit. -/
theorem uniformlyCauchy_iff_exists_uniformLimit {S : Type u} (f : ℕ → S → ℝ)
    (hbounded : ∀ n, BddAbove ((fun x => |f n x|) '' (Set.univ : Set S))) :
    uniformlyCauchy f ↔ ∃ g : S → ℝ, uniformConverges f g := by
  classical
  constructor
  · intro hC
    have bddAbove_abs_sub_univ :
        ∀ m k, BddAbove ((fun x => |f m x - f k x|) '' (Set.univ : Set S)) := by
      intro m k
      rcases hbounded m with ⟨Mm, hMm⟩
      rcases hbounded k with ⟨Mk, hMk⟩
      refine ⟨Mm + Mk, ?_⟩
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      have hm : |f m x| ≤ Mm := hMm ⟨x, by simp, rfl⟩
      have hk : |f k x| ≤ Mk := hMk ⟨x, by simp, rfl⟩
      have hsum : |f m x - f k x| ≤ |f m x| + |f k x| := by
        simpa using (abs_sub_le (f m x) 0 (f k x))
      linarith
    have abs_sub_le_uniformNormOn_univ :
        ∀ m k x, |f m x - f k x| ≤
          uniformNormOn (Set.univ : Set S) (fun x => f m x - f k x) := by
      intro m k x
      unfold uniformNormOn
      refine le_csSup (bddAbove_abs_sub_univ m k) ?_
      refine ⟨x, by simp, rfl⟩
    have hpoint_cauchy : ∀ x, CauchySeq (fun n => f n x) := by
      intro x
      refine (Metric.cauchySeq_iff).2 ?_
      intro ε hε
      rcases hC ε hε with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro m hm k hk
      have hmk' :
          uniformNormOn (Set.univ : Set S) (fun x => f m x - f k x) < ε :=
        hN m hm k hk
      have hle : |f m x - f k x| ≤
          uniformNormOn (Set.univ : Set S) (fun x => f m x - f k x) :=
        abs_sub_le_uniformNormOn_univ m k x
      have hlt : |f m x - f k x| < ε := lt_of_le_of_lt hle hmk'
      simpa [Real.dist_eq] using hlt
    have hpoint :
        ∀ x, ∃ l, Tendsto (fun n => f n x) atTop (𝓝 l) := by
      intro x
      exact cauchySeq_tendsto_of_complete (hpoint_cauchy x)
    choose g hg using hpoint
    refine ⟨g, ?_⟩
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    rcases hC (ε / 2) hε2 with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro m hm x
    have h_event :
        ∀ᶠ k in atTop, f k x ∈ Metric.closedBall (f m x) (ε / 2) := by
      refine (eventually_atTop.2 ?_)
      refine ⟨N, ?_⟩
      intro k hk
      have hmk' :
          uniformNormOn (Set.univ : Set S) (fun x => f m x - f k x) < ε / 2 :=
        hN m hm k hk
      have hle : |f m x - f k x| ≤
          uniformNormOn (Set.univ : Set S) (fun x => f m x - f k x) :=
        abs_sub_le_uniformNormOn_univ m k x
      have hlt : |f m x - f k x| < ε / 2 := lt_of_le_of_lt hle hmk'
      have hdist : dist (f k x) (f m x) < ε / 2 := by
        have hdist' : dist (f m x) (f k x) < ε / 2 := by
          simpa [Real.dist_eq] using hlt
        simpa [dist_comm] using hdist'
      have hdist_le : dist (f k x) (f m x) ≤ ε / 2 := le_of_lt hdist
      simpa [Metric.mem_closedBall] using hdist_le
    have hxmem : g x ∈ Metric.closedBall (f m x) (ε / 2) := by
      have hclosed : IsClosed (Metric.closedBall (f m x) (ε / 2)) :=
        Metric.isClosed_closedBall
      exact hclosed.mem_of_tendsto (hg x) h_event
    have hdist' : dist (f m x) (g x) ≤ ε / 2 := by
      have hdist : dist (g x) (f m x) ≤ ε / 2 := by
        simpa [Metric.mem_closedBall] using hxmem
      simpa [dist_comm] using hdist
    have hle : |f m x - g x| ≤ ε / 2 := by
      simpa [Real.dist_eq] using hdist'
    have hhalf : ε / 2 < ε := by linarith
    exact lt_of_le_of_lt hle hhalf
  · rintro ⟨g, hconv⟩ ε hε
    have hε4 : 0 < ε / 4 := by linarith
    rcases hconv (ε / 4) hε4 with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro m hm k hk
    have hbound : ∀ x, |f m x - f k x| < ε / 2 := by
      intro x
      have hm' : |f m x - g x| < ε / 4 := hN m hm x
      have hk' : |f k x - g x| < ε / 4 := hN k hk x
      have hsum : |f m x - f k x| ≤ |f m x - g x| + |f k x - g x| := by
        simpa [abs_sub_comm] using (abs_sub_le (f m x) (g x) (f k x))
      have hsum_lt : |f m x - g x| + |f k x - g x| < ε / 2 := by linarith
      exact lt_of_le_of_lt hsum hsum_lt
    have hsup :
        uniformNormOn (Set.univ : Set S) (fun x => f m x - f k x) ≤ ε / 2 := by
      unfold uniformNormOn
      refine Real.sSup_le ?_ (by linarith)
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact le_of_lt (hbound x)
    have hhalf : ε / 2 < ε := by linarith
    exact lt_of_le_of_lt hsup hhalf


end ReasLib.Analysis.SpecificLimits
