/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Yifan Bai, Zichen Wang, Zaiwen Wen, Wanli Ma, Guangxuan Pan
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Bounded sets, sequences, and function families

A subset of a pseudometric space is bounded exactly when it is empty or
lies in an open ball. In a nonempty space this is equivalent to having
a center from which all distances to the set are uniformly bounded.
The module also obtains bounded ranges from bounds on squared distances
and from convergence of the distances to one point.

For a family of functions, pointwise boundedness bounds the values at
each fixed input. Uniform boundedness for a real-valued family gives a
single two-sided bound across all indices and inputs in the set.

## References

* Terence Tao, *Analysis II* (2022), Chapter 1.
* Jiří Lebl, *Basic Analysis I: Introduction to Real Analysis, Volume I* (2025), Chapter 7.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 6.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces* (2017), Chapter 2.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 10.
-/

@[expose] public section

/-- A set in a pseudometric space is bounded exactly when it is empty or contained in
an open ball of nonnegative radius. -/
theorem Metric.empty_or_subset_ball_iff_isBounded {X : Type*} [PseudoMetricSpace X]
    (s : Set X) :
    (s = ∅ ∨ ∃ x : X, ∃ r : ℝ, 0 ≤ r ∧ s ⊆ Metric.ball x r) ↔
      Bornology.IsBounded s := by
  constructor
  · rintro (hs | ⟨x, r, _, hsub⟩)
    · subst hs
      exact Bornology.isBounded_empty
    · exact Metric.isBounded_ball.subset hsub
  · intro h
    by_cases hs : s = ∅
    · exact Or.inl hs
    · obtain ⟨x, _⟩ := Set.nonempty_iff_ne_empty.2 hs
      obtain ⟨r, hrpos, hsub⟩ := h.subset_ball_lt 0 x
      exact Or.inr ⟨x, r, hrpos.le, hsub⟩

/-- A set has a bounded center if some point has uniformly bounded distance to every
point of the set. -/
def Metric.HasBoundedCenter {X : Type*} [PseudoMetricSpace X] (S : Set X) : Prop :=
  ∃ p : X, ∃ B : ℝ, ∀ x ∈ S, dist p x ≤ B

/-- In a nonempty pseudometric space, having a bounded center is equivalent to
bornological boundedness. -/
lemma Metric.hasBoundedCenter_iff_isBounded {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    (S : Set X) : Metric.HasBoundedCenter S ↔ Bornology.IsBounded S := by
  constructor
  · rintro ⟨p, B, hB⟩
    refine (Metric.isBounded_iff_subset_closedBall (c := p)).2 ?_
    refine ⟨B, ?_⟩
    intro x hx
    exact (Metric.mem_closedBall').2 (by simpa using hB x hx)
  · intro h
    classical
    obtain ⟨p⟩ := (inferInstance : Nonempty X)
    rcases (Metric.isBounded_iff_subset_closedBall (c := p)).1 h with ⟨B, hB⟩
    refine ⟨p, B, ?_⟩
    intro x hx
    exact (Metric.mem_closedBall').1 (hB hx)

/-- If every squared distance from `v k` to `xStar` is at most `2 * D`, the range of `v`
lies in the closed ball about `xStar` of radius `Real.sqrt (2 * D)`. -/
lemma Metric.range_subset_closedBall_of_norm_sub_sq_le {E : Type*} [SeminormedAddCommGroup E]
    (xStar : E) (D : ℝ) (v : ℕ → E)
    (hv : ∀ k, ‖v k - xStar‖ ^ 2 ≤ 2 * D) :
    Set.range v ⊆ Metric.closedBall xStar (Real.sqrt (2 * D)) := by
  rintro _ ⟨k, rfl⟩
  rw [mem_closedBall_iff_norm]
  exact Real.le_sqrt_of_sq_le (hv k)

/-- A sequence whose squared distances to `xStar` are uniformly bounded by `2 * D` has
bounded range, since the entire range lies in one closed ball. -/
theorem Metric.isBounded_range_of_norm_sub_sq_le {E : Type*} [SeminormedAddCommGroup E]
    (xStar : E) (D : ℝ) (v : ℕ → E)
    (hv : ∀ k, ‖v k - xStar‖ ^ 2 ≤ 2 * D) :
    Bornology.IsBounded (Set.range v) :=
  Metric.isBounded_closedBall.subset (Metric.range_subset_closedBall_of_norm_sub_sq_le xStar D v hv)

open Filter
open scoped Topology

universe u

variable {H : Type u}

/-- A sequence in a normed additive commutative group has bounded range if its distances
to one fixed point converge. -/
lemma bounded_range_of_convergent_distance_to_point [NormedAddCommGroup H] {x : ℕ → H} {z : H}
    (hz : ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l)) :
    Bornology.IsBounded (Set.range x) := by
  rcases hz with ⟨l, hl⟩
  have hdist_bounded :
      Bornology.IsBounded (Set.range fun n ↦ ‖x n - z‖) :=
    Metric.isBounded_range_of_tendsto _ hl
  rcases (isBounded_iff_forall_norm_le (s := Set.range fun n ↦ ‖x n - z‖)).mp
      hdist_bounded with ⟨R, hR⟩
  rw [isBounded_iff_forall_norm_le]
  refine ⟨R + ‖z‖, ?_⟩
  rintro y ⟨n, rfl⟩
  have hRn : ‖x n - z‖ ≤ R := by
    simpa using hR _ (Set.mem_range_self n)
  -- Compare `x n` with the translated point `(x n - z) + z`.
  calc
    ‖x n‖ = ‖(x n - z) + z‖ := by rw [sub_add_cancel]
    _ ≤ ‖x n - z‖ + ‖z‖ := norm_add_le _ _
    _ ≤ R + ‖z‖ := by simpa [add_comm] using add_le_add_right hRn ‖z‖

/-- A family is pointwise bounded on `S` if the range of its values at each point
of `S` is bounded. -/
def Function.PointwiseBoundedOn {α β I : Type*} [Bornology β]
    (f : I → α → β) (S : Set α) : Prop :=
  ∀ x ∈ S, Bornology.IsBounded (Set.range fun i : I => f i x)

/-- A real-valued family is uniformly bounded on `S` if one lower bound and one
upper bound work for every index and every point of `S`. -/
def Function.UniformlyBoundedOn {α I : Type*} (f : I → α → ℝ) (S : Set α) : Prop :=
  ∃ α₁ α₂ : ℝ, ∀ i x, x ∈ S → α₁ ≤ f i x ∧ f i x ≤ α₂

/-- A uniform two-sided bound implies a uniform absolute bound. -/
lemma Function.UniformlyBoundedOn.exists_abs_le {α I : Type*}
    {f : I → α → Real} {S : Set α}
    (h : Function.UniformlyBoundedOn f S) :
    ∃ M : Real, ∀ i x, x ∈ S → |f i x| ≤ M := by
  rcases h with ⟨α₁, α₂, hα⟩
  refine ⟨max |α₁| |α₂|, ?_⟩
  intro i x hx
  have hbounds := hα i x hx
  have hxle : f i x ≤ max |α₁| |α₂| :=
    le_trans hbounds.2 (le_trans (le_abs_self α₂) (le_max_right _ _))
  have hlehx : -max |α₁| |α₂| ≤ f i x := by
    have : -max |α₁| |α₂| ≤ α₁ := by
      have : -|α₁| ≤ α₁ := by
        simpa using (neg_abs_le α₁)
      exact le_trans (neg_le_neg (le_max_left |α₁| |α₂|)) this
    exact le_trans this hbounds.1
  exact abs_le.2 ⟨hlehx, hxle⟩

end
