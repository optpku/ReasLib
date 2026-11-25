module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Bounded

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

end
