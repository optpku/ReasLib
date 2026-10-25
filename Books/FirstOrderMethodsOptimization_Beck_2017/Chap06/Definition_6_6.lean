module

public import ReasLib.Analysis.Convex.WeightedL1Box

open scoped BigOperators

variable {ι : Type*}

/- Definition 6.6: mem_symmetricInterval_iff. -/
#check (mem_symmetricInterval_iff : ∀
    (a : ENNReal) (t : ℝ),
    (-((a : EReal)) ≤ (t : EReal) ∧ (t : EReal) ≤ (a : EReal)) ↔ ENNReal.ofReal |t| ≤ a)

/- Definition 6.6: mem_symmetricBox_iff. -/
#check (mem_symmetricBox_iff : ∀
    (α : ι → ENNReal) (x : (EuclideanSpace ℝ ι)),
    x ∈
        ((WithLp.equiv (2 : ENNReal) (ι → ℝ)) ⁻¹'
          Box[fun i ↦ -((α i : EReal)), fun i ↦ (α i : EReal)] : Set (EuclideanSpace ℝ ι)) ↔
      ∀ i, ENNReal.ofReal |x i| ≤ α i)

/- Definition 6.6: isClosed_scalar_abs_le_ennreal. -/
#check (isClosed_scalar_abs_le_ennreal : ∀
    (a : ENNReal),
    IsClosed {t : ℝ | ENNReal.ofReal |t| ≤ a})

/- Definition 6.6: convex_scalar_abs_le_ennreal. -/
#check (convex_scalar_abs_le_ennreal : ∀
    (a : ENNReal),
    Convex ℝ {t : ℝ | ENNReal.ofReal |t| ≤ a})

/- Definition 6.6: isClosed_symmetric_abs_box. -/
#check (isClosed_symmetric_abs_box : ∀
    (α : ι → ENNReal),
    IsClosed {x : (EuclideanSpace ℝ ι) | ∀ i, ENNReal.ofReal |x i| ≤ α i})

/- Definition 6.6: convex_symmetric_abs_box. -/
#check (convex_symmetric_abs_box : ∀
    (α : ι → ENNReal),
    Convex ℝ {x : (EuclideanSpace ℝ ι) | ∀ i, ENNReal.ofReal |x i| ≤ α i})

variable [Fintype ι]

/- Definition 6.6: isClosed_weighted_l1_sublevel. -/
#check (isClosed_weighted_l1_sublevel : ∀
    (ω : ι → NNReal) (β : ℝ),
    IsClosed {x : (EuclideanSpace ℝ ι) | (∑ i, (ω i : ℝ) * |x i|) ≤ β})

/- Definition 6.6: convex_weighted_l1_sublevel. -/
#check (convex_weighted_l1_sublevel : ∀
    (ω : ι → NNReal) (β : ℝ),
    Convex ℝ {x : (EuclideanSpace ℝ ι) | (∑ i, (ω i : ℝ) * |x i|) ≤ β})

/- Definition 6.6: weighted_l1_box_constraint_set. -/
#check (weighted_l1_box_constraint_set : ∀
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ),
    Set (EuclideanSpace ℝ ι))

/- Definition 6.6: mem_weighted_l1_box_constraint_set_iff. -/
#check (mem_weighted_l1_box_constraint_set_iff : ∀
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ) (x : (EuclideanSpace ℝ ι)),
    x ∈ weighted_l1_box_constraint_set ω α β ↔
      (∑ i, (ω i : ℝ) * |x i|) ≤ β ∧ ∀ i, ENNReal.ofReal |x i| ≤ α i)

/- Definition 6.6: weighted_l1_box_constraint_set_nonempty_of_nonneg. -/
#check (weighted_l1_box_constraint_set_nonempty_of_nonneg : ∀
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ) (hβ : 0 ≤ β),
    (weighted_l1_box_constraint_set ω α β).Nonempty)

/- Definition 6.6: weighted_l1_box_constraint_set_isClosed. -/
#check (weighted_l1_box_constraint_set_isClosed : ∀
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ),
    IsClosed (weighted_l1_box_constraint_set ω α β))

/- Definition 6.6: weighted_l1_box_constraint_set_convex. -/
#check (weighted_l1_box_constraint_set_convex : ∀
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ),
    Convex ℝ (weighted_l1_box_constraint_set ω α β))

/- Definition 6.6: weighted_l1_box_penalty. -/
#check (weighted_l1_box_penalty : ∀
    (ω : ι → NNReal) (α : ι → ENNReal),
    (EuclideanSpace ℝ ι) → EReal)

/- Definition 6.6: weighted_l1_box_penalty_apply. -/
#check (weighted_l1_box_penalty_apply : ∀
    (ω : ι → NNReal) (α : ι → ENNReal) (x : (EuclideanSpace ℝ ι)),
    weighted_l1_box_penalty ω α x =
      ((∑ i, (ω i : ℝ) * |x i| : ℝ) : EReal) +
        extendedIndicator {y : (EuclideanSpace ℝ ι) | ∀ i, ENNReal.ofReal |y i| ≤ α i} x)

/- Definition 6.6: weighted_l1_box_constraint_set_eq_sublevel_weighted_l1_box_penalty. -/
#check (weighted_l1_box_constraint_set_eq_sublevel_weighted_l1_box_penalty : ∀
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ),
    weighted_l1_box_constraint_set ω α β =
      (weighted_l1_box_penalty ω α) ⁻¹' Set.Iic (β : EReal))

