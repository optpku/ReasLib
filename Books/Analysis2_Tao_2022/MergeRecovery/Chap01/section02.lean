module

public import Analysis2_Tao_2022.Chap01.section02
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Sequences
public import ReasLib.MergeRecovery.PrivateAccess
public import ReasLib.Topology.Order.Interval

@[expose] public section

section Chap01
section Section02

/- Definition 1.10 (Balls): Let `(X,d)` be a metric space, let `x0 ∈ X`, and let `r > 0`.
The (open) ball in `X` centered at `x0` with radius `r` is the set
`B_{(X,d)}(x0,r) = {x ∈ X : d(x,x0) < r}`. -/
abbrev taoOpenBall (X : Type*) [MetricSpace X] (x0 : X) (r : Real) : Set X :=
  Metric.ball x0 r

/- Definition 1.11 (Interior/exterior/boundary points): Let `(X,d)` be a metric space and `E ⊆ X`.
(1) `x ∈ X` is an interior point of `E` iff there exists `r > 0` with `B(x,r) ⊆ E`.
(2) `x ∈ X` is an exterior point of `E` iff there exists `r > 0` with `B(x,r) ⊆ Eᶜ`.
(3) `x ∈ X` is a boundary point of `E` iff for every `r > 0`, both `B(x,r) ∩ E ≠ ∅`
and `B(x,r) ∩ Eᶜ ≠ ∅`. -/
section
variable {X : Type*} [MetricSpace X] (s : Set X) (x : X)

/- mem_closure_iff_forall_ball_inter_nonempty: Characterize closure via nonempty
intersections of all positive balls. -/
end

/- Boundary points are exactly those in the closures of the set and its complement. -/
lemma isBoundaryPoint_iff_mem_frontier {X : Type*} [MetricSpace X] (E : Set X) (x : X) :
    IsBoundaryPoint E x ↔ x ∈ frontier E :=
by
  simpa [frontier_eq_closure_inter_closure] using
    (isBoundaryPoint_iff_mem_closure_inter_closure_compl (E := E) (x := x))

/- Definition 1.12 (Interior, exterior, boundary): Let `(X,d)` be a metric space and `E ⊆ X`.
(1) `x ∈ X` is an interior point of `E` iff there exists `r > 0` with `B(x,r) ⊆ E`.
(2) `x ∈ X` is an exterior point of `E` iff there exists `r > 0` with `B(x,r) ∩ E = ∅`.
(3) `x ∈ X` is a boundary point of `E` iff it is neither interior nor exterior.
The interior (resp. exterior, boundary) of `E` is the set of all interior (resp. exterior, boundary) points. -/
lemma ulift_Ico_one_two_not_isOpen :
    ¬ IsOpen ((ULift.down : ULift ℝ → ℝ) ⁻¹' Set.Ico (1 : ℝ) 2) :=
by
  intro hopen
  have hpre :
      IsOpen (ULift.up ⁻¹' ((ULift.down : ULift ℝ → ℝ) ⁻¹' Set.Ico (1 : ℝ) 2)) :=
    (ULift.isOpen_iff (s := (ULift.down : ULift ℝ → ℝ) ⁻¹' Set.Ico (1 : ℝ) 2)).1 hopen
  have hopen' : IsOpen (Set.Ico (1 : ℝ) 2) := by
    simpa using! hpre
  exact not_isOpen_Ico (by norm_num : (1 : ℝ) < 2) hopen'

/- Helper for Proposition 1.35: the lifted `Ico (1,2)` is not closed. -/
lemma ulift_Ico_one_two_not_isClosed :
    ¬ IsClosed ((ULift.down : ULift ℝ → ℝ) ⁻¹' Set.Ico (1 : ℝ) 2) :=
by
  intro hclosed
  have hpre :
      IsClosed (ULift.up ⁻¹' ((ULift.down : ULift ℝ → ℝ) ⁻¹' Set.Ico (1 : ℝ) 2)) :=
    (ULift.isClosed_iff (s := (ULift.down : ULift ℝ → ℝ) ⁻¹' Set.Ico (1 : ℝ) 2)).1 hclosed
  have hpre_eq :
      (ULift.up ⁻¹' ((ULift.down : ULift ℝ → ℝ) ⁻¹' Set.Ico (1 : ℝ) 2)) =
        Set.Ico (1 : ℝ) 2 := by
    ext x
    rfl
  have hclosed' : IsClosed (Set.Ico (1 : ℝ) 2) := by
    rw [← hpre_eq]
    exact hpre
  have hle : (2 : ℝ) ≤ 1 := isClosed_Ico_iff.mp hclosed'
  norm_num at hle

/- Proposition 1.35 (Open and closed are not complementary notions): Let `(X,d)` be a metric space.
(1) There exist subsets of `X` that are both open and closed (e.g., `X` itself and `∅`).
(2) There may exist subsets of `X` that are neither open nor closed.
(3) A subset `E ⊆ X` is open iff its complement `X \ E` is closed.
In particular, knowing that a set is not open does not imply that it is closed, and vice versa. -/
lemma mem_closure_iff_forall_ball_inter_nonempty {X : Type*} [MetricSpace X] (s : Set X) (x : X) :
    x ∈ closure s ↔ ∀ r : ℝ, 0 < r → ((Metric.ball x r) ∩ s).Nonempty := by
  exact mem_closure_iff_nhds_basis' (Metric.nhds_basis_ball (x := x))

/- Every point of the interior set belongs to the set. -/
lemma mem_of_mem_interiorSet {X : Type*} [MetricSpace X] {E : Set X} {x0 : X} :
    x0 ∈ interiorSet E → x0 ∈ E := by
  exact (proposition_1_11 E).1 x0

/- Every point of the exterior set lies outside the set. -/
lemma mem_compl_of_mem_exteriorSet {X : Type*} [MetricSpace X] {E : Set X} {x0 : X} :
    x0 ∈ exteriorSet E → x0 ∉ E := by
  exact (proposition_1_11 E).2.1 x0

/- The interior and exterior sets are disjoint. -/
lemma interiorSet_inter_exteriorSet_eq_empty {X : Type*} [MetricSpace X] (E : Set X) :
    interiorSet E ∩ exteriorSet E = (∅ : Set X) := by
  exact (proposition_1_11 E).2.2.1

/- A point of the boundary set either belongs to the set or lies outside it. -/
lemma mem_or_not_mem_of_mem_boundarySet {X : Type*} [MetricSpace X] {E : Set X} {x0 : X} :
    x0 ∈ boundarySet E → (x0 ∈ E ∨ x0 ∉ E) := by
  exact (proposition_1_11 E).2.2.2 x0

/- The real number one is less than two. -/
lemma helperForProposition_1_12_one_lt_two : (1 : ℝ) < 2 := by
  norm_num

/- The interior of the real interval `[1,2)` is `(1,2)`. -/
lemma helperForProposition_1_12_interior_Ico :
    interior (Set.Ico (1 : ℝ) 2) = Set.Ioo (1 : ℝ) 2 := by
  exact interior_Ico

/- The interior of the complement of `[1,2)` is the union of the open rays below one and above two. -/
lemma helperForProposition_1_12_interior_compl_Ico :
    interior ((Set.Ico (1 : ℝ) 2)ᶜ) = Set.Iio (1 : ℝ) ∪ Set.Ioi (2 : ℝ) := by
  exact interior_compl_Ico (by norm_num)

/- The frontier of the real interval `[1,2)` consists of its endpoints. -/
lemma helperForProposition_1_12_frontier_Ico :
    frontier (Set.Ico (1 : ℝ) 2) = ({1, 2} : Set ℝ) := by
  exact frontier_Ico (by norm_num)

/- In a discrete metric space, every singleton contains a positive ball about its point. -/
lemma helperForProposition_1_13_exists_ball_subset_singleton
    {X : Type*} [MetricSpace X] [DiscreteTopology X] (x : X) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ ({x} : Set X) := by
  have hopen : IsOpen ({x} : Set X) := isOpen_discrete _
  have hopen' :
      ∀ y ∈ ({x} : Set X), ∃ r > 0, Metric.ball y r ⊆ ({x} : Set X) :=
    (Metric.isOpen_iff).1 hopen
  have hxmem : x ∈ ({x} : Set X) := by
    simp
  exact hopen' x hxmem

/- In a discrete metric space, every point of a set belongs to its interior set. -/
lemma helperForProposition_1_13_mem_interiorSet_of_mem
    {X : Type*} [MetricSpace X] [DiscreteTopology X] {E : Set X} {x : X} :
    x ∈ E → x ∈ interiorSet E := by
  intro hx
  simpa only [(proposition_1_13 E).1] using hx

/- In a discrete metric space, every point outside a set belongs to its exterior set. -/
lemma helperForProposition_1_13_mem_exteriorSet_of_mem_compl
    {X : Type*} [MetricSpace X] [DiscreteTopology X] {E : Set X} {x : X} :
    x ∈ Eᶜ → x ∈ exteriorSet E := by
  intro hx
  simpa only [(proposition_1_13 E).2.1] using hx

/- The boundary set of any subset of a discrete metric space is empty. -/
lemma helperForProposition_1_13_boundarySet_eq_empty
    {X : Type*} [MetricSpace X] [DiscreteTopology X] (E : Set X) :
    boundarySet E = (∅ : Set X) := by
  exact (proposition_1_13 E).2.2

/- Adherent points are precisely the points in the closure. -/
lemma helperForProposition_1_14_isAdherentPoint_iff_mem_closure
    {X : Type*} [MetricSpace X] (E : Set X) (x0 : X) :
    IsAdherentPoint E x0 ↔ x0 ∈ closure E := by
  exact isAdherentPoint_iff_mem_closure E x0

/- A point is adherent to a set exactly when it is an interior point or a boundary point. -/
lemma helperForProposition_1_14_adherent_iff_interior_or_boundary
    {X : Type*} [MetricSpace X] (E : Set X) (x0 : X) :
    IsAdherentPoint E x0 ↔ IsInteriorPoint E x0 ∨ IsBoundaryPoint E x0 := by
  exact (proposition_1_14 E x0).1

/- A point is adherent to a set exactly when a sequence in the set converges to it. -/
lemma helperForProposition_1_14_adherent_iff_exists_seq_tendsto
    {X : Type*} [MetricSpace X] (E : Set X) (x0 : X) :
    IsAdherentPoint E x0 ↔
      ∃ u : ℕ → X, (∀ n, u n ∈ E) ∧
        Filter.Tendsto u Filter.atTop (nhds x0) := by
  exact (proposition_1_14 E x0).2

/- The closure set is the complement of the exterior set. -/
lemma helperForTheorem_1_3_closureSet_eq_compl_exteriorSet
    {X : Type*} [MetricSpace X] (E : Set X) :
    closureSet E = (exteriorSet E)ᶜ := by
  exact (closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet E).2

/- The union of the interior and boundary sets is the complement of the exterior set. -/
lemma helperForTheorem_1_3_interiorSet_union_boundarySet_eq_compl_exteriorSet
    {X : Type*} [MetricSpace X] (E : Set X) :
    interiorSet E ∪ boundarySet E = (exteriorSet E)ᶜ := by
  have h := closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet E
  exact h.1.symm.trans h.2

/- The closure is the union of the interior and boundary and is the complement of the exterior. -/
lemma closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet'
    {X : Type*} [MetricSpace X] (E : Set X) :
    closureSet E = interiorSet E ∪ boundarySet E ∧
    closureSet E = (exteriorSet E)ᶜ := by
  exact closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet E

/- The universal and empty sets in a metric space are both open and closed. -/
lemma open_closed_univ_empty {X : Type*} [MetricSpace X] :
    IsOpen (Set.univ : Set X) ∧ IsClosed (Set.univ : Set X) ∧
    IsOpen (∅ : Set X) ∧ IsClosed (∅ : Set X) := by
  exact proposition_1_15

/- A set is open exactly when it equals its interior, or equivalently contains a positive ball about each of its points. -/
lemma helperForProposition_1_17_part_a {X : Type*} [MetricSpace X] (E : Set X) :
    (IsOpen E ↔ E = interior E) ∧
    (IsOpen E ↔ ∀ x ∈ E, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ E) := by
  exact (proposition_1_17.{_, 0, 0} (X := X)).1 E

/- A set is closed exactly when it contains its adherent points, or equivalently all limits of sequences in the set. -/
lemma helperForProposition_1_17_part_b {X : Type*} [MetricSpace X] (E : Set X) :
    (IsClosed E ↔ ∀ x, IsAdherentPoint E x → x ∈ E) ∧
    (IsClosed E ↔
      ∀ u : ℕ → X, (∀ n, u n ∈ E) →
        ∀ x, Filter.Tendsto u Filter.atTop (nhds x) → x ∈ E) := by
  exact (proposition_1_17.{_, 0, 0} (X := X)).2.1 E

/- Metric balls are open, closed balls and singletons are closed, and open and closed sets obey the complement and union-intersection laws. -/
lemma helperForProposition_1_17_parts_c_to_g {X : Type*} [MetricSpace X] :
    (∀ x0 : X, ∀ r : ℝ, 0 < r →
        IsOpen (Metric.ball x0 r) ∧ IsClosed (Metric.closedBall x0 r)) ∧
    (∀ x0 : X, IsClosed ({x0} : Set X)) ∧
    (∀ E : Set X, IsOpen E ↔ IsClosed (Eᶜ)) ∧
    (∀ n : ℕ, ∀ E : Fin n → Set X,
        (∀ i, IsOpen (E i)) → IsOpen (⋂ i, E i)) ∧
    (∀ n : ℕ, ∀ F : Fin n → Set X,
        (∀ i, IsClosed (F i)) → IsClosed (⋃ i, F i)) ∧
    (∀ {I : Type*} (E : I → Set X),
        (∀ i, IsOpen (E i)) → IsOpen (⋃ i, E i)) ∧
    (∀ {I : Type*} (F : I → Set X),
        (∀ i, IsClosed (F i)) → IsClosed (⋂ i, F i)) := by
  obtain ⟨_, _, hc, hd, he, hf1, hf2, hg1, hg2, _⟩ := proposition_1_17 (X := X)
  exact ⟨hc, hd, he, hf1, hf2, hg1, hg2⟩

/- The interior is the largest open subset and the closure is the smallest closed superset. -/
lemma helperForProposition_1_17_part_h {X : Type*} [MetricSpace X] (E : Set X) :
    IsOpen (interior E) ∧
    interior E ⊆ E ∧
    (∀ V, IsOpen V → V ⊆ E → V ⊆ interior E) ∧
    IsClosed (closure E) ∧
    E ⊆ closure E ∧
    (∀ K, IsClosed K → E ⊆ K → closure E ⊆ K) := by
  exact (proposition_1_17.{_, 0, 0} (X := X)).2.2.2.2.2.2.2.2.2 E

/- Open and closed subsets of a metric space satisfy the ball, limit, complement, union-intersection and extremal characterizations. -/
lemma proposition_1_17' {X : Type*} [MetricSpace X] :
    (∀ E : Set X,
        (IsOpen E ↔ E = interior E) ∧
        (IsOpen E ↔ ∀ x ∈ E, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ E)) ∧
    (∀ E : Set X,
        (IsClosed E ↔ ∀ x, IsAdherentPoint E x → x ∈ E) ∧
        (IsClosed E ↔
          ∀ u : ℕ → X, (∀ n, u n ∈ E) →
            ∀ x, Filter.Tendsto u Filter.atTop (nhds x) → x ∈ E)) ∧
    (∀ x0 : X, ∀ r : ℝ, 0 < r →
        IsOpen (Metric.ball x0 r) ∧ IsClosed (Metric.closedBall x0 r)) ∧
    (∀ x0 : X, IsClosed ({x0} : Set X)) ∧
    (∀ E : Set X, IsOpen E ↔ IsClosed (Eᶜ)) ∧
    (∀ n : ℕ, ∀ E : Fin n → Set X,
        (∀ i, IsOpen (E i)) → IsOpen (⋂ i, E i)) ∧
    (∀ n : ℕ, ∀ F : Fin n → Set X,
        (∀ i, IsClosed (F i)) → IsClosed (⋃ i, F i)) ∧
    (∀ {I : Type*} (E : I → Set X),
        (∀ i, IsOpen (E i)) → IsOpen (⋃ i, E i)) ∧
    (∀ {I : Type*} (F : I → Set X),
        (∀ i, IsClosed (F i)) → IsClosed (⋂ i, F i)) ∧
    (∀ E : Set X,
        IsOpen (interior E) ∧
        interior E ⊆ E ∧
        (∀ V, IsOpen V → V ⊆ E → V ⊆ interior E) ∧
        IsClosed (closure E) ∧
        E ⊆ closure E ∧
        (∀ K, IsClosed K → E ⊆ K → closure E ⊆ K)) := by
  exact proposition_1_17

/- The real interval `[1,2)` is not open. -/
lemma real_Ico_one_two_not_isOpen : ¬ IsOpen (Set.Ico (1 : ℝ) 2) := by
  exact not_isOpen_Ico (by norm_num)

/- The real interval `[1,2)` is not closed. -/
lemma real_Ico_one_two_not_isClosed : ¬ IsClosed (Set.Ico (1 : ℝ) 2) := by
  intro hclosed
  have hle : (2 : ℝ) ≤ 1 := isClosed_Ico_iff.mp hclosed
  norm_num at hle

end Section02
end Chap01
