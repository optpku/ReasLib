module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Sequences
public import ReasLib.Analysis.MetricSpace.Boundary
public import ReasLib.Topology.Order.Interval

@[expose] public section Chap01
section Section02

/- Definition 1.10 (Balls): Let `(X,d)` be a metric space, let `x0 ∈ X`, and let `r > 0`.
The (open) ball in `X` centered at `x0` with radius `r` is the set
`B_{(X,d)}(x0,r) = {x ∈ X : d(x,x0) < r}`. -/
#check (Metric.ball : {X : Type*} → [MetricSpace X] → X → ℝ → Set X)

section
variable {X : Type*} [MetricSpace X] (x0 x : X) (r : ℝ)

/- taoOpenBall: Membership in the open ball is the strict distance inequality. -/
#check (Metric.mem_ball : x ∈ Metric.ball x0 r ↔ dist x x0 < r)

end

/-- Definition 1.11 (Interior/exterior/boundary points): Let `(X,d)` be a metric space and `E ⊆ X`.
(1) `x ∈ X` is an interior point of `E` iff there exists `r > 0` with `B(x,r) ⊆ E`.
(2) `x ∈ X` is an exterior point of `E` iff there exists `r > 0` with `B(x,r) ⊆ Eᶜ`.
(3) `x ∈ X` is a boundary point of `E` iff for every `r > 0`, both `B(x,r) ∩ E ≠ ∅`
and `B(x,r) ∩ Eᶜ ≠ ∅`. -/
def IsInteriorPoint {X : Type*} [MetricSpace X] (E : Set X) (x : X) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ E

/-- A point is an exterior point of `E` if some positive ball around it is contained in `Eᶜ`. -/
def IsExteriorPoint {X : Type*} [MetricSpace X] (E : Set X) (x : X) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Eᶜ

/-- A point is a boundary point of `E` if every positive ball meets both `E` and `Eᶜ`. -/
def IsBoundaryPoint {X : Type*} [MetricSpace X] (E : Set X) (x : X) : Prop :=
  ∀ r : ℝ, 0 < r →
    ((Metric.ball x r) ∩ E).Nonempty ∧ ((Metric.ball x r) ∩ Eᶜ).Nonempty

/-- Interior points defined via balls coincide with membership in `interior`. -/
lemma isInteriorPoint_iff_mem_interior {X : Type*} [MetricSpace X] (E : Set X) (x : X) :
    IsInteriorPoint E x ↔ x ∈ interior E :=
by
  rw [mem_interior_iff_mem_nhds]
  simpa [IsInteriorPoint] using
    (Metric.mem_nhds_iff (x := x) (s := E)).symm

/-- Exterior points defined via balls coincide with membership in `interior` of the complement. -/
lemma isExteriorPoint_iff_mem_interior_compl {X : Type*} [MetricSpace X] (E : Set X) (x : X) :
    IsExteriorPoint E x ↔ x ∈ interior (Eᶜ) :=
by
  simpa [IsExteriorPoint, IsInteriorPoint] using
    (isInteriorPoint_iff_mem_interior (E := Eᶜ) (x := x))

section
variable {X : Type*} [MetricSpace X] (s : Set X) (x : X)

/- mem_closure_iff_forall_ball_inter_nonempty: Characterize closure via nonempty
intersections of all positive balls. -/
#check (mem_closure_iff_nhds_basis' (Metric.nhds_basis_ball (x := x)) :
  x ∈ closure s ↔ ∀ r : ℝ, 0 < r → (Metric.ball x r ∩ s).Nonempty)

end

/-- Boundary points are exactly those in the closures of the set and its complement. -/
lemma isBoundaryPoint_iff_mem_closure_inter_closure_compl {X : Type*} [MetricSpace X]
    (E : Set X) (x : X) :
    IsBoundaryPoint E x ↔ x ∈ closure E ∩ closure (Eᶜ) :=
by
  constructor
  · intro hx
    have hxE : x ∈ closure E := by
      apply (mem_closure_iff_nhds_basis' (t := E) (Metric.nhds_basis_ball (x := x))).2
      intro r hr
      exact (hx r hr).1
    have hxEc : x ∈ closure (Eᶜ) := by
      apply (mem_closure_iff_nhds_basis' (t := Eᶜ) (Metric.nhds_basis_ball (x := x))).2
      intro r hr
      exact (hx r hr).2
    exact ⟨hxE, hxEc⟩
  · intro hx
    rcases hx with ⟨hxE, hxEc⟩
    intro r hr
    have hE : ((Metric.ball x r) ∩ E).Nonempty :=
      (mem_closure_iff_nhds_basis' (t := E) (Metric.nhds_basis_ball (x := x))).1 hxE r hr
    have hEc : ((Metric.ball x r) ∩ Eᶜ).Nonempty :=
      (mem_closure_iff_nhds_basis' (t := Eᶜ) (Metric.nhds_basis_ball (x := x))).1 hxEc r hr
    exact ⟨hE, hEc⟩

section
variable {X : Type*} [MetricSpace X] (E : Set X) (x : X)

/- isBoundaryPoint_iff_mem_frontier: Boundary points defined via balls coincide
with membership in the frontier. -/
#check ((Metric.mem_frontier_iff_ball_intersects (A := E) (x := x)).symm :
  IsBoundaryPoint E x ↔ x ∈ frontier E)

end

/-- Definition 1.12 (Interior, exterior, boundary): Let `(X,d)` be a metric space and `E ⊆ X`.
(1) `x ∈ X` is an interior point of `E` iff there exists `r > 0` with `B(x,r) ⊆ E`.
(2) `x ∈ X` is an exterior point of `E` iff there exists `r > 0` with `B(x,r) ∩ E = ∅`.
(3) `x ∈ X` is a boundary point of `E` iff it is neither interior nor exterior.
The interior (resp. exterior, boundary) of `E` is the set of all interior (resp. exterior, boundary) points. -/
def interiorSet {X : Type*} [MetricSpace X] (E : Set X) : Set X :=
  {x | IsInteriorPoint E x}

/-- The exterior set of `E` as the set of exterior points. -/
def exteriorSet {X : Type*} [MetricSpace X] (E : Set X) : Set X :=
  {x | IsExteriorPoint E x}

/-- The boundary set of `E` as the set of points that are neither interior nor exterior. -/
def boundarySet {X : Type*} [MetricSpace X] (E : Set X) : Set X :=
  {x | ¬ IsInteriorPoint E x ∧ ¬ IsExteriorPoint E x}

/-- The book's interior set agrees with `interior`. -/
lemma interiorSet_eq_interior {X : Type*} [MetricSpace X] (E : Set X) :
    interiorSet E = interior E :=
by
  ext x
  simpa [interiorSet] using (isInteriorPoint_iff_mem_interior (E := E) (x := x))

/-- The book's exterior set agrees with `interior (Eᶜ)`. -/
lemma exteriorSet_eq_interior_compl {X : Type*} [MetricSpace X] (E : Set X) :
    exteriorSet E = interior (Eᶜ) :=
by
  ext x
  simpa [exteriorSet] using
    (isExteriorPoint_iff_mem_interior_compl (E := E) (x := x))

/-- The book's boundary set agrees with `frontier`. -/
lemma boundarySet_eq_frontier {X : Type*} [MetricSpace X] (E : Set X) :
    boundarySet E = frontier E :=
by
  ext x
  simp [boundarySet, frontier_eq_inter_compl_interior, isInteriorPoint_iff_mem_interior,
    isExteriorPoint_iff_mem_interior_compl]

/-- Proposition 1.11: Let `(X,d)` be a metric space and `E ⊆ X`. Define
`int(E) = {x ∈ X : ∃ r > 0, B(x,r) ⊆ E}`, `ext(E) = int(X \ E)`, and
`∂E = X \ (int(E) ∪ ext(E))`, where `B(x,r) = {y ∈ X : d(x,y) < r}`. Then:
(1) If `x0 ∈ int(E)`, then `x0 ∈ E`.
(2) If `x0 ∈ ext(E)`, then `x0 ∉ E`.
(3) `int(E) ∩ ext(E) = ∅`.
(4) If `x0 ∈ ∂E`, then it is possible that `x0 ∈ E` and it is possible that `x0 ∉ E`. -/
lemma proposition_1_11 {X : Type*} [MetricSpace X] (E : Set X) :
    (∀ x0, x0 ∈ interiorSet E → x0 ∈ E) ∧
    (∀ x0, x0 ∈ exteriorSet E → x0 ∉ E) ∧
    (interiorSet E ∩ exteriorSet E = (∅ : Set X)) ∧
    (∀ x0, x0 ∈ boundarySet E → (x0 ∈ E ∨ x0 ∉ E)) :=
by
  refine And.intro ?h1 ?hrest
  · intro x0 hx0
    rcases hx0 with ⟨r, hrpos, hsubset⟩
    have hxball : x0 ∈ Metric.ball x0 r := Metric.mem_ball_self hrpos
    exact hsubset hxball
  · refine And.intro ?h2 ?hrest2
    · intro x0 hx0
      rcases hx0 with ⟨r, hrpos, hsubset⟩
      have hxball : x0 ∈ Metric.ball x0 r := Metric.mem_ball_self hrpos
      have hxcompl : x0 ∈ Eᶜ := hsubset hxball
      simpa using hxcompl
    · refine And.intro ?h3 ?h4
      · ext x
        constructor
        · intro hx
          rcases hx with ⟨hxI, hxE⟩
          rcases hxI with ⟨rI, hrIpos, hI⟩
          rcases hxE with ⟨rE, hrEpos, hE⟩
          have hxballI : x ∈ Metric.ball x rI := Metric.mem_ball_self hrIpos
          have hxballE : x ∈ Metric.ball x rE := Metric.mem_ball_self hrEpos
          have hxmem : x ∈ E := hI hxballI
          have hxnot : x ∈ Eᶜ := hE hxballE
          have hxnot' : x ∉ E := by
            simpa using hxnot
          exact (hxnot' hxmem).elim
        · intro hx
          cases hx
      · intro x0 hx0
        classical
        exact Classical.em (x0 ∈ E)

/-- Proposition 1.12: Let `E = [1,2) ⊆ ℝ` with the standard metric. Then
`interior E = (1,2)`, `interior (Eᶜ) = (-∞,1) ∪ (2,∞)`, and `frontier E = {1,2}`.
In particular, `1 ∈ E ∩ frontier E` and `2 ∈ frontier E \ E`. -/
lemma real_Ico_interior_exterior_boundary :
    let E : Set ℝ := Set.Ico (1 : ℝ) 2
    ; interior E = Set.Ioo (1 : ℝ) 2 ∧
      interior (Eᶜ) = Set.Iio (1 : ℝ) ∪ Set.Ioi (2 : ℝ) ∧
      frontier E = ({1, 2} : Set ℝ) ∧
      (1 : ℝ) ∈ E ∩ frontier E ∧
      (2 : ℝ) ∈ frontier E \ E :=
by
  classical
  dsimp
  constructor
  · exact (interior_Ico (a := (1 : ℝ)) (b := 2))
  · constructor
    · exact (interior_compl_Ico (a := (1 : ℝ)) (b := 2) (by norm_num))
    · constructor
      · exact (frontier_Ico (a := (1 : ℝ)) (b := 2) (by norm_num))
      · constructor
        · rw [(frontier_Ico (a := (1 : ℝ)) (b := 2) (by norm_num))]
          simp
        · rw [(frontier_Ico (a := (1 : ℝ)) (b := 2) (by norm_num))]
          simp

/-- Proposition 1.13: Let `X` be a set equipped with the discrete metric `d_disc` with
`d_disc(x,y)=0` if `x=y` and `d_disc(x,y)=1` if `x≠y`. For every `E ⊆ X`,
`int(E)=E`, `ext(E)=X \ E`, and `∂E=∅`. -/
lemma proposition_1_13 {X : Type*} [MetricSpace X] [DiscreteTopology X] (E : Set X) :
    interiorSet E = E ∧ exteriorSet E = Eᶜ ∧ boundarySet E = (∅ : Set X) :=
by
  rw [interiorSet_eq_interior, exteriorSet_eq_interior_compl, boundarySet_eq_frontier]
  have hE : interior E = E := (isOpen_discrete E).interior_eq
  have hEc : interior (Eᶜ) = Eᶜ := (isOpen_discrete (Eᶜ)).interior_eq
  refine ⟨hE, hEc, ?_⟩
  rw [frontier, closure_discrete, hE, Set.diff_self]

/-- Definition 1.13 (Closure): Let `(X,d)` be a metric space and `E ⊆ X`.
A point `x ∈ X` is an adherent point of `E` iff for every `r > 0`,
`B(x,r) ∩ E ≠ ∅`, where `B(x,r) = {y ∈ X : d(x,y) < r}`.
The closure `\overline{E}` is the set of all adherent points:
`\overline{E} = {x ∈ X : ∀ r > 0, B(x,r) ∩ E ≠ ∅}`. -/
def closureSet {X : Type*} [MetricSpace X] (E : Set X) : Set X :=
  {x | ∀ r : ℝ, 0 < r → (Metric.ball x r ∩ E).Nonempty}

/-- A point is adherent to `E` if every positive ball around it meets `E`. -/
def IsAdherentPoint {X : Type*} [MetricSpace X] (E : Set X) (x : X) : Prop :=
  ∀ r : ℝ, 0 < r → (Metric.ball x r ∩ E).Nonempty

/-- Adherent points coincide with membership in `closure`. -/
lemma isAdherentPoint_iff_mem_closure {X : Type*} [MetricSpace X] (E : Set X) (x : X) :
    IsAdherentPoint E x ↔ x ∈ closure E :=
by
  simpa [IsAdherentPoint] using
    (mem_closure_iff_nhds_basis' (t := E) (Metric.nhds_basis_ball (x := x))).symm

/-- The closure of `E` as the set of adherent points. -/
lemma closureSet_eq_setOf_isAdherentPoint {X : Type*} [MetricSpace X] (E : Set X) :
    closureSet E = {x | IsAdherentPoint E x} :=
by
  rfl

/-- The book's closure set agrees with `closure`. -/
lemma closureSet_eq_closure {X : Type*} [MetricSpace X] (E : Set X) :
    closureSet E = closure E :=
by
  ext x
  constructor
  · intro hx
    have hx' : IsAdherentPoint E x := by
      simpa [closureSet, IsAdherentPoint] using hx
    exact (isAdherentPoint_iff_mem_closure (E := E) (x := x)).1 hx'
  · intro hx
    have hx' : IsAdherentPoint E x :=
      (isAdherentPoint_iff_mem_closure (E := E) (x := x)).2 hx
    simpa [closureSet, IsAdherentPoint] using hx'

/-- Proposition 1.14: Let `(X,d)` be a metric space, `E ⊆ X`, and `x0 ∈ X`.
The following are equivalent: (a) `x0` is adherent to `E`, i.e., every `r > 0`
has `B(x0,r) ∩ E ≠ ∅`; (b) `x0` is either an interior point of `E` or a boundary
point of `E`; (c) there exists a sequence `(x_n)` in `E` with `x_n → x0`. -/
lemma proposition_1_14 {X : Type*} [MetricSpace X] (E : Set X) (x0 : X) :
    (IsAdherentPoint E x0 ↔ IsInteriorPoint E x0 ∨ IsBoundaryPoint E x0) ∧
    (IsAdherentPoint E x0 ↔
      ∃ u : ℕ → X, (∀ n, u n ∈ E) ∧
        Filter.Tendsto u Filter.atTop (nhds x0)) :=
by
  constructor
  · rw [isAdherentPoint_iff_mem_closure, isInteriorPoint_iff_mem_interior,
      IsBoundaryPoint, ← Metric.mem_frontier_iff_ball_intersects,
      closure_eq_interior_union_frontier]
    rfl
  · rw [isAdherentPoint_iff_mem_closure]
    exact mem_closure_iff_seq_limit

/-- Theorem 1.3: Let `(X,d)` be a metric space and `E ⊆ X`. Define
`int(E) = {x ∈ X : ∃ r > 0, B(x,r) ⊆ E}`, `ext(E) = int(X \ E)`,
`∂E = X \ (int(E) ∪ ext(E))`, and
`\overline{E} = {x ∈ X : ∀ r > 0, B(x,r) ∩ E ≠ ∅}`.
Then `\overline{E} = int(E) ∪ ∂E = X \ ext(E)`. -/
theorem closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet
    {X : Type*} [MetricSpace X] (E : Set X) :
    closureSet E = interiorSet E ∪ boundarySet E ∧
    closureSet E = (exteriorSet E)ᶜ :=
by
  rw [closureSet_eq_closure, interiorSet_eq_interior, boundarySet_eq_frontier,
    exteriorSet_eq_interior_compl]
  exact ⟨closure_eq_interior_union_frontier E, closure_eq_compl_interior_compl⟩

/-- Definition 1.14 (Open and closed sets): Let `(X,d)` be a metric space and `E ⊆ X`.
The set `E` is called closed if `∂E ⊆ E`. The set `E` is called open if `∂E ∩ E = ∅`. -/
def IsClosedSet {X : Type*} [MetricSpace X] (E : Set X) : Prop :=
  frontier E ⊆ E

/-- A set is open in the book's sense if its frontier is disjoint from it. -/
def IsOpenSet {X : Type*} [MetricSpace X] (E : Set X) : Prop :=
  frontier E ∩ E = (∅ : Set X)

/-- The book's closed-set predicate is equivalent to `IsClosed`. -/
lemma isClosedSet_iff_isClosed {X : Type*} [MetricSpace X] (E : Set X) :
    IsClosedSet E ↔ IsClosed E :=
by
  simpa [IsClosedSet] using (frontier_subset_iff_isClosed (s := E))

/-- The book's open-set predicate is equivalent to `IsOpen`. -/
lemma isOpenSet_iff_isOpen {X : Type*} [MetricSpace X] (E : Set X) :
    IsOpenSet E ↔ IsOpen E :=
by
  simpa [IsOpenSet, Set.disjoint_iff_inter_eq_empty] using
    (disjoint_frontier_iff_isOpen (s := E))

/-- Proposition 1.15: Let `(X,d)` be a metric space. Then `X` and `∅` are both open and closed
subsets of `X`. -/
lemma proposition_1_15 {X : Type*} [MetricSpace X] :
    IsOpen (Set.univ : Set X) ∧ IsClosed (Set.univ : Set X) ∧
    IsOpen (∅ : Set X) ∧ IsClosed (∅ : Set X) :=
by
  constructor
  · exact isOpen_univ
  · constructor
    · exact isClosed_univ
    · constructor
      · exact isOpen_empty
      · exact isClosed_empty

/-- Proposition 1.16: Let `(X, d_disc)` be a set equipped with the discrete metric
`d_disc(x,y)=0` if `x=y` and `d_disc(x,y)=1` if `x≠y`. Then every subset `E ⊆ X` is
open and closed in the metric topology induced by `d_disc`. -/
lemma proposition_1_16 {X : Type*} [MetricSpace X] [DiscreteTopology X] (E : Set X) :
    IsOpen E ∧ IsClosed E :=
by
  constructor
  · simpa using (isOpen_discrete (s := E))
  · simpa using (isClosed_discrete (s := E))

/-- Proposition 1.17 (Basic properties of open and closed sets): Let `(X,d)` be a metric space.
(a) For `E ⊆ X`, `E` is open iff `E = int(E)`; equivalently, `E` is open iff for every `x ∈ E`
there exists `r > 0` such that `B(x,r) ⊆ E`.
(b) For `E ⊆ X`, `E` is closed iff it contains all its adherent points; equivalently, `E` is closed
iff every convergent sequence in `E` has its limit in `E`.
(c) For `x0 ∈ X` and `r > 0`, `B(x0,r)` is open and `{x ∈ X : d(x,x0) ≤ r}` is closed.
(d) For `x0 ∈ X`, the singleton `{x0}` is closed.
(e) For `E ⊆ X`, `E` is open iff `X \ E` is closed.
(f) Finite intersections of open sets are open; finite unions of closed sets are closed.
(g) Arbitrary unions of open sets are open; arbitrary intersections of closed sets are closed.
(h) For `E ⊆ X`, `int(E)` is the largest open set contained in `E`, and `\overline{E}` is the
smallest closed set containing `E`. -/
lemma proposition_1_17 {X : Type*} [MetricSpace X] :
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
        (∀ K, IsClosed K → E ⊆ K → closure E ⊆ K)) :=
by
  refine And.intro ?hA ?hrest
  · intro E
    constructor
    · simpa [eq_comm] using (interior_eq_iff_isOpen (s := E)).symm
    · simpa using (Metric.isOpen_iff (s := E))
  · refine And.intro ?hB ?hrest2
    · intro E
      constructor
      · constructor
        · intro hClosed x hx
          have hxcl :
              x ∈ closure E :=
            (isAdherentPoint_iff_mem_closure
              (E := E) (x := x)).1 hx
          have hsubset : closure E ⊆ E :=
            (closure_subset_iff_isClosed (s := E)).2 hClosed
          exact hsubset hxcl
        · intro h
          have hsubset : closure E ⊆ E := by
            intro x hxcl
            have hxad :
                IsAdherentPoint E x :=
              (isAdherentPoint_iff_mem_closure
                (E := E) (x := x)).2 hxcl
            exact h x hxad
          exact (closure_subset_iff_isClosed (s := E)).1 hsubset
      · constructor
        · intro hClosed u hu x hx
          have hEvent : ∀ᶠ n in Filter.atTop, u n ∈ E :=
            Filter.Eventually.of_forall hu
          exact IsClosed.mem_of_tendsto hClosed hx hEvent
        · intro hseq
          have hsubset : closure E ⊆ E := by
            intro x hxcl
            rcases (mem_closure_iff_seq_limit).1 hxcl with ⟨u, hu, hx⟩
            exact hseq u hu x hx
          exact (closure_subset_iff_isClosed (s := E)).1 hsubset
    · refine And.intro ?hc ?hrest3
      · intro x0 r hr
        constructor
        · exact Metric.isOpen_ball
        · exact Metric.isClosed_closedBall
      · refine And.intro ?hd ?hrest4
        · intro x0
          simpa using (isClosed_singleton : IsClosed ({x0} : Set X))
        · refine And.intro ?he ?hrest5
          · intro E
            simpa using (isOpen_compl_iff (s := Eᶜ))
          · refine And.intro ?hf1 ?hrest6
            · intro n E hE
              exact isOpen_iInter_of_finite hE
            · refine And.intro ?hf2 ?hrest7
              · intro n F hF
                exact isClosed_iUnion_of_finite hF
              · refine And.intro ?hg1 ?hrest8
                · intro I E hE
                  exact isOpen_iUnion hE
                · refine And.intro ?hg2 ?hrest9
                  · intro I F hF
                    exact isClosed_iInter hF
                  · intro E
                    constructor
                    · exact isOpen_interior
                    · constructor
                      · exact interior_subset
                      · constructor
                        · intro V hVopen hVsub
                          exact interior_maximal hVsub hVopen
                        · constructor
                          · exact isClosed_closure
                          · constructor
                            · exact subset_closure
                            · intro K hK hEsub
                              exact closure_minimal hEsub hK

/-- Helper for Proposition 1.35: the lifted `Ico (1,2)` is not open. -/
private lemma ulift_Ico_one_two_not_isOpen :
    ¬ IsOpen ((ULift.down : ULift ℝ → ℝ) ⁻¹' Set.Ico (1 : ℝ) 2) :=
by
  intro hopen
  have hpre :
      IsOpen (ULift.up ⁻¹' ((ULift.down : ULift ℝ → ℝ) ⁻¹' Set.Ico (1 : ℝ) 2)) :=
    (ULift.isOpen_iff (s := (ULift.down : ULift ℝ → ℝ) ⁻¹' Set.Ico (1 : ℝ) 2)).1 hopen
  have hopen' : IsOpen (Set.Ico (1 : ℝ) 2) := by
    simpa using! hpre
  exact not_isOpen_Ico (by norm_num : (1 : ℝ) < 2) hopen'

/-- Helper for Proposition 1.35: the lifted `Ico (1,2)` is not closed. -/
private lemma ulift_Ico_one_two_not_isClosed :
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

/-- Proposition 1.35 (Open and closed are not complementary notions): Let `(X,d)` be a metric space.
(1) There exist subsets of `X` that are both open and closed (e.g., `X` itself and `∅`).
(2) There may exist subsets of `X` that are neither open nor closed.
(3) A subset `E ⊆ X` is open iff its complement `X \ E` is closed.
In particular, knowing that a set is not open does not imply that it is closed, and vice versa. -/
lemma proposition_1_35 :
    (∀ {X : Type*} [MetricSpace X], IsOpen (Set.univ : Set X) ∧ IsClosed (Set.univ : Set X) ∧
      IsOpen (∅ : Set X) ∧ IsClosed (∅ : Set X)) ∧
    (∃ (X : Type*), ∃ h : MetricSpace X, ∃ E : Set X, ¬ IsOpen E ∧ ¬ IsClosed E) ∧
    (∀ {X : Type*} [MetricSpace X], ∀ E : Set X, IsOpen E ↔ IsClosed (Eᶜ)) :=
by
  constructor
  · intro X
    intro inst
    constructor
    · exact isOpen_univ
    · constructor
      · exact isClosed_univ
      · constructor
        · exact isOpen_empty
        · exact isClosed_empty
  · constructor
    · refine ⟨ULift ℝ, inferInstance,
        (ULift.down : ULift ℝ → ℝ) ⁻¹' Set.Ico (1 : ℝ) 2, ?_, ?_⟩
      · exact ulift_Ico_one_two_not_isOpen
      · exact ulift_Ico_one_two_not_isClosed
    · intro X
      intro inst
      intro E
      simpa using (isClosed_compl_iff (s := E)).symm

section
variable {X : Type*} [MetricSpace X] {E : Set X} {x0 : X}

/- mem_of_mem_interiorSet: Every point of the interior set belongs to the set. -/
#check ((proposition_1_11 E).1 x0 :
    x0 ∈ interiorSet E → x0 ∈ E)

end

section
variable {X : Type*} [MetricSpace X] {E : Set X} {x0 : X}

/- mem_compl_of_mem_exteriorSet: Every point of the exterior set lies outside the set. -/
#check ((proposition_1_11 E).2.1 x0 :
    x0 ∈ exteriorSet E → x0 ∉ E)

end

section
variable {X : Type*} [MetricSpace X] (E : Set X)

/- interiorSet_inter_exteriorSet_eq_empty: The interior and exterior sets are disjoint. -/
#check ((proposition_1_11 E).2.2.1 :
    interiorSet E ∩ exteriorSet E = (∅ : Set X))

end

section
variable {X : Type*} [MetricSpace X] {E : Set X} {x0 : X}

/- mem_or_not_mem_of_mem_boundarySet: A point of the boundary set either belongs to the set or lies outside it. -/
#check ((proposition_1_11 E).2.2.2 x0 :
    x0 ∈ boundarySet E → (x0 ∈ E ∨ x0 ∉ E))

end

/- helperForProposition_1_12_one_lt_two: The real number one is less than two. -/
#check (one_lt_two :
    (1 : ℝ) < 2)

/- helperForProposition_1_12_interior_Ico: The interior of the real interval `[1,2)` is `(1,2)`. -/
#check (interior_Ico :
    interior (Set.Ico (1 : ℝ) 2) = Set.Ioo (1 : ℝ) 2)

/- helperForProposition_1_12_interior_compl_Ico: The interior of the complement of `[1,2)` is the union of the open rays below one and above two. -/
#check (interior_compl_Ico (ne_of_lt (one_lt_two : (1 : ℝ) < 2)) :
    interior ((Set.Ico (1 : ℝ) 2)ᶜ) = Set.Iio (1 : ℝ) ∪ Set.Ioi (2 : ℝ))

/- helperForProposition_1_12_frontier_Ico: The frontier of the real interval `[1,2)` consists of its endpoints. -/
#check (frontier_Ico (one_lt_two : (1 : ℝ) < 2) :
    frontier (Set.Ico (1 : ℝ) 2) = ({1, 2} : Set ℝ))

section
variable {X : Type*} [MetricSpace X] [DiscreteTopology X] (x : X)

/- helperForProposition_1_13_exists_ball_subset_singleton: In a discrete metric space, every singleton contains a positive ball about its point. -/
#check ((Metric.mem_nhds_iff (x := x) (s := ({x} : Set X))).mp
    ((isOpen_discrete ({x} : Set X)).mem_nhds (Set.mem_singleton x)) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ ({x} : Set X))

end

section
variable {X : Type*} [MetricSpace X] [DiscreteTopology X] {E : Set X} {x : X}

/- helperForProposition_1_13_mem_interiorSet_of_mem: In a discrete metric space, every point of a set belongs to its interior set. -/
#check ((Set.ext_iff.mp (proposition_1_13 E).1 x).mpr :
    x ∈ E → x ∈ interiorSet E)

end

section
variable {X : Type*} [MetricSpace X] [DiscreteTopology X] {E : Set X} {x : X}

/- helperForProposition_1_13_mem_exteriorSet_of_mem_compl: In a discrete metric space, every point outside a set belongs to its exterior set. -/
#check ((Set.ext_iff.mp (proposition_1_13 E).2.1 x).mpr :
    x ∈ Eᶜ → x ∈ exteriorSet E)

end

section
variable {X : Type*} [MetricSpace X] [DiscreteTopology X] (E : Set X)

/- helperForProposition_1_13_boundarySet_eq_empty: The boundary set of any subset of a discrete metric space is empty. -/
#check ((proposition_1_13 E).2.2 :
    boundarySet E = (∅ : Set X))

end

section
variable {X : Type*} [MetricSpace X] (E : Set X) (x0 : X)

/- helperForProposition_1_14_isAdherentPoint_iff_mem_closure: Adherent points are precisely the points in the closure. -/
#check (isAdherentPoint_iff_mem_closure E x0 :
    IsAdherentPoint E x0 ↔ x0 ∈ closure E)

end

section
variable {X : Type*} [MetricSpace X] (E : Set X) (x0 : X)

/- helperForProposition_1_14_adherent_iff_interior_or_boundary: A point is adherent to a set exactly when it is an interior point or a boundary point. -/
#check ((proposition_1_14 E x0).1 :
    IsAdherentPoint E x0 ↔ IsInteriorPoint E x0 ∨ IsBoundaryPoint E x0)

end

section
variable {X : Type*} [MetricSpace X] (E : Set X) (x0 : X)

/- helperForProposition_1_14_adherent_iff_exists_seq_tendsto: A point is adherent to a set exactly when a sequence in the set converges to it. -/
#check ((proposition_1_14 E x0).2 :
    IsAdherentPoint E x0 ↔
      ∃ u : ℕ → X, (∀ n, u n ∈ E) ∧
        Filter.Tendsto u Filter.atTop (nhds x0))

end

section
variable {X : Type*} [MetricSpace X] (E : Set X)

/- helperForTheorem_1_3_closureSet_eq_compl_exteriorSet: The closure set is the complement of the exterior set. -/
#check ((closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet E).2 :
    closureSet E = (exteriorSet E)ᶜ)

end

section
variable {X : Type*} [MetricSpace X] (E : Set X)

/- helperForTheorem_1_3_interiorSet_union_boundarySet_eq_compl_exteriorSet: The union of the interior and boundary sets is the complement of the exterior set. -/
#check ((closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet E).1.symm.trans
    (closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet E).2 :
    interiorSet E ∪ boundarySet E = (exteriorSet E)ᶜ)

end

section
variable {X : Type*} [MetricSpace X] (E : Set X)

/- closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet': The closure is the union of the interior and boundary and is the complement of the exterior. -/
#check (closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet E :
    closureSet E = interiorSet E ∪ boundarySet E ∧
    closureSet E = (exteriorSet E)ᶜ)

end

section
variable {X : Type*} [MetricSpace X]

/- open_closed_univ_empty: The universal and empty sets in a metric space are both open and closed. -/
#check (proposition_1_15 (X := X) :
    IsOpen (Set.univ : Set X) ∧ IsClosed (Set.univ : Set X) ∧
    IsOpen (∅ : Set X) ∧ IsClosed (∅ : Set X))

end

section
variable {X : Type*} [MetricSpace X] (E : Set X)

/- helperForProposition_1_17_part_a: A set is open exactly when it equals its interior, or equivalently contains a positive ball about each of its points. -/
#check ((proposition_1_17.{_, 0, 0} (X := X)).1 E :
    (IsOpen E ↔ E = interior E) ∧
    (IsOpen E ↔ ∀ x ∈ E, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ E))

end

section
variable {X : Type*} [MetricSpace X] (E : Set X)

/- helperForProposition_1_17_part_b: A set is closed exactly when it contains its adherent points, or equivalently all limits of sequences in the set. -/
#check ((proposition_1_17.{_, 0, 0} (X := X)).2.1 E :
    (IsClosed E ↔ ∀ x, IsAdherentPoint E x → x ∈ E) ∧
    (IsClosed E ↔
      ∀ u : ℕ → X, (∀ n, u n ∈ E) →
        ∀ x, Filter.Tendsto u Filter.atTop (nhds x) → x ∈ E))

end

section
variable {X : Type*} [MetricSpace X]

/- helperForProposition_1_17_parts_c_to_g: Metric balls are open, closed balls and singletons are closed, and open and closed sets obey the complement and union-intersection laws. -/
#check (⟨(proposition_1_17 (X := X)).2.2.1,
    (proposition_1_17 (X := X)).2.2.2.1,
    (proposition_1_17 (X := X)).2.2.2.2.1,
    (proposition_1_17 (X := X)).2.2.2.2.2.1,
    (proposition_1_17 (X := X)).2.2.2.2.2.2.1,
    (proposition_1_17 (X := X)).2.2.2.2.2.2.2.1,
    (proposition_1_17 (X := X)).2.2.2.2.2.2.2.2.1⟩ :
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
        (∀ i, IsClosed (F i)) → IsClosed (⋂ i, F i)))

end

section
variable {X : Type*} [MetricSpace X] (E : Set X)

/- helperForProposition_1_17_part_h: The interior is the largest open subset and the closure is the smallest closed superset. -/
#check ((proposition_1_17.{_, 0, 0} (X := X)).2.2.2.2.2.2.2.2.2 E :
    IsOpen (interior E) ∧
    interior E ⊆ E ∧
    (∀ V, IsOpen V → V ⊆ E → V ⊆ interior E) ∧
    IsClosed (closure E) ∧
    E ⊆ closure E ∧
    (∀ K, IsClosed K → E ⊆ K → closure E ⊆ K))

end

section
variable {X : Type*} [MetricSpace X]

/- proposition_1_17': Open and closed subsets of a metric space satisfy the ball, limit, complement, union-intersection and extremal characterizations. -/
#check (proposition_1_17 (X := X) :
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
        (∀ K, IsClosed K → E ⊆ K → closure E ⊆ K)))

end

/- real_Ico_one_two_not_isOpen: The real interval `[1,2)` is not open. -/
#check (not_isOpen_Ico (one_lt_two : (1 : ℝ) < 2) :
    ¬ IsOpen (Set.Ico (1 : ℝ) 2))

/- real_Ico_one_two_not_isClosed: The real interval `[1,2)` is not closed. -/
#check (mt isClosed_Ico_iff.mp (not_le_of_gt (one_lt_two : (1 : ℝ) < 2)) :
    ¬ IsClosed (Set.Ico (1 : ℝ) 2))

end Section02
end Chap01
