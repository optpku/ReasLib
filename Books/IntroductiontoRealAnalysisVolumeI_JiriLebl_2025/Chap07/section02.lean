module

public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import ReasLib.Analysis.MetricSpace.Boundary
public import ReasLib.Topology.Connected
public import ReasLib.Topology.Order.Interval

@[expose] public section

section Chap07
section Section02

section

variable {X : Type*} [PseudoMetricSpace X] (x : X) (δ : ℝ)

/- Definition 7.2.1. In a metric space `(X, d)`, the open ball (ball) of radius
`δ > 0` around `x` is `B(x, δ) = { y ∈ X | d(x, y) < δ }`, and the closed ball is
`C(x, δ) = { y ∈ X | d(x, y) ≤ δ }`. -/
#check (Metric.ball x δ : Set X)

/- Closed ball with center `x` and radius `δ`. -/
#check (Metric.closedBall x δ : Set X)

end

section

variable (x δ : ℝ)

/- Example 7.2.2. In `ℝ` with its usual metric, the open ball `B(x, δ)` of
radius `δ > 0` around `x` is the open interval `(x - δ, x + δ)`, and the closed
ball `C(x, δ)` is the closed interval `[x - δ, x + δ]`. -/
#check (Real.ball_eq_Ioo x δ : Metric.ball x δ = Set.Ioo (x - δ) (x + δ))

#check (Real.closedBall_eq_Icc (x := x) (r := δ) : Metric.closedBall x δ = Set.Icc (x - δ) (x + δ))

end

private lemma mem_unitInterval_ball_half_iff
    (y : { y : ℝ // y ∈ Set.Icc (0 : ℝ) 1 }) :
    y ∈ Metric.ball
        (x :=
            (⟨0, by
              constructor <;> norm_num⟩ :
            { y : ℝ // y ∈ Set.Icc (0 : ℝ) 1 }))
        (1 / 2 : ℝ) ↔
      (y : ℝ) < (1 / 2 : ℝ) := by
  change dist (y : ℝ) (0 : ℝ) < (1 / 2 : ℝ) ↔ (y : ℝ) < (1 / 2 : ℝ)
  have hy_nonneg : 0 ≤ (y : ℝ) := (y.property).1
  simp [abs_of_nonneg hy_nonneg]

/-- Example 7.2.3. In the subspace `[0, 1] ⊆ ℝ`, the open ball of radius
`1/2` around `0` consists of those points of `[0, 1]` whose underlying real
coordinate is `< 1/2`, so it differs from the ambient ball
`(-1/2, 1/2) ⊆ ℝ`. -/
lemma unitInterval_ball_half :
    Metric.ball
        (x :=
          (⟨0, by
            constructor <;> norm_num⟩ :
            { y : ℝ // y ∈ Set.Icc (0 : ℝ) 1 }))
        (1 / 2 : ℝ) =
      { y : { y : ℝ // y ∈ Set.Icc (0 : ℝ) 1 } |
        (y : ℝ) < (1 / 2 : ℝ) } := by
  ext y
  exact mem_unitInterval_ball_half_iff (y := y)

/-- Definition 7.2.4. In a metric space `(X, d)`, a subset `V ⊆ X` is open if
for every `x ∈ V` there exists `δ > 0` such that the ball `B(x, δ)` is contained
in `V`. A subset `E ⊆ X` is closed if its complement `X \ E` is open. If `x ∈ V`
and `V` is open, then `V` is an open (or simply a) neighborhood of `x`. -/
def IsOpenMetric {X : Type*} [PseudoMetricSpace X] (V : Set X) : Prop :=
  ∀ x ∈ V, ∃ δ > 0, Metric.ball x δ ⊆ V

/-- A set is closed in the metric sense if its complement is open. -/
def IsClosedMetric {X : Type*} [PseudoMetricSpace X] (E : Set X) : Prop :=
  IsOpenMetric (Eᶜ)

/-- The book's notion of an open set agrees with the topological notion coming
from the metric space structure. -/
theorem isOpenMetric_iff_isOpen {X : Type*} [PseudoMetricSpace X] (V : Set X) :
    IsOpenMetric V ↔ IsOpen V := by
  simpa [IsOpenMetric] using (Metric.isOpen_iff (s := V)).symm

/-- The book's notion of a closed set agrees with `IsClosed`. -/
theorem isClosedMetric_iff_isClosed {X : Type*} [PseudoMetricSpace X]
    (E : Set X) :
    IsClosedMetric E ↔ IsClosed E := by
  simpa [IsClosedMetric] using
    (isOpenMetric_iff_isOpen (V := Eᶜ)).trans (isOpen_compl_iff (s := E))

/- Convert the metric openness predicate with isOpenMetric_iff_isOpen before applying this criterion. -/
/- An open set in the metric sense is a neighborhood of each of its points. -/
#check (IsOpen.mem_nhds : ∀ {X : Type*} [PseudoMetricSpace X] {V : Set X} {x : X},
  IsOpen V → x ∈ V → V ∈ nhds x)

/- Example 7.2.5. Basic examples of open and closed subsets of `ℝ` and
singletons in metric spaces: `(0, ∞)` is open; `[0, ∞)` is closed; `[0, 1)` is
neither open nor closed; singletons are closed in any metric space, but need
not be open (e.g. `{0} ⊂ ℝ`), while in a one-point metric space `{x}` is open. -/
#check (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ)))

#check (isClosed_Ici : IsClosed (Set.Ici (0 : ℝ)))

#check (not_isOpen_Ico (show (0 : ℝ) < 1 from zero_lt_one) : ¬ IsOpen (Set.Ico (0 : ℝ) 1))

lemma real_Ico_zero_one_not_isClosed : ¬ IsClosed (Set.Ico (0 : ℝ) 1) := by
  intro h
  have hOpen : IsOpen ((Set.Ico (0 : ℝ) 1)ᶜ) := h.isOpen_compl
  rcases (Metric.isOpen_iff.mp hOpen) 1 (by simp) with ⟨ε, hεpos, hsub⟩
  -- choose a point slightly to the left of `1` inside `[0, 1)`
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδle : δ ≤ ε / 2 := min_le_left _ _
  have hmem_ball : 1 - δ ∈ Metric.ball (1 : ℝ) ε := by
    have hdist : dist (1 - δ) (1 : ℝ) = |δ| := by
      have h : (1 - δ) - 1 = -δ := by ring
      simp [Real.dist_eq, h]
    have hδnonneg : 0 ≤ δ := le_of_lt hδpos
    have hlt : |δ| < ε := by
      have hlt' : δ < ε := by
        have : ε / 2 < ε := by linarith
        exact lt_of_le_of_lt hδle this
      simpa [abs_of_nonneg hδnonneg] using hlt'
    have hlt' : dist (1 - δ) (1 : ℝ) < ε := by simpa [hdist] using hlt
    simpa [Metric.mem_ball] using hlt'
  have hnot_compl : 1 - δ ∉ (Set.Ico (0 : ℝ) 1)ᶜ := by
    have hδle_half : δ ≤ (1 / 2 : ℝ) := min_le_right _ _
    have hnonneg : 0 ≤ 1 - δ := by linarith
    have hlt1 : 1 - δ < 1 := by linarith
    have hmem : 1 - δ ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, hlt1⟩
    exact by simpa using hmem
  exact hnot_compl (hsub hmem_ball)

#check (isClosed_singleton : ∀ {X : Type*} [PseudoMetricSpace X] [T1Space X] {x : X}, IsClosed ({x} : Set X))

#check (not_isOpen_singleton (0 : ℝ) : ¬ IsOpen ({0} : Set ℝ))

#check (isOpen_discrete : ∀ {X : Type*} [PseudoMetricSpace X] [Subsingleton X] (s : Set X), IsOpen s)

/-- Proposition 7.2.6. In a metric space `(X, d)`: (i) `∅` and the whole space
`X` are open; (ii) a finite intersection of open sets is open; (iii) an
arbitrary union of open sets is open. -/
lemma open_sets_basic {X : Type*} [PseudoMetricSpace X] :
    (IsOpen (∅ : Set X) ∧ IsOpen (Set.univ : Set X)) ∧
      (∀ {ι : Type*} (s : Finset ι) (V : ι → Set X),
        (∀ i, IsOpen (V i)) → IsOpen (⋂ i ∈ s, V i)) ∧
      (∀ {ι : Sort*} (V : ι → Set X),
        (∀ i, IsOpen (V i)) → IsOpen (⋃ i, V i)) := by
  classical
  constructor
  · exact ⟨isOpen_empty, isOpen_univ⟩
  · constructor
    · intro ι s
      refine Finset.induction_on s ?base ?step
      · intro V _
        simp
      · intro a s ha ih V hV
        have hVa : IsOpen (V a) := hV a
        have hVs : IsOpen (⋂ i ∈ s, V i) := ih V hV
        have hrewrite :
            (⋂ i ∈ insert a s, V i) = V a ∩ ⋂ i ∈ s, V i := by
          simp [Finset.mem_insert]
        simpa [hrewrite] using hVa.inter hVs
    · intro ι V hV
      simpa using (isOpen_iUnion hV)

/-- Example 7.2.7. An infinite intersection of open sets need not be open:
`⋂ₙ (-1/(n+1), 1/(n+1)) = {0}`, so unlike finite intersections, arbitrary
intersections of opens may fail to be open. -/
private lemma iInter_openIntervals_subset_singleton :
    (⋂ n : ℕ, Set.Ioo (-(1 / (n.succ : ℝ))) (1 / (n.succ : ℝ))) ⊆
      ({0} : Set ℝ) := by
  intro x hx
  have hxabs : ∀ n : ℕ, |x| < 1 / (n.succ : ℝ) := by
    intro n
    have hxmem :
        x ∈ Set.Ioo (-(1 / (n.succ : ℝ))) (1 / (n.succ : ℝ)) :=
      Set.mem_iInter.mp hx n
    exact abs_lt.mpr hxmem
  have hx0 : x = 0 := by
    classical
    by_contra hx0
    have hpos_abs : 0 < |x| := abs_pos.mpr hx0
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / |x|)
    have hn' : (1 / |x|) < (n.succ : ℝ) := by
      have hlt : (n : ℝ) < n.succ := by exact_mod_cast Nat.lt_succ_self n
      exact lt_trans hn hlt
    have hcontr : (1 / (n.succ : ℝ)) < |x| := by
      have hpos_inv : 0 < 1 / |x| := one_div_pos.mpr hpos_abs
      have h := one_div_lt_one_div_of_lt hpos_inv hn'
      simpa [one_div_one_div] using h
    have hxabsn := hxabs n
    exact (lt_asymm hcontr hxabsn).elim
  simp [Set.mem_singleton_iff, hx0]

lemma iInter_openIntervals_eq_singleton :
    (⋂ n : ℕ, Set.Ioo (-(1 / (n.succ : ℝ))) (1 / (n.succ : ℝ))) =
      ({0} : Set ℝ) := by
  refine Set.Subset.antisymm iInter_openIntervals_subset_singleton ?_
  intro x hx
  have hx0 : x = 0 := by simpa [Set.mem_singleton_iff] using hx
  subst hx0
  refine Set.mem_iInter.mpr ?_
  intro n
  have hpos : (0 : ℝ) < 1 / (n.succ : ℝ) := by
    have hposnat : 0 < (n.succ : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact one_div_pos.mpr hposnat
  have hneg : -(1 / (n.succ : ℝ)) < (0 : ℝ) := by linarith
  exact ⟨hneg, hpos⟩

lemma not_isOpen_iInter_openIntervals :
    ¬ IsOpen (⋂ n : ℕ, Set.Ioo (-(1 / (n.succ : ℝ))) (1 / (n.succ : ℝ))) := by
  intro h
  have h' := h
  rw [iInter_openIntervals_eq_singleton] at h'
  exact not_isOpen_singleton (0 : ℝ) h'

/-- Proposition 7.2.8. In a metric space `(X, d)`: (i) `∅` and `X` are closed;
an arbitrary intersection of closed sets is closed; a finite union of closed
sets is closed. -/
lemma closed_sets_basic {X : Type*} [PseudoMetricSpace X] :
    (IsClosed (∅ : Set X) ∧ IsClosed (Set.univ : Set X)) ∧
      (∀ {ι : Sort*} (E : ι → Set X),
        (∀ i, IsClosed (E i)) → IsClosed (⋂ i, E i)) ∧
      (∀ {ι : Type*} (s : Finset ι) (E : ι → Set X),
        (∀ i, IsClosed (E i)) → IsClosed (⋃ i ∈ s, E i)) := by
  classical
  constructor
  · exact ⟨isClosed_empty, isClosed_univ⟩
  · constructor
    · intro ι E hE
      simpa using (isClosed_iInter hE)
    · intro ι s
      refine Finset.induction_on s ?base ?step
      · intro E _
        simp
      · intro a s ha ih E hE
        have hEa : IsClosed (E a) := hE a
        have hEs : IsClosed (⋃ i ∈ s, E i) := ih E hE
        have hrewrite :
            (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by
          ext x
          simp [Finset.mem_insert]
        simpa [hrewrite] using hEa.union hEs

/-- Proposition 7.2.9. In a metric space `(X, d)`, for any center `x` and
radius `δ > 0`, the open ball `B(x, δ)` is open and the closed ball `C(x, δ)`
is closed. -/
lemma openBall_isOpen_closedBall_isClosed {X : Type*} [PseudoMetricSpace X]
    (x : X) {δ : ℝ} (_hδ : 0 < δ) :
    IsOpen (Metric.ball x δ) ∧ IsClosed (Metric.closedBall x δ) := by
  constructor
  · exact Metric.isOpen_ball
  · exact Metric.isClosed_closedBall

/-- Proposition 7.2.10. If `a < b` in `ℝ`, then the intervals `(a, b)`, `(a, ∞)`
and `(-∞, b)` are open in `ℝ`, while `[a, b]`, `[a, ∞)` and `(-∞, b]` are closed
in `ℝ`. -/
lemma real_intervals_open_closed {a b : ℝ} (_h : a < b) :
    IsOpen (Set.Ioo a b) ∧ IsOpen (Set.Ioi a) ∧ IsOpen (Set.Iio b) ∧
      IsClosed (Set.Icc a b) ∧ IsClosed (Set.Ici a) ∧ IsClosed (Set.Iic b) := by
  constructor
  · simpa using (isOpen_Ioo : IsOpen (Set.Ioo a b))
  · constructor
    · simpa using (isOpen_Ioi : IsOpen (Set.Ioi a))
    · constructor
      · simpa using (isOpen_Iio : IsOpen (Set.Iio b))
      · constructor
        · simpa using (isClosed_Icc : IsClosed (Set.Icc a b))
        · constructor
          · simpa using (isClosed_Ici : IsClosed (Set.Ici a))
          · simpa using (isClosed_Iic : IsClosed (Set.Iic b))

/- The range of Subtype.val : V → X is V by Subtype.range_coe. -/
#check (Set.image_preimage_eq_of_subset : ∀ {X : Type*} {V U : Set X}, U ⊆ Set.range (Subtype.val : V → X) →
  Subtype.val '' (Subtype.val ⁻¹' U : Set V) = U)

/- The preimage equality is equivalent to V ∩ Y = Subtype.val '' U: use Subtype.image_preimage_val and injectivity of Subtype.val. -/
/- Proposition 7.2.11. For a metric space `(X, d)` and subset `Y ⊆ X`, a subset
`U ⊆ Y` is open in the subspace topology if and only if there exists an open
`V ⊆ X` with `V ∩ Y = U`. -/
#check (Topology.IsInducing.subtypeVal.isOpen_iff : ∀ {X : Type*} [PseudoMetricSpace X] {Y : Set X} {U : Set Y},
  IsOpen U ↔ ∃ V : Set X, IsOpen V ∧ Subtype.val ⁻¹' V = U)

section

variable {X : Type*} [PseudoMetricSpace X] {V U : Set X}
variable (hV : IsOpen V) (hUV : U ⊆ V)

/- Subtype.range_coe identifies the containment hypothesis. Reverse the equivalence
for the subspace-first formulation. -/
/- Proposition 7.2.12. In a metric space `(X, d)`, if `V ⊆ X` is open and
`E ⊆ X` is closed, then:
(i) a subset `U ⊆ V` is open in the subspace topology on `V` iff `U` is open in
`X`;
(ii) a subset `F ⊆ E` is closed in the subspace topology on `E` iff `F` is
closed in `X`. -/
#check (Topology.IsOpenEmbedding.isOpen_iff_preimage_isOpen
  hV.isOpenEmbedding_subtypeVal
  (show U ⊆ Set.range (Subtype.val : V → X) from by
    simpa only [Subtype.range_coe] using hUV) :
  IsOpen U ↔ IsOpen (Subtype.val ⁻¹' U : Set V))

end

section

variable {X : Type*} [PseudoMetricSpace X] {E F : Set X}
variable (hE : IsClosed E) (hFE : F ⊆ E)

/- Subtype.range_coe identifies the containment hypothesis. Reverse the equivalence
for the subspace-first formulation. -/
#check (Topology.IsClosedEmbedding.isClosed_iff_preimage_isClosed
  hE.isClosedEmbedding_subtypeVal
  (show F ⊆ Set.range (Subtype.val : E → X) from by
    simpa only [Subtype.range_coe] using hFE) :
  IsClosed F ↔ IsClosed (Subtype.val ⁻¹' F : Set E))

end

/-- Definition 7.2.13. A nonempty metric space `(X, d)` is connected if the only
clopen subsets are `∅` and the whole space. A nonempty space that is not
connected is called disconnected. A nonempty subset `A ⊆ X` is connected when it
is connected with the subspace topology. -/
def IsConnectedMetricSpace (X : Type*) [PseudoMetricSpace X] : Prop :=
  Nonempty X ∧
    ∀ V : Set X, IsOpen V → IsClosed V → V = (∅ : Set X) ∨ V = Set.univ

/-- The book's notion of a connected metric space agrees with
`ConnectedSpace`. -/
theorem isConnectedMetricSpace_iff_connectedSpace (X : Type*)
    [PseudoMetricSpace X] :
    IsConnectedMetricSpace X ↔ ConnectedSpace X := by
  constructor
  · intro h
    rcases h with ⟨hne, hclopen⟩
    refine (connectedSpace_iff_clopen).2 ?_
    refine ⟨hne, ?_⟩
    intro s hs
    exact hclopen s hs.2 hs.1
  · intro h
    rcases (connectedSpace_iff_clopen).1 h with ⟨hne, hclopen⟩
    refine ⟨hne, ?_⟩
    intro s hsopen hsclosed
    exact hclopen s ⟨hsclosed, hsopen⟩

/- A subset is connected in the book's sense when it is connected with the
subspace topology. -/
#check (IsConnected : ∀ {X : Type*} [PseudoMetricSpace X], Set X → Prop)

/- Proposition 7.2.14. A nonempty subset `S` of a metric space is disconnected
iff there are open sets `U₁` and `U₂` in the ambient space such that
`U₁ ∩ U₂ ∩ S = ∅`, both intersections `U₁ ∩ S` and `U₂ ∩ S` are nonempty, and
`S = (U₁ ∩ S) ∪ (U₂ ∩ S)`. -/
#check (not_isConnected_iff_exists_open_separation : ∀ {X : Type*} [TopologicalSpace X] {S : Set X}, S.Nonempty →
  (¬ IsConnected S ↔ ∃ U₁ U₂ : Set X,
    IsOpen U₁ ∧ IsOpen U₂ ∧ U₁ ∩ U₂ ∩ S = (∅ : Set X) ∧
    (U₁ ∩ S).Nonempty ∧ (U₂ ∩ S).Nonempty ∧ S = (U₁ ∩ S) ∪ (U₂ ∩ S)))

/-- Example 7.2.15. If a set `S ⊆ ℝ` contains points `x` and `y` with `x < z < y`
for some `z ∉ S`, then `S` is disconnected, for instance by the separation
`(-∞, z)` and `(z, ∞)`. -/
lemma real_set_disconnected_of_gap {S : Set ℝ} {x y z : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hxz : x < z) (hzy : z < y) (hz : z ∉ S) :
    ¬ IsConnected (S : Set ℝ) := by
  intro hS
  exact hz (hS.Icc_subset hx hy ⟨hxz.le, hzy.le⟩)

/-- Proposition 7.2.16. A nonempty subset of `ℝ` is connected if and only if it
is an interval or a single point. -/
lemma real_connected_iff_interval_or_singleton {S : Set ℝ} (hS : S.Nonempty) :
    IsConnected S ↔ Set.OrdConnected S ∨ ∃ x : ℝ, S = ({x} : Set ℝ) := by
  constructor
  · intro h
    have hpre : IsPreconnected S := h.isPreconnected
    have hOC : Set.OrdConnected S := (isPreconnected_iff_ordConnected).1 hpre
    exact Or.inl hOC
  · intro h
    rcases h with hOC | ⟨x, rfl⟩
    · have hpre : IsPreconnected S := (isPreconnected_iff_ordConnected).2 hOC
      exact ⟨hS, hpre⟩
    · simpa using (isConnected_singleton (x := x))

section

@[implicit_reducible]
noncomputable def discretePseudoMetricSpaceBool :
    PseudoMetricSpace Bool :=
  PseudoMetricSpace.induced (fun b : Bool => if b then (1 : ℝ) else 0) inferInstance

/- Bool also has a canonical ambient topology; this example explicitly selects the
   topology and balls induced by the displayed pullback pseudometric. -/
/-- Example 7.2.17. In a two point space with the discrete metric, the ball of
radius `2` around one point is the whole space, which splits into two disjoint
open singletons and is therefore not connected. -/
lemma discrete_two_point_ball_not_connected :
    @Metric.ball Bool discretePseudoMetricSpaceBool true (2 : ℝ) = (Set.univ : Set Bool) ∧
      ¬ @IsConnected Bool discretePseudoMetricSpaceBool.toUniformSpace.toTopologicalSpace (Set.univ : Set Bool) := by
  classical
  have hdist_false_true : @dist Bool discretePseudoMetricSpaceBool.toDist false true = 1 := by
    change dist (0 : ℝ) 1 = 1
    norm_num
  have hdist_true_false : @dist Bool discretePseudoMetricSpaceBool.toDist true false = 1 := by
    simpa [@dist_comm Bool discretePseudoMetricSpaceBool] using hdist_false_true
  have hball2 :
      @Metric.ball Bool discretePseudoMetricSpaceBool true (2 : ℝ) = (Set.univ : Set Bool) := by
    ext b
    cases b with
    | false =>
        simp [Metric.ball, hdist_false_true]
    | true =>
        simp [Metric.ball]
  let U₁ : Set Bool := @Metric.ball Bool discretePseudoMetricSpaceBool true (1 / 2 : ℝ)
  let U₂ : Set Bool := @Metric.ball Bool discretePseudoMetricSpaceBool false (1 / 2 : ℝ)
  have hopen_true : @IsOpen Bool discretePseudoMetricSpaceBool.toUniformSpace.toTopologicalSpace U₁ :=
    (@Metric.isOpen_ball Bool discretePseudoMetricSpaceBool true (1 / 2 : ℝ))
  have hopen_false : @IsOpen Bool discretePseudoMetricSpaceBool.toUniformSpace.toTopologicalSpace U₂ :=
    (@Metric.isOpen_ball Bool discretePseudoMetricSpaceBool false (1 / 2 : ℝ))
  have hnonempty : (Set.univ : Set Bool).Nonempty := Set.univ_nonempty
  have hdisc :
      ¬ @IsConnected Bool discretePseudoMetricSpaceBool.toUniformSpace.toTopologicalSpace (Set.univ : Set Bool) := by
    have hsep :
        ∃ U₁ U₂ : Set Bool,
          @IsOpen Bool discretePseudoMetricSpaceBool.toUniformSpace.toTopologicalSpace U₁ ∧ @IsOpen Bool discretePseudoMetricSpaceBool.toUniformSpace.toTopologicalSpace U₂ ∧
            U₁ ∩ U₂ ∩ (Set.univ : Set Bool) = (∅ : Set Bool) ∧
            (U₁ ∩ (Set.univ : Set Bool)).Nonempty ∧
            (U₂ ∩ (Set.univ : Set Bool)).Nonempty ∧
            (Set.univ : Set Bool) =
              (U₁ ∩ (Set.univ : Set Bool)) ∪
                (U₂ ∩ (Set.univ : Set Bool)) := by
      refine ⟨U₁, U₂, hopen_true, hopen_false, ?_, ?_, ?_, ?_⟩
      · ext b
        cases b with
        | false =>
            simp [U₁, U₂, Metric.ball, hdist_false_true] ; norm_num
        | true =>
            simp [U₁, U₂, Metric.ball, hdist_true_false] ; norm_num
      · refine ⟨true, ?_⟩
        simp [U₁, Metric.ball]
      · refine ⟨false, ?_⟩
        simp [U₂, Metric.ball]
      · ext b
        cases b with
        | false =>
            simp [U₁, U₂, Metric.ball, hdist_false_true]
        | true =>
            simp [U₁, U₂, Metric.ball, hdist_true_false]
    have hres :=
      (@not_isConnected_iff_exists_open_separation Bool discretePseudoMetricSpaceBool.toUniformSpace.toTopologicalSpace
          (Set.univ : Set Bool) hnonempty).2 hsep
    exact hres
  exact ⟨hball2, hdisc⟩

end

/- Definition 7.2.18. In a metric space `(X, d)` and for `A ⊆ X`, the closure
`Ā` is the intersection of all closed sets containing `A`. -/
#check (closure : ∀ {X : Type*} [PseudoMetricSpace X], Set X → Set X)

/-- Proposition 7.2.19. For a subset `A` of a metric space, the closure
`Ā` is closed and contains `A`, and if `A` is already closed then `Ā = A`. -/
lemma closure_properties {X : Type*} [PseudoMetricSpace X] (A : Set X) :
    IsClosed (closure A) ∧ A ⊆ closure A ∧ (IsClosed A → closure A = A) := by
  refine ⟨isClosed_closure, subset_closure, ?_⟩
  intro hA
  exact hA.closure_eq

/- Example 7.2.20. The closure of `(0, 1)` in `ℝ` is `[0, 1]`. -/
#check (closure_Ioo (show (0 : ℝ) ≠ 1 from zero_ne_one) : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1)

private lemma image_subtype_lt_one_eq_Ioo :
    Subtype.val '' {x : Set.Ioi (0 : ℝ) | (x : ℝ) < 1} = Set.Ioo (0 : ℝ) 1 := by
  ext x; constructor
  · intro hx
    rcases hx with ⟨y, hylt, rfl⟩
    exact ⟨y.property, hylt⟩
  · intro hx
    rcases hx with ⟨hx0, hx1⟩
    refine ⟨⟨x, hx0⟩, ?_, rfl⟩
    exact hx1

/- Specialize to {x : Set.Ioi (0 : ℝ) | (x : ℝ) < 1} and use image_subtype_lt_one_eq_Ioo; membership in the preimage gives the pointwise equivalence. -/
#check (Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image : ∀ (A : Set (Set.Ioi (0 : ℝ))),
  closure A = Subtype.val ⁻¹' closure (Subtype.val '' A))

private lemma mem_target_set_iff_le_one (x : Set.Ioi (0 : ℝ)) :
    (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 ↔ (x : ℝ) ≤ 1 := by
  constructor
  · intro hx
    exact hx.2
  · intro hx
    exact ⟨le_of_lt x.property, hx⟩

/-- Example 7.2.21. In the ambient metric space `(0, ∞)`, the closure of
`(0, 1)` is `(0, 1]`, since `0` is not available as a limit point but `1`
remains a boundary point. -/
lemma closure_Ioo_in_Ioi_eq_Ioc :
    closure ({x : Set.Ioi (0 : ℝ) | (x : ℝ) < 1}) =
      {x : Set.Ioi (0 : ℝ) | (x : ℝ) ≤ 1} := by
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    image_subtype_lt_one_eq_Ioo, closure_Ioo (show (0 : ℝ) ≠ 1 from zero_ne_one)]
  ext x
  exact mem_target_set_iff_le_one x

/- A witness y ∈ A with dist x y < δ is exactly a witness to (Metric.ball x δ ∩ A).Nonempty, using Metric.mem_ball and dist_comm. -/
/- Proposition 7.2.22. In a metric space `(X, d)` and subset `A ⊆ X`, a point
`x` lies in the closure `Ā` if and only if every open ball around `x` meets
`A`, that is, `B(x, δ) ∩ A ≠ ∅` for all `δ > 0`. -/
#check (Metric.mem_closure_iff : ∀ {X : Type*} [PseudoMetricSpace X] {A : Set X} {x : X},
  x ∈ closure A ↔ ∀ δ > 0, ∃ y ∈ A, dist x y < δ)

/-- Definition 7.2.23. In a metric space `(X, d)` and a subset `A ⊆ X`, the
interior of `A` is the set of points `x ∈ A` for which there exists `δ > 0`
with `B(x, δ) ⊆ A`. The boundary of `A` is `∂A = \overline{A} \setminus Aᵒ`. -/
def metricInterior {X : Type*} [PseudoMetricSpace X] (A : Set X) : Set X :=
  {x | x ∈ A ∧ ∃ δ > 0, Metric.ball x δ ⊆ A}

/-- The metric description of the interior agrees with the topological interior
coming from the metric space structure. -/
theorem metricInterior_eq_interior {X : Type*} [PseudoMetricSpace X]
    (A : Set X) : metricInterior A = interior A := by
  ext x; constructor
  · intro hx
    rcases hx with ⟨hxA, δ, hδ, hball⟩
    refine (mem_interior).2 ?_
    refine ⟨Metric.ball x δ, hball, Metric.isOpen_ball, ?_⟩
    exact Metric.mem_ball_self hδ
  · intro hx
    rcases (mem_interior).1 hx with ⟨t, htA, htopen, hxt⟩
    rcases (Metric.isOpen_iff).1 htopen x hxt with ⟨δ, hδ, hball⟩
    refine ⟨htA hxt, δ, hδ, ?_⟩
    intro y hy
    exact htA (hball hy)

/-- The boundary of a subset is its closure minus its interior. -/
def metricBoundary {X : Type*} [PseudoMetricSpace X] (A : Set X) : Set X :=
  closure A \ metricInterior A

/-- The boundary defined via closure and interior agrees with the topological
frontier. -/
theorem metricBoundary_eq_frontier {X : Type*} [PseudoMetricSpace X]
    (A : Set X) : metricBoundary A = frontier A := by
  calc
    metricBoundary A = closure A \ metricInterior A := rfl
    _ = closure A \ interior A := by
      rw [metricInterior_eq_interior]
    _ = frontier A := rfl

/-- Example 7.2.24. For `A = (0, 1] ⊆ ℝ`, the closure is `[0, 1]`, the interior
is `(0, 1)`, and the boundary is `{0, 1}`. -/
lemma closure_interior_boundary_Ioc_zero_one :
    closure (Set.Ioc (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 ∧
      interior (Set.Ioc (0 : ℝ) 1) = Set.Ioo (0 : ℝ) 1 ∧
      frontier (Set.Ioc (0 : ℝ) 1) = ({0, 1} : Set ℝ) := by
  constructor
  · have h : (0 : ℝ) ≠ 1 := zero_ne_one
    simp [closure_Ioc (a := (0 : ℝ)) (b := (1 : ℝ)) h]
  · constructor
    · simp [interior_Ioc (a := (0 : ℝ)) (b := (1 : ℝ))]
    · have h : (0 : ℝ) < 1 := zero_lt_one
      simp [frontier_Ioc (a := (0 : ℝ)) (b := (1 : ℝ)) h]

/-- Example 7.2.25. For the discrete metric on the two-point set
`X = {a, b}` and `A = {a}`, we have `Ā = Aᵒ = A` and `∂A = ∅`. -/
lemma closure_interior_boundary_discrete_pair :
    closure ({true} : Set Bool) = ({true} : Set Bool) ∧
      interior ({true} : Set Bool) = ({true} : Set Bool) ∧
      frontier ({true} : Set Bool) = (∅ : Set Bool) := by
  classical
  have hclosed_true : IsClosed ({true} : Set Bool) := by
    simp
  have hclosed_false : IsClosed ({false} : Set Bool) := by
    simp
  have hopen_true : IsOpen ({true} : Set Bool) := by
    have hcompl : ({false} : Set Bool)ᶜ = ({true} : Set Bool) := by
      ext b
      cases b
      · simp
      · simp
    exact hcompl ▸ hclosed_false.isOpen_compl
  have hclosure : closure ({true} : Set Bool) = ({true} : Set Bool) :=
    hclosed_true.closure_eq
  have hinterior : interior ({true} : Set Bool) = ({true} : Set Bool) :=
    hopen_true.interior_eq
  refine ⟨hclosure, ?_⟩
  refine ⟨hinterior, ?_⟩
  calc
    frontier ({true} : Set Bool)
        = closure ({true} : Set Bool) \ interior ({true} : Set Bool) := rfl
    _ = closure ({true} : Set Bool) \ ({true} : Set Bool) := by
      simp [hinterior]
    _ = ({true} : Set Bool) \ ({true} : Set Bool) := by
      simp
    _ = (∅ : Set Bool) := by simp

/-- Proposition 7.2.26. In a metric space, the interior of any subset is open
and the boundary is closed. -/
lemma interior_open_boundary_closed {X : Type*} [PseudoMetricSpace X]
    (A : Set X) : IsOpen (interior A) ∧ IsClosed (frontier A) := by
  constructor
  · exact isOpen_interior
  · exact isClosed_frontier

/-- Proposition 7.2.26. For a subset `A` of a metric space, the interior `Aᵒ`
is open and the boundary `∂A` is closed. -/
lemma metricInterior_open_metricBoundary_closed {X : Type*}
    [PseudoMetricSpace X] (A : Set X) :
    IsOpen (metricInterior A) ∧ IsClosed (metricBoundary A) := by
  constructor
  · rw [metricInterior_eq_interior]
    exact (interior_open_boundary_closed (X := X) (A := A)).1
  · rw [metricBoundary_eq_frontier]
    exact (interior_open_boundary_closed (X := X) (A := A)).2

/- Proposition 7.2.27. A point `x` lies in the boundary `∂A` of a subset `A`
of a metric space if and only if every open ball around `x` meets both `A` and
its complement. -/
#check (Metric.mem_frontier_iff_ball_intersects : ∀ {X : Type*} [PseudoMetricSpace X] {A : Set X} {x : X},
  x ∈ frontier A ↔ ∀ δ > 0,
    (Metric.ball x δ ∩ A).Nonempty ∧ (Metric.ball x δ ∩ Aᶜ).Nonempty)

/- Corollary 7.2.28. For a subset `A` of a metric space, the boundary is the
intersection of the closures of `A` and its complement:
`∂A = Ā ∩ \overline{Aᶜ}`. -/
#check (frontier_eq_closure_inter_closure : ∀ {X : Type*} [PseudoMetricSpace X] {A : Set X},
  frontier A = closure A ∩ closure (Aᶜ))

end Section02
end Chap07
