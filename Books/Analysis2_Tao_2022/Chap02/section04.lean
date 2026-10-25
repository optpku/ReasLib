module

public import ReasLib.Topology.Connected
public import ReasLib.Topology.Connected.Order
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Continuous
public import Mathlib.Topology.Order.IntermediateValue
public import Analysis2_Tao_2022.Chap01.section01_part1

@[expose] public section

section Chap02
section Section04

/-- A metric space is disconnected if it admits disjoint nonempty open subsets whose union is the
whole space. -/
def IsDisconnectedMetricSpace (X : Type*) [MetricSpace X] : Prop :=
  ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ V.Nonempty ∧ W.Nonempty ∧ Disjoint V W ∧
    V ∪ W = Set.univ

/-- Definition 2.7: [Connected and disconnected metric spaces] Let `(X, d)` be a metric space. We
say that `X` is disconnected iff there exist disjoint non-empty open sets `V` and `W` in `X` such
that `V ∪ W = X` (equivalently, `X` contains a non-empty proper subset that is both closed and
open). We say that `X` is connected iff it is non-empty and not disconnected; the empty set is
declared neither connected nor disconnected. -/
def TaoIsConnectedMetricSpace (X : Type*) [MetricSpace X] : Prop :=
  Nonempty X ∧ ¬ IsDisconnectedMetricSpace X

/-- Definition 2.8: [Connected sets] Let `(X, d)` be a metric space and let `Y ⊆ X`. Equip `Y`
with the subspace metric. The subset `Y` is called connected if `(Y, d_Y)` is connected; it is
called disconnected if `(Y, d_Y)` is disconnected. -/
def TaoIsConnectedSubset (X : Type*) [MetricSpace X] (Y : Set X) : Prop :=
  TaoIsConnectedMetricSpace (Subtype Y)

/-- A subset is disconnected when its subtype with the subspace metric is a disconnected metric
space. -/
def IsDisconnectedSubset (X : Type*) [MetricSpace X] (Y : Set X) : Prop :=
  IsDisconnectedMetricSpace (Subtype Y)

/-- Helper for Theorem 2.8: characterize disconnectedness via preconnectedness of the universe. -/
lemma isDisconnectedMetricSpace_iff_not_isPreconnected_univ
    (Y : Type*) [MetricSpace Y] :
    IsDisconnectedMetricSpace Y ↔ ¬ IsPreconnected (Set.univ : Set Y) := by
  exact exists_open_separation_iff_not_isPreconnected_univ Y

/-- Helper for Theorem 2.8: connectedness of a metric space via connectedness of the universal set. -/
lemma helperForTheorem_2_8_isConnectedMetricSpace_iff_isConnected_univ
    (Y : Type*) [MetricSpace Y] :
    TaoIsConnectedMetricSpace Y ↔ IsConnected (Set.univ : Set Y) := by
  classical
  constructor
  · intro hconn
    have hpre : IsPreconnected (Set.univ : Set Y) := by
      by_contra hnot
      have hdis : IsDisconnectedMetricSpace Y :=
        (isDisconnectedMetricSpace_iff_not_isPreconnected_univ Y).2 hnot
      exact hconn.2 hdis
    constructor
    · rcases hconn.1 with ⟨x⟩
      refine ⟨x, ?_⟩
      simp
    · exact hpre
  · intro hconn
    constructor
    · rcases hconn.1 with ⟨x, hx⟩
      exact ⟨x⟩
    · intro hdis
      have hnot : ¬ IsPreconnected (Set.univ : Set Y) :=
        (isDisconnectedMetricSpace_iff_not_isPreconnected_univ Y).1 hdis
      exact hnot hconn.2

/-- Helper for Theorem 2.9: `TaoIsConnectedSubset` is equivalent to `IsConnected`. -/
lemma helperForTheorem_2_9_isConnectedSubset_iff_isConnected (X : Type*) [MetricSpace X]
    (E : Set X) : TaoIsConnectedSubset X E ↔ IsConnected E := by
  constructor
  · intro hconn
    have hconn' : IsConnected (Set.univ : Set (Subtype E)) :=
      (helperForTheorem_2_8_isConnectedMetricSpace_iff_isConnected_univ (Y := Subtype E)).1 hconn
    have hcs : ConnectedSpace E :=
      (connectedSpace_iff_univ (α := E)).2 hconn'
    exact (isConnected_iff_connectedSpace (s := E)).2 hcs
  · intro hconn
    have hcs : ConnectedSpace E :=
      (isConnected_iff_connectedSpace (s := E)).1 hconn
    have hconn' : IsConnected (Set.univ : Set (Subtype E)) :=
      (connectedSpace_iff_univ (α := E)).1 hcs
    exact
      (helperForTheorem_2_8_isConnectedMetricSpace_iff_isConnected_univ (Y := Subtype E)).2 hconn'

/- Helper for Theorem 2.8: connectedness of a subset of `Real` via `IsConnected` of the set. -/
#check (helperForTheorem_2_9_isConnectedSubset_iff_isConnected Real :
  ∀ X : Set Real, TaoIsConnectedSubset Real X ↔ IsConnected X)

/-- Theorem 2.8: Let `X` be a nonempty subset of the real line. Then the following statements are
equivalent: (a) `X` is connected; (b) whenever `x, y ∈ X` and `x < y`, the interval `[x, y]` is
contained in `X`; (c) `X` is an interval. -/
theorem connected_subset_real_tfae (X : Set Real) (hX : X.Nonempty) :
    List.TFAE
      [TaoIsConnectedSubset Real X,
        ∀ ⦃x y : Real⦄, x ∈ X → y ∈ X → x < y → Set.Icc x y ⊆ X,
        Set.OrdConnected X] := by
  simpa only [helperForTheorem_2_9_isConnectedSubset_iff_isConnected] using
    Real.isConnected_tfae X hX

/-- Definition 2.9: Let `(X, d)` be a metric space and let `E ⊆ X`. The set `E` is path-connected
iff it is nonempty and for every `x, y ∈ E` there exists a continuous function
`γ : [0, 1] → E` with `γ(0) = x` and `γ(1) = y`. -/
def IsPathConnectedSubset (X : Type*) [MetricSpace X] (E : Set X) : Prop :=
  IsPathConnected E

/-- Theorem 2.9: [Continuity preserves connectedness] Let `f : X → Y` be continuous between metric
spaces. If `E` is a connected subset of `X`, then `f(E)` is a connected subset of `Y`. -/
theorem continuous_image_connected_subset {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Continuous f) {E : Set X} (hE : TaoIsConnectedSubset X E) :
    TaoIsConnectedSubset Y (f '' E) := by
  have hconn : IsConnected E :=
    (helperForTheorem_2_9_isConnectedSubset_iff_isConnected X E).1 hE
  have himage : IsConnected (f '' E) :=
    hconn.image f hf.continuousOn
  exact (helperForTheorem_2_9_isConnectedSubset_iff_isConnected Y (f '' E)).2 himage

/-- Theorem 2.10: [Intermediate value theorem] Let `(X, d_X)` be a metric space, let `f : X → ℝ`
be continuous, and let `E ⊆ X` be connected. For any `a, b ∈ E` and any `y ∈ ℝ` satisfying either
`f(a) ≤ y ≤ f(b)` or `f(a) ≥ y ≥ f(b)`, there exists `c ∈ E` such that `f(c) = y`. -/
theorem intermediate_value_connected_subset {X : Type*} [MetricSpace X] {f : X → ℝ}
    (hf : Continuous f) {E : Set X} (hE : TaoIsConnectedSubset X E) {a b : X} (ha : a ∈ E)
    (hb : b ∈ E) {y : ℝ} (hy : f a ≤ y ∧ y ≤ f b ∨ f b ≤ y ∧ y ≤ f a) :
    ∃ c ∈ E, f c = y := by
  have hconn : IsConnected E :=
    (helperForTheorem_2_9_isConnectedSubset_iff_isConnected X E).1 hE
  rcases hy with hy | hy
  · exact hconn.2.intermediate_value ha hb hf.continuousOn hy
  · exact hconn.2.intermediate_value hb ha hf.continuousOn hy

/-- Theorem 2.11: in the discrete metric, any subset with at least two distinct points is
disconnected (for the subspace topology). -/
theorem discreteMetric_disconnectedSubset_of_two_points {X : Type*} [MetricSpace X]
    (hdisc : ∀ x y : X, dist x y = discreteMetric (X := X) x y) {E : Set X}
    (hE : ∃ x ∈ E, ∃ y ∈ E, x ≠ y) :
    IsDisconnectedSubset X E := by
  classical
  have htop : DiscreteTopology (Subtype E) :=
    DiscreteTopology.of_forall_le_dist (r := (1 : ℝ)) zero_lt_one (by
      intro u v huv
      have hne : (u : X) ≠ (v : X) := fun h => huv (Subtype.ext h)
      simpa only [Subtype.dist_eq, hdisc, discreteMetric, if_neg hne] using
        (le_refl (1 : ℝ)))
  rcases hE with ⟨x, hxE, y, hyE, hxy⟩
  let a : Subtype E := ⟨x, hxE⟩
  let b : Subtype E := ⟨y, hyE⟩
  let V : Set (Subtype E) := {a}
  let W : Set (Subtype E) := Vᶜ
  refine ⟨V, W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact discreteTopology_iff_forall_isOpen.mp htop V
  · have hVclosed : IsClosed V := by
      simpa [V] using (isClosed_singleton : IsClosed ({a} : Set (Subtype E)))
    simpa [W] using (isOpen_compl_iff).2 hVclosed
  · refine ⟨a, ?_⟩
    simp [V]
  · have hba : b ≠ a := by
      intro h
      have hval : (b : X) = (a : X) := congrArg Subtype.val h
      have hval' : y = x := by
        simpa [a, b] using hval
      exact hxy hval'.symm
    refine ⟨b, ?_⟩
    simp [W, V, hba]
  · refine (Set.disjoint_left).2 ?_
    intro z hzV hzW
    have hzW' : z ∉ V := by
      simpa [W] using hzW
    exact hzW' hzV
  · simpa [W] using (Set.union_compl_self V)

/-- Theorem 2.12: Let `(X, d)` be a connected metric space and let `(Y, d_disc)` be a metric space
equipped with the discrete metric `d_disc(y1,y2)=0` if `y1=y2` and `d_disc(y1,y2)=1` otherwise.
For a function `f : X → Y`, the following are equivalent: (1) `f` is continuous; (2) `f` is
constant. -/
theorem continuous_iff_constant_of_connected_discrete {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hX : TaoIsConnectedMetricSpace X)
    (hdisc : ∀ y1 y2 : Y, dist y1 y2 = discreteMetric (X := Y) y1 y2) (f : X → Y) :
    Continuous f ↔ ∀ x1 x2 : X, f x1 = f x2 := by
  classical
  constructor
  · intro hf x1 x2
    have hconnX : IsConnected (Set.univ : Set X) :=
      (helperForTheorem_2_8_isConnectedMetricSpace_iff_isConnected_univ (Y := X)).1 hX
    have htop : DiscreteTopology Y :=
      DiscreteTopology.of_forall_le_dist (r := (1 : ℝ)) zero_lt_one (by
        intro u v huv
        simpa only [hdisc, discreteMetric, if_neg huv] using (le_refl (1 : ℝ)))
    exact hconnX.2.constant_of_mapsTo (isDiscrete_univ_iff.mpr htop) hf.continuousOn
      (fun _ _ => Set.mem_univ _) (Set.mem_univ x1) (Set.mem_univ x2)
  · intro hconst
    rcases hX.1 with ⟨x0⟩
    have hfun : f = fun _ : X => f x0 := by
      funext x
      exact hconst x x0
    rw [hfun]
    exact (continuous_const : Continuous (fun _ : X => f x0))

/-- Proposition 2.20: every non-empty path-connected set in a metric space is connected. -/
theorem connected_subset_of_nonempty_path_connected {X : Type*} [MetricSpace X] {E : Set X}
    (hE_nonempty : E.Nonempty) (hE_path : IsPathConnectedSubset X E) :
    TaoIsConnectedSubset X E := by
  have hpath : IsPathConnected E := by
    simpa [IsPathConnectedSubset] using hE_path
  have hpre : IsPreconnected E :=
    (IsPathConnected.isConnected hpath).2
  have hconn : IsConnected E := by
    constructor
    · exact hE_nonempty
    · exact hpre
  exact (helperForTheorem_2_9_isConnectedSubset_iff_isConnected X E).2 hconn

/-- Theorem 2.13: Let `(X, d)` be a metric space and let `E ⊆ X` be nonempty. If `E` is
path-connected, then the closure `closure E` of `E` is connected. -/
theorem connected_closure_of_path_connected_subset {X : Type*} [MetricSpace X] {E : Set X}
    (hE_nonempty : E.Nonempty) (hE_path : IsPathConnectedSubset X E) :
    TaoIsConnectedSubset X (closure E) := by
  have hconnsubset : TaoIsConnectedSubset X E :=
    connected_subset_of_nonempty_path_connected (X := X) (E := E) hE_nonempty hE_path
  have hconn : IsConnected E :=
    (helperForTheorem_2_9_isConnectedSubset_iff_isConnected X E).1 hconnsubset
  have hconnclosure : IsConnected (closure E) :=
    IsConnected.closure hconn
  exact
    (helperForTheorem_2_9_isConnectedSubset_iff_isConnected X (closure E)).2 hconnclosure

/-- Proposition 2.21: Let `(X, d)` be a metric space and let `E ⊆ X` be connected. Then the
closure `closure E` is connected. -/
theorem connected_closure_of_connected_subset {X : Type*} [MetricSpace X] {E : Set X}
    (hE : TaoIsConnectedSubset X E) : TaoIsConnectedSubset X (closure E) := by
  have hconn : IsConnected E :=
    (helperForTheorem_2_9_isConnectedSubset_iff_isConnected X E).1 hE
  have hconnclosure : IsConnected (closure E) :=
    IsConnected.closure hconn
  exact
    (helperForTheorem_2_9_isConnectedSubset_iff_isConnected X (closure E)).2 hconnclosure

/-- Relation on a metric space given by membership in a common connected subset. -/
def ConnectedInSubset (X : Type*) [MetricSpace X] (x y : X) : Prop :=
  ∃ C : Set X, TaoIsConnectedSubset X C ∧ x ∈ C ∧ y ∈ C

/-- The equivalence class of a point under `ConnectedInSubset`. -/
def ConnectedInSubsetClass (X : Type*) [MetricSpace X] (x : X) : Set X :=
  {y : X | ConnectedInSubset X x y}

/-- Helper for Proposition 2.22: `ConnectedInSubset` matches membership in the connected component. -/
lemma helperForProposition_2_22_connectedInSubset_iff_mem_connectedComponent
    {X : Type*} [MetricSpace X] {x y : X} :
    ConnectedInSubset X x y ↔ y ∈ connectedComponent x := by
  rw [mem_connectedComponent_iff_exists_isConnected]
  simp only [ConnectedInSubset, helperForTheorem_2_9_isConnectedSubset_iff_isConnected]

/-- Helper for Proposition 2.22: the equivalence class equals the connected component. -/
lemma helperForProposition_2_22_class_eq_connectedComponent
    {X : Type*} [MetricSpace X] (x : X) :
    ConnectedInSubsetClass X x = connectedComponent x := by
  ext y
  constructor
  · intro hy
    change ConnectedInSubset X x y at hy
    exact
      (helperForProposition_2_22_connectedInSubset_iff_mem_connectedComponent
            (X := X) (x := x) (y := y)).1 hy
  · intro hy
    change ConnectedInSubset X x y
    exact
      (helperForProposition_2_22_connectedInSubset_iff_mem_connectedComponent
            (X := X) (x := x) (y := y)).2 hy

/-- Helper for Proposition 2.22: `ConnectedInSubset` is an equivalence relation. -/
lemma helperForProposition_2_22_equivalence_connectedInSubset
    {X : Type*} [MetricSpace X] :
    Equivalence (ConnectedInSubset X) := by
  have hrel : ConnectedInSubset X = (connectedComponentSetoid X).r := by
    funext x y
    apply propext
    change ConnectedInSubset X x y ↔ connectedComponent x = connectedComponent y
    rw [helperForProposition_2_22_connectedInSubset_iff_mem_connectedComponent,
      ← connectedComponent_eq_iff_mem]
    exact eq_comm
  rw [hrel]
  exact (connectedComponentSetoid X).iseqv

/-- Proposition 2.22: Let `(X, d)` be a metric space. Define `x ∼ y` iff there exists a connected
subset `C ⊆ X` with `x ∈ C` and `y ∈ C`. Then `∼` is an equivalence relation on `X`. Moreover, for
each `x ∈ X`, the equivalence class `[x] = {y ∈ X : y ∼ x}` is connected and closed in `X`. -/
theorem connectedInSubset_equivalence_and_class_connected_closed (X : Type*) [MetricSpace X] :
    Equivalence (ConnectedInSubset X) ∧
      ∀ x : X, TaoIsConnectedSubset X (ConnectedInSubsetClass X x) ∧
        IsClosed (ConnectedInSubsetClass X x) := by
  refine ⟨?_, ?_⟩
  · exact helperForProposition_2_22_equivalence_connectedInSubset (X := X)
  · intro x
    have hclass : ConnectedInSubsetClass X x = connectedComponent x :=
      helperForProposition_2_22_class_eq_connectedComponent (X := X) x
    have hconn : IsConnected (connectedComponent x) := isConnected_connectedComponent
    have hconnSub : TaoIsConnectedSubset X (connectedComponent x) :=
      (helperForTheorem_2_9_isConnectedSubset_iff_isConnected X (connectedComponent x)).2 hconn
    have hclosed : IsClosed (connectedComponent x) := isClosed_connectedComponent
    refine ⟨?_, ?_⟩
    · simpa [hclass] using hconnSub
    · simpa [hclass] using hclosed

end Section04
end Chap02

end
