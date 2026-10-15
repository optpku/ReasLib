module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic
public import ReasLib.Analysis.MetricSpace.LimitAlongSet

@[expose] public section

open LimitAlongSet

section Chap03
section Section01

/- Definition 3.1: [Limiting value of a function] The limit of `f` at `x0` along `E` is
`L` if `x0` is an adherent point of `E` and for every `ε > 0` there exists `δ > 0` such
that for all `x ∈ E`, `dist x x0 < δ` implies `dist (f x) L < ε`. -/
#check (LimitAlongSet.IsLimitAlong :
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y), Prop)

/-- Helper for Proposition 3.1: equivalence between unpunctured and punctured epsilon-delta conditions. -/
lemma helperForProp_3_1_unpuncturedEpsDelta_iff_punctured
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (x0 : X) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : X,
      dist x x0 < δ → dist (f x) (f x0) < ε) ↔
    (∀ ε > 0, ∃ δ > 0, ∀ x : X,
      0 < dist x x0 ∧ dist x x0 < δ → dist (f x) (f x0) < ε) := by
  constructor
  · intro h ε ε_pos
    rcases h ε ε_pos with ⟨δ, δ_pos, hδ⟩
    refine ⟨δ, δ_pos, ?_⟩
    intro x hx
    exact hδ x hx.2
  · intro h ε ε_pos
    rcases h ε ε_pos with ⟨δ, δ_pos, hδ⟩
    refine ⟨δ, δ_pos, ?_⟩
    intro x hx
    by_cases hx0 : x = x0
    · subst hx0
      simpa [dist_self] using ε_pos
    · have hx_pos : 0 < dist x x0 := dist_pos.2 hx0
      exact hδ x ⟨hx_pos, hx⟩

/-- Helper for Proposition 3.1: punctured epsilon-delta characterization of continuity at a point. -/
lemma helperForProp_3_1_continuousAt_iff_punctured
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (x0 : X) :
    ContinuousAt f x0 ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : X,
        0 < dist x x0 ∧ dist x x0 < δ → dist (f x) (f x0) < ε := by
  simpa using
    (Metric.continuousAt_iff (f := f) (a := x0)).trans
      (helperForProp_3_1_unpuncturedEpsDelta_iff_punctured (f := f) (x0 := x0))

/-- Proposition 3.1: A function between metric spaces is continuous at `x0` iff for
every `ε > 0` there exists `δ > 0` such that `0 < dist x x0 < δ` implies
`dist (f x) (f x0) < ε`; consequently, `f` is continuous on `X` iff this holds for
all `x0`. -/
theorem continuousAt_iff_limit_and_continuous_iff_limit_all
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (x0 : X) :
    (ContinuousAt f x0 ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : X,
        0 < dist x x0 ∧ dist x x0 < δ → dist (f x) (f x0) < ε) ∧
    (Continuous f ↔
      ∀ x1 : X, ∀ ε > 0, ∃ δ > 0, ∀ x : X,
        0 < dist x x1 ∧ dist x x1 < δ → dist (f x) (f x1) < ε) := by
  constructor
  · exact helperForProp_3_1_continuousAt_iff_punctured (f := f) (x0 := x0)
  · constructor
    · intro hf x1 ε ε_pos
      have h_unpunctured := (Metric.continuous_iff (f := f)).1 hf x1
      have h_punctured :=
        (helperForProp_3_1_unpuncturedEpsDelta_iff_punctured (f := f) (x0 := x1)).1
          h_unpunctured
      exact h_punctured ε ε_pos
    · intro hf
      refine (Metric.continuous_iff (f := f)).2 ?_
      intro x1 ε ε_pos
      have h_punctured := hf x1
      have h_unpunctured :=
        (helperForProp_3_1_unpuncturedEpsDelta_iff_punctured (f := f) (x0 := x1)).2
          h_punctured
      exact h_unpunctured ε ε_pos

/-- Helper for Example 3.1.1: continuity of `x ↦ x^2 - 4` at `1`. -/
lemma helperForExample_3_1_1_continuousAt_quadraticMinusFour :
    ContinuousAt (fun x : Real => x^2 - 4) 1 := by
  have hcont : Continuous (fun x : Real => x^2 - 4) := by
    simpa [pow_two] using
      (continuous_id.mul continuous_id).sub
        (continuous_const : Continuous fun _ : Real => (4 : Real))
  exact hcont.continuousAt

/-- Example 3.1.1: If `f : Real → Real` is the function `f x = x^2 - 4`, then
`lim_{x → 1} f(x) = f(1) = 1 - 4 = -3` since `f` is continuous. -/
lemma limit_quadratic_minus_four_at_one :
    IsLimitAlong (E := (Set.univ : Set Real))
      (f := fun x : (Set.univ : Set Real) => (x : Real)^2 - 4) 1 ((1 : Real)^2 - 4) ∧
    ((1 : Real)^2 - 4 = -3) := by
  constructor
  · unfold IsLimitAlong
    constructor
    · simp
    · intro ε ε_pos
      have hcont : ContinuousAt (fun x : Real => x^2 - 4) 1 :=
        helperForExample_3_1_1_continuousAt_quadraticMinusFour
      have hεδ :
          ∀ ε > 0, ∃ δ > 0, ∀ x : Real,
            dist x 1 < δ → dist (x^2 - 4) ((1 : Real)^2 - 4) < ε :=
        (Metric.continuousAt_iff (f := fun x : Real => x^2 - 4) (a := 1)).1 hcont
      rcases hεδ ε ε_pos with ⟨δ, δ_pos, hδ⟩
      refine ⟨δ, δ_pos, ?_⟩
      intro x hx
      simpa using hδ x.1 hx
  · norm_num

/- The punctured epsilon-delta limit along `E` at `x0`, excluding the base point. -/
#check (LimitAlongSet.IsLimitAlongPunctured :
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y), Prop)

/- Helper for Proposition 3.2: points in `E ∪ {x0}` distinct from `x0` lie in `E`. -/
#check (LimitAlongSet.mem_of_mem_union_singleton_ne :
  ∀ {X : Type*} (E : Set X) (x0 x : X),
    x ∈ E ∪ ({x0} : Set X) → x ≠ x0 → x ∈ E)

/-- Helper for Proposition 3.2: if `E ⊆ {x0}`, the punctured limit holds for any `L`. -/
lemma helperForProposition_3_2_isLimitPunctured_of_subset_singleton
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (hE : E ⊆ ({x0} : Set X)) :
    IsLimitAlongPunctured E f x0 L := by
  intro ε ε_pos
  refine ⟨1, ?_, ?_⟩
  · have : (0 : ℝ) < (1 : ℝ) := by
      norm_num
    exact this
  · intro x hx
    have hx0 : (x : X) = x0 := by
      have : (x : X) ∈ ({x0} : Set X) := hE x.property
      simpa [Set.mem_singleton_iff] using this
    have hpos : (0 : ℝ) < dist (x : X) x0 := hx.1
    have hpos0 : (0 : ℝ) < 0 := by
      have hpos' := hpos
      rw [hx0] at hpos'
      rw [dist_self] at hpos'
      exact hpos'
    have hfalse : False := (lt_irrefl 0 hpos0)
    exact hfalse.elim

/-- Helper for Proposition 3.2: if `E ⊆ {x0}`, the sequential condition is vacuous. -/
lemma helperForProposition_3_2_seqCondition_of_subset_singleton
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (hE : E ⊆ ({x0} : Set X)) :
    (∀ x : ℕ → E,
      Filter.Tendsto (fun n => (x n : X)) Filter.atTop (nhds x0) →
      (∀ n, (x n : X) ≠ x0) →
        Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds L)) := by
  intro x hx_tendsto hx_ne
  have hx0 : (x 0 : X) = x0 := by
    have : (x 0 : X) ∈ ({x0} : Set X) := hE (x 0).property
    simpa [Set.mem_singleton_iff] using this
  have hfalse : False := (hx_ne 0) hx0
  exact hfalse.elim

/-- Helper for Proposition 3.2: if `E ⊆ {x0}`, the open-set condition is vacuous. -/
lemma helperForProposition_3_2_openCondition_of_subset_singleton
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (hE : E ⊆ ({x0} : Set X)) :
    (∀ V : Set Y, IsOpen V → L ∈ V →
      ∃ U : Set X, IsOpen U ∧ x0 ∈ U ∧
        ∀ x : E, x.1 ∈ U → x.1 ≠ x0 → f x ∈ V) := by
  intro V hV hL
  refine ⟨Set.univ, isOpen_univ, ?_, ?_⟩
  · simp
  · intro x hxU hx_ne
    have hx0 : (x : X) = x0 := by
      have : (x : X) ∈ ({x0} : Set X) := hE x.property
      simpa [Set.mem_singleton_iff] using this
    exact (hx_ne hx0).elim

/- The extension of `f` to `E ∪ {x0}` taking the value `L` at `x0`. -/
#check (LimitAlongSet.limitExtension :
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y),
      {x : X // x ∈ E ∪ {x0}} → Y)

/-- Helper for Proposition 3.2: points of `E ∪ {x0}` are equal to `x0` when `E ⊆ {x0}`. -/
lemma helperForProposition_3_2_eq_x0_of_mem_union_singleton
    {X : Type*} (E : Set X) (x0 : X)
    (hE : E ⊆ ({x0} : Set X)) :
    ∀ x : {x : X // x ∈ E ∪ {x0}}, (x : X) = x0 := by
  intro x
  by_cases hx0 : (x : X) = x0
  · exact hx0
  · have hxE : (x : X) ∈ E :=
      mem_of_mem_union_singleton_ne E x0 (x : X) x.property hx0
    have hx0' : (x : X) = x0 := by
      have : (x : X) ∈ ({x0} : Set X) := hE hxE
      simpa [Set.mem_singleton_iff] using this
    exact hx0'

/- Helper for Proposition 3.2: the limit extension takes value `L` when `x = x0`. -/
#check (LimitAlongSet.limitExtension_eq_L_of_eq :
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (x : {x : X // x ∈ E ∪ {x0}}) (hx : (x : X) = x0),
      LimitAlongSet.limitExtension E f x0 L x = L)

/- The base point `x0` lies in `E ∪ {x0}`. -/
#check (LimitAlongSet.mem_union_singleton_self :
  ∀ {X : Type*} (E : Set X) (x0 : X), x0 ∈ E ∪ {x0})

/-- Helper for Proposition 3.2: continuity of the limit extension for `E ⊆ {x0}`. -/
lemma helperForProposition_3_2_continuousAt_limitExtension_of_subset_singleton
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (hE : E ⊆ ({x0} : Set X)) :
    ContinuousAt (limitExtension E f x0 L) ⟨x0, mem_union_singleton_self E x0⟩ := by
  have hpos : (0 : ℝ) < (1 : ℝ) := by
    norm_num
  refine
    (Metric.continuousAt_iff
        (f := limitExtension E f x0 L)
        (a := ⟨x0, mem_union_singleton_self E x0⟩)).2 ?_
  intro ε ε_pos
  refine ⟨1, hpos, ?_⟩
  intro x hx
  have hx0 : (x : X) = x0 :=
    helperForProposition_3_2_eq_x0_of_mem_union_singleton E x0 hE x
  have hxg : limitExtension E f x0 L x = L :=
    limitExtension_eq_L_of_eq E f x0 L x hx0
  have hx0g :
      limitExtension E f x0 L ⟨x0, mem_union_singleton_self E x0⟩ = L :=
    limitExtension_eq_L_of_eq E f x0 L
      ⟨x0, mem_union_singleton_self E x0⟩ rfl
  have hdist :
      dist (limitExtension E f x0 L x)
        (limitExtension E f x0 L ⟨x0, mem_union_singleton_self E x0⟩) = 0 := by
    simp [hxg, hx0g]
  have hlt :
      dist (limitExtension E f x0 L x)
        (limitExtension E f x0 L ⟨x0, mem_union_singleton_self E x0⟩) < ε := by
    simpa [hdist] using ε_pos
  exact hlt

/- Helper for Proposition 3.2: punctured epsilon-delta limit iff sequential criterion. -/
#check (LimitAlongSet.IsLimitAlongPunctured_iff_sequence :
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y),
      LimitAlongSet.IsLimitAlongPunctured E f x0 L ↔
        (∀ x : ℕ → E,
          Filter.Tendsto (fun n => (x n : X)) Filter.atTop (nhds x0) →
          (∀ n, (x n : X) ≠ x0) →
            Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds L)))

/- Helper for Proposition 3.2: punctured epsilon-delta limit iff open-set criterion. -/
#check (LimitAlongSet.IsLimitAlongPunctured_iff_open :
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y),
      LimitAlongSet.IsLimitAlongPunctured E f x0 L ↔
        (∀ V : Set Y, IsOpen V → L ∈ V →
          ∃ U : Set X, IsOpen U ∧ x0 ∈ U ∧
            ∀ x : E, x.1 ∈ U → x.1 ≠ x0 → f x ∈ V))

/-- Helper for Proposition 3.2: isolated-point counterexample to the extra clause. -/
lemma helperForProposition_3_2_counterexample_isolated_point :
    ∃ (E : Set Real) (f : E → Real) (x0 L : Real),
      x0 ∈ closure E ∧
      IsLimitAlongPunctured E f x0 L ∧
      (∀ x : ℕ → E,
        Filter.Tendsto (fun n => (x n : Real)) Filter.atTop (nhds x0) →
        (∀ n, (x n : Real) ≠ x0) →
          Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds L)) ∧
      (∀ V : Set Real, IsOpen V → L ∈ V →
        ∃ U : Set Real, IsOpen U ∧ x0 ∈ U ∧
          ∀ x : E, x.1 ∈ U → x.1 ≠ x0 → f x ∈ V) ∧
      ContinuousAt (limitExtension E f x0 L) ⟨x0, mem_union_singleton_self E x0⟩ ∧
      (∃ hx0E : x0 ∈ E, ContinuousAt f ⟨x0, hx0E⟩ ∧ f ⟨x0, hx0E⟩ ≠ L) := by
  refine ⟨({0} : Set Real), (fun _ : ({0} : Set Real) => (0 : Real)),
    (0 : Real), (1 : Real), ?_⟩
  have hE : ({0} : Set Real) ⊆ ({0} : Set Real) := by
    intro x hx
    exact hx
  have hx0E : (0 : Real) ∈ ({0} : Set Real) := by
    simp
  have hx0cl : (0 : Real) ∈ closure ({0} : Set Real) := by
    exact subset_closure hx0E
  refine ⟨hx0cl, ?_⟩
  have hpunct :
      IsLimitAlongPunctured ({0} : Set Real)
        (fun _ : ({0} : Set Real) => (0 : Real)) 0 1 :=
    helperForProposition_3_2_isLimitPunctured_of_subset_singleton
      ({0} : Set Real) (fun _ : ({0} : Set Real) => (0 : Real)) 0 1 hE
  refine ⟨hpunct, ?_⟩
  have hseq :
      (∀ x : ℕ → ({0} : Set Real),
        Filter.Tendsto (fun n => (x n : Real)) Filter.atTop (nhds 0) →
        (∀ n, (x n : Real) ≠ 0) →
          Filter.Tendsto (fun n => (fun _ : ({0} : Set Real) => (0 : Real)) (x n))
            Filter.atTop (nhds 1)) :=
    helperForProposition_3_2_seqCondition_of_subset_singleton
      ({0} : Set Real) (fun _ : ({0} : Set Real) => (0 : Real)) 0 1 hE
  refine ⟨hseq, ?_⟩
  have hopen :
      (∀ V : Set Real, IsOpen V → (1 : Real) ∈ V →
        ∃ U : Set Real, IsOpen U ∧ (0 : Real) ∈ U ∧
          ∀ x : ({0} : Set Real), x.1 ∈ U → x.1 ≠ (0 : Real) →
            (fun _ : ({0} : Set Real) => (0 : Real)) x ∈ V) :=
    helperForProposition_3_2_openCondition_of_subset_singleton
      ({0} : Set Real) (fun _ : ({0} : Set Real) => (0 : Real)) 0 1 hE
  refine ⟨hopen, ?_⟩
  have hcont :
      ContinuousAt
        (limitExtension ({0} : Set Real) (fun _ : ({0} : Set Real) => (0 : Real)) 0 1)
        ⟨0, mem_union_singleton_self ({0} : Set Real) 0⟩ :=
    helperForProposition_3_2_continuousAt_limitExtension_of_subset_singleton
      ({0} : Set Real) (fun _ : ({0} : Set Real) => (0 : Real)) 0 1 hE
  refine ⟨hcont, ?_⟩
  refine ⟨hx0E, ?_⟩
  have hcontf :
      ContinuousAt (fun _ : ({0} : Set Real) => (0 : Real)) ⟨0, hx0E⟩ := by
    simpa using
      (continuousAt_const :
        ContinuousAt (fun _ : ({0} : Set Real) => (0 : Real)) ⟨0, hx0E⟩)
  refine ⟨hcontf, ?_⟩
  simp

/- Helper for Proposition 3.2: a non-isolated base point forces `f x0 = L` from a punctured limit and continuity on `E`. -/
#check (LimitAlongSet.value_eq_of_puncturedLimit_and_continuousAt :
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (hx0cl : x0 ∈ closure (E \ {x0})),
      LimitAlongSet.IsLimitAlongPunctured E f x0 L →
        ∀ hx0E : x0 ∈ E, ContinuousAt f ⟨x0, hx0E⟩ → f ⟨x0, hx0E⟩ = L)

/- Proposition 3.2: Let `E ⊆ X` and `f : E → Y`, and let `x0` be an adherent point
of `E` with `L ∈ Y`. The following are equivalent: (a) the punctured epsilon-delta
limit of `f` along `E` at `x0` equals `L`; (b) for every sequence in `E` converging
to `x0` with all terms distinct from `x0`, the sequence of `f`-values converges to
`L`; (c) for every open `V ⊆ Y` with `L ∈ V`, there is an open `U ⊆ X` with `x0 ∈ U`
such that `f(U ∩ E \ {x0}) ⊆ V`; (d) the extension `g` to `E ∪ {x0}` with `g(x0)=L`
and `g|_{E\{x0}} = f` is continuous at `x0`, and if `x0 ∈ E` and `f` is continuous
at `x0` (as a function on `E`), then `f x0 = L`. -/
#check (LimitAlongSet.limit_along_equiv_sequence_open_continuous :
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y),
      x0 ∈ closure E →
        ((LimitAlongSet.IsLimitAlongPunctured E f x0 L) ↔
          (∀ x : ℕ → E,
            Filter.Tendsto (fun n => (x n : X)) Filter.atTop (nhds x0) →
            (∀ n, (x n : X) ≠ x0) →
              Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds L))) ∧
        ((∀ x : ℕ → E,
            Filter.Tendsto (fun n => (x n : X)) Filter.atTop (nhds x0) →
            (∀ n, (x n : X) ≠ x0) →
              Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds L)) ↔
          (∀ V : Set Y, IsOpen V → L ∈ V →
            ∃ U : Set X, IsOpen U ∧ x0 ∈ U ∧
              ∀ x : E, x.1 ∈ U → x.1 ≠ x0 → f x ∈ V)) ∧
        ((∀ V : Set Y, IsOpen V → L ∈ V →
            ∃ U : Set X, IsOpen U ∧ x0 ∈ U ∧
              ∀ x : E, x.1 ∈ U → x.1 ≠ x0 → f x ∈ V) ↔
          (ContinuousAt (LimitAlongSet.limitExtension E f x0 L)
              ⟨x0, LimitAlongSet.mem_union_singleton_self E x0⟩ ∧
            (x0 ∈ closure (E \ {x0}) →
              ∀ hx0E : x0 ∈ E, ContinuousAt f ⟨x0, hx0E⟩ → f ⟨x0, hx0E⟩ = L))))

/- Proposition 3.3: [Uniqueness of limit] If the limit of `f` at `x0` along `E`
equals both `L` and `M`, then `L = M`. -/
#check (LimitAlongSet.limit_along_unique :
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L M : Y),
      LimitAlongSet.IsLimitAlong E f x0 L → LimitAlongSet.IsLimitAlong E f x0 M → L = M)

end Section01
end Chap03
