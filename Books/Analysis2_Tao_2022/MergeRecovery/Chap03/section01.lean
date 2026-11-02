module

public import Analysis2_Tao_2022.Chap03.section01
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Basic
public import ReasLib.Analysis.MetricSpace.LimitAlongSet
public import ReasLib.MergeRecovery.PrivateAccess

@[expose] public section

section

open LimitAlongSet

section Chap03
section Section01

/- Definition 3.1: [Limiting value of a function] The limit of `f` at `x0` along `E` is
`L` if `x0` is an adherent point of `E` and for every `ε > 0` there exists `δ > 0` such
that for all `x ∈ E`, `dist x x0 < δ` implies `dist (f x) L < ε`. -/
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

/- Helper for Proposition 3.1: punctured epsilon-delta characterization of continuity at a point. -/
lemma helperForProp_3_1_continuousAt_iff_punctured
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (x0 : X) :
    ContinuousAt f x0 ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : X,
        0 < dist x x0 ∧ dist x x0 < δ → dist (f x) (f x0) < ε := by
  simpa using
    (Metric.continuousAt_iff (f := f) (a := x0)).trans
      (helperForProp_3_1_unpuncturedEpsDelta_iff_punctured (f := f) (x0 := x0))

/- Proposition 3.1: A function between metric spaces is continuous at `x0` iff for
every `ε > 0` there exists `δ > 0` such that `0 < dist x x0 < δ` implies
`dist (f x) (f x0) < ε`; consequently, `f` is continuous on `X` iff this holds for
all `x0`. -/
lemma helperForExample_3_1_1_continuousAt_quadraticMinusFour :
    ContinuousAt (fun x : Real => x^2 - 4) 1 := by
  have hcont : Continuous (fun x : Real => x^2 - 4) := by
    simpa [pow_two] using!
      (continuous_id.mul continuous_id).sub
        (continuous_const : Continuous fun _ : Real => (4 : Real))
  exact hcont.continuousAt

/- Example 3.1.1: If `f : Real → Real` is the function `f x = x^2 - 4`, then
`lim_{x → 1} f(x) = f(1) = 1 - 4 = -3` since `f` is continuous. -/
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

/- Helper for Proposition 3.2: if `E ⊆ {x0}`, the sequential condition is vacuous. -/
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

/- Helper for Proposition 3.2: if `E ⊆ {x0}`, the open-set condition is vacuous. -/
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
end Section01
end Chap03
