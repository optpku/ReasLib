module

public import ReasLib.Topology.BoundedFunction
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

section Chap03
section Section04

/- Definition 3.5 (Space of bounded functions): for metric spaces `X` and `Y`, define
`B(X → Y)` as the set of functions `f : X → Y` for which there exist `y0 : Y` and
`M < ∞` such that `dist (f x) y0 ≤ M` for all `x : X`. -/
#check (BoundedFunction.space :
    ∀ (X Y : Type*) [MetricSpace Y], Set (X → Y))

/- Definition 3.6: [Uniform (supremum) metric] If `X` is nonempty, define
`d_∞(f,g) = sup_{x ∈ X} dist (f x) (g x)` for `f,g ∈ B(X → Y)`; if `X` is empty, set
`d_∞(f,g) = 0` for all `f,g ∈ B(X → Y)`. -/
#check (BoundedFunction.uniformDist :
    ∀ (X Y : Type*) [MetricSpace Y],
      {f : X → Y // f ∈ BoundedFunction.space X Y} →
      {f : X → Y // f ∈ BoundedFunction.space X Y} → ℝ)

/- Definition 3.7 [Bounded continuous functions]: for metric spaces `X` and `Y`, define
`C(X → Y)` as the set of bounded functions `f : X → Y` that are continuous. -/
#check (BoundedFunction.continuousSpace :
    ∀ (X Y : Type*) [MetricSpace X] [MetricSpace Y], Set (X → Y))

/- The unit interval as a subtype of `ℝ`. -/
#check (unitInterval : Set ℝ)

/-- The function `x ↦ 2x` on the unit interval is bounded. -/
lemma doubleOnUnitInterval_bounded :
    (fun x : unitInterval => (2:ℝ) * x.1) ∈
      BoundedFunction.space unitInterval ℝ := by
  refine ⟨0, 2, ?_⟩
  intro x
  have hx0 : 0 ≤ x.1 := x.2.1
  have hx1 : x.1 ≤ 1 := x.2.2
  have hmul_nonneg : 0 ≤ (2:ℝ) * x.1 := by
    have h2 : 0 ≤ (2:ℝ) := by norm_num
    exact mul_nonneg h2 hx0
  have hmul_le : (2:ℝ) * x.1 ≤ 2 := by
    have h2 : 0 ≤ (2:ℝ) := by norm_num
    have h := mul_le_mul_of_nonneg_left hx1 h2
    simpa using h
  calc
    dist ((2:ℝ) * x.1) 0 = |(2:ℝ) * x.1 - 0| := by
      simp
    _ = |(2:ℝ) * x.1| := by simp
    _ = (2:ℝ) * x.1 := by simp [abs_of_nonneg hmul_nonneg]
    _ ≤ (2:ℝ) := hmul_le

/-- The function `x ↦ 3x` on the unit interval is bounded. -/
lemma tripleOnUnitInterval_bounded :
    (fun x : unitInterval => (3:ℝ) * x.1) ∈
      BoundedFunction.space unitInterval ℝ := by
  refine ⟨0, 3, ?_⟩
  intro x
  have hx0 : 0 ≤ x.1 := x.2.1
  have hx1 : x.1 ≤ 1 := x.2.2
  have hmul_nonneg : 0 ≤ (3:ℝ) * x.1 := by
    have h3 : 0 ≤ (3:ℝ) := by norm_num
    exact mul_nonneg h3 hx0
  have hmul_le : (3:ℝ) * x.1 ≤ 3 := by
    have h3 : 0 ≤ (3:ℝ) := by norm_num
    have h := mul_le_mul_of_nonneg_left hx1 h3
    simpa using h
  calc
    dist ((3:ℝ) * x.1) 0 = |(3:ℝ) * x.1 - 0| := by
      simp
    _ = |(3:ℝ) * x.1| := by simp
    _ = (3:ℝ) * x.1 := by simp [abs_of_nonneg hmul_nonneg]
    _ ≤ (3:ℝ) := hmul_le

/-- The function `x ↦ 2x` on the unit interval, as an element of the bounded function space. -/
def doubleOnUnitInterval :
    {f : unitInterval -> ℝ // f ∈ BoundedFunction.space unitInterval ℝ} :=
  ⟨fun x : unitInterval => (2:ℝ) * x.1, doubleOnUnitInterval_bounded⟩

/-- The function `x ↦ 3x` on the unit interval, as an element of the bounded function space. -/
def tripleOnUnitInterval :
    {f : unitInterval -> ℝ // f ∈ BoundedFunction.space unitInterval ℝ} :=
  ⟨fun x : unitInterval => (3:ℝ) * x.1, tripleOnUnitInterval_bounded⟩

/- Helper for Example 3.4.3: the unit interval subtype is nonempty. -/
#check (not_isEmpty_of_nonempty unitInterval : ¬ IsEmpty unitInterval)

/-- Helper for Example 3.4.3: the distance between `2x` and `3x` is `x` on `[0,1]`. -/
lemma helperForExample_3_4_3_dist_double_triple :
    ∀ x : unitInterval, dist ((2:ℝ) * x.1) ((3:ℝ) * x.1) = x.1 := by
  intro x
  have hx0 : 0 ≤ x.1 := x.2.1
  calc
    dist ((2:ℝ) * x.1) ((3:ℝ) * x.1) = |(2:ℝ) * x.1 - (3:ℝ) * x.1| := by
      simp [Real.dist_eq]
    _ = |-(x.1)| := by ring_nf
    _ = |x.1| := by simp
    _ = x.1 := by simp [abs_of_nonneg hx0]

/- Helper for Example 3.4.3: the range of the coercion from `[0,1]` is `Set.Icc 0 1`. -/
#check (Subtype.range_coe : Set.range (fun x : unitInterval => x.1) = Set.Icc (0 : ℝ) 1)

/-- Example 3.4.3: for `X = [0,1]` and `Y = ℝ` with the usual metrics, if
`f(x)=2x` and `g(x)=3x`, then `d_∞(f,g)=1`. -/
lemma uniformSupMetric_double_triple_unitInterval :
    BoundedFunction.uniformDist unitInterval ℝ doubleOnUnitInterval tripleOnUnitInterval = 1 := by
  calc
    BoundedFunction.uniformDist unitInterval ℝ doubleOnUnitInterval tripleOnUnitInterval
        =
        sSup
          (Set.range
            (fun x : unitInterval =>
              dist ((2:ℝ) * x.1) ((3:ℝ) * x.1))) := by
          simp [BoundedFunction.uniformDist, doubleOnUnitInterval, tripleOnUnitInterval]
    _ = sSup (Set.range (fun x : unitInterval => x.1)) := by
          refine congrArg sSup ?_
          ext y
          constructor
          · intro hy
            rcases hy with ⟨x, rfl⟩
            refine ⟨x, ?_⟩
            exact (helperForExample_3_4_3_dist_double_triple x).symm
          · intro hy
            rcases hy with ⟨x, rfl⟩
            refine ⟨x, ?_⟩
            exact helperForExample_3_4_3_dist_double_triple x
    _ = sSup (Set.Icc (0:ℝ) 1) := by
          rw [Subtype.range_coe]
    _ = 1 := by
          simp [csSup_Icc (a:=(0:ℝ)) (b:=1) zero_le_one]

/- Helper for Proposition 3.4.4: the range of pointwise distances is bounded above. -/
#check (BoundedFunction.bddAbove_range_dist :
    ∀ {X Y : Type*} [MetricSpace Y]
      (f g : {f : X → Y // f ∈ BoundedFunction.space X Y}),
      BddAbove (Set.range (fun x : X => dist (f.1 x) (g.1 x))))

/- Helper for Proposition 3.4.4: each pointwise distance is bounded by the uniform metric. -/
#check (BoundedFunction.dist_le_uniformDist :
    ∀ {X Y : Type*} [MetricSpace Y] (_hX : ¬ IsEmpty X)
      (f g : {f : X → Y // f ∈ BoundedFunction.space X Y}) (x : X),
      dist (f.1 x) (g.1 x) ≤ BoundedFunction.uniformDist X Y f g)

/- Helper for Proposition 3.4.4: a uniform pointwise bound controls the uniform metric. -/
#check (BoundedFunction.uniformDist_le_of_forall_dist_le :
    ∀ {X Y : Type*} [MetricSpace Y] (_hX : ¬ IsEmpty X)
      (f g : {f : X → Y // f ∈ BoundedFunction.space X Y}) (R : ℝ)
      (_hR : ∀ x : X, dist (f.1 x) (g.1 x) ≤ R),
      BoundedFunction.uniformDist X Y f g ≤ R)

/- Helper for Proposition 3.4.4: the uniform metric is nonnegative. -/
#check (BoundedFunction.uniformDist_nonneg :
    ∀ {X Y : Type*} [MetricSpace Y]
      (f g : {f : X → Y // f ∈ BoundedFunction.space X Y}),
      0 ≤ BoundedFunction.uniformDist X Y f g)

/- Proposition 3.4.4: Let `X` and `Y` be metric spaces and let `f^{(n)}` be a sequence in
`B(X → Y)` with `f ∈ B(X → Y)`. Then the following are equivalent: (1) `d_∞(f^{(n)}, f) → 0`
as `n → ∞`; (2) `f^{(n)} → f` uniformly on `X` (i.e. the usual `ε`–`N` condition). -/
#check (BoundedFunction.tendsto_uniformDist_iff_tendstoUniformly :
    ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y]
      (fseq : ℕ → {f : X → Y // f ∈ BoundedFunction.space X Y})
      (f : {f : X → Y // f ∈ BoundedFunction.space X Y}),
      (Filter.Tendsto (fun n => BoundedFunction.uniformDist X Y (fseq n) f)
        Filter.atTop (nhds (0 : ℝ))) ↔
        TendstoUniformly (fun n => (fseq n).1) f.1 Filter.atTop)

/- Proposition 3.4.5 (Inclusion into bounded functions): for metric spaces `X` and `Y`,
`C(X → Y)` is a subset of `B(X → Y)`. -/
#check (BoundedFunction.continuousSpace_subset_space :
    ∀ (X Y : Type*) [MetricSpace X] [MetricSpace Y],
      BoundedFunction.continuousSpace X Y ⊆ BoundedFunction.space X Y)

section
variable (X Y : Type*) [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]

/- Theorem 3.4.5 (Completeness of bounded continuous functions): for metric spaces `X` and `Y`
with `Y` complete, the space of bounded continuous functions `C(X → Y)` is complete with
respect to the uniform metric (equivalently, every Cauchy sequence converges uniformly to a
bounded continuous function). -/
#check (BoundedContinuousFunction.instCompleteSpace :
    CompleteSpace (BoundedContinuousFunction X Y))

end

section
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (fseq : ℕ → X → Y) (f : X → Y)
    (hcont : ∀ n, Continuous (fseq n))
    (hconv : TendstoUniformly fseq f Filter.atTop)

/- Proposition 3.4.6 (Uniform limits preserve continuity): let `X` and `Y` be metric spaces.
If `(fseq n)` is a sequence of functions `X → Y` converging uniformly to `f` (with respect to
the uniform metric), and each `fseq n` is continuous, then `f` is continuous. -/
#check (TendstoUniformly.continuous hconv (Filter.Frequently.of_forall hcont) : Continuous f)

end

end Section04
end Chap03
