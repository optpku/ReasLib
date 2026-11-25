module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Abs

@[expose] public section

/-- `|x|` is not real analytic at `0`. -/
lemma Real.not_analyticAt_abs_zero :
    ¬AnalyticAt ℝ (fun x : ℝ => |x|) 0 := by
  intro hAnalytic
  have hDiffAbs : DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
    simpa using hAnalytic.differentiableAt
  exact
    (not_differentiableAt_abs_zero : ¬DifferentiableAt ℝ (fun x : ℝ => |x|) 0) hDiffAbs

/-- at positive points, `|x|` agrees locally with `x`. -/
private lemma Real.AbsAnalytic.eventuallyEq_id_of_pos
    {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ => |x|) =ᶠ[nhds a] (fun x : ℝ => x) := by
  filter_upwards [Ioi_mem_nhds ha] with x hx
  have hxPos : 0 < x := by
    simpa using hx
  simp [abs_of_pos hxPos]

/-- at negative points, `|x|` agrees locally with `-x`. -/
private lemma Real.AbsAnalytic.eventuallyEq_neg_of_neg
    {a : ℝ} (ha : a < 0) :
    (fun x : ℝ => |x|) =ᶠ[nhds a] (fun x : ℝ => -x) := by
  filter_upwards [Iio_mem_nhds ha] with x hx
  have hxNeg : x < 0 := by
    simpa using hx
  simp [abs_of_neg hxNeg]

/-- `|x|` is real analytic at every nonzero real point. -/
lemma Real.analyticAt_abs_of_ne_zero
    {a : ℝ} (ha : a ≠ 0) :
    AnalyticAt ℝ (fun x : ℝ => |x|) a := by
  have hzero : 0 ≠ a := ha.symm
  rcases lt_or_gt_of_ne hzero with hpos | hneg
  · have hEq : (fun x : ℝ => x) =ᶠ[nhds a] (fun x : ℝ => |x|) :=
      (Real.AbsAnalytic.eventuallyEq_id_of_pos hpos).symm
    exact (analyticAt_id (𝕜 := ℝ) (z := a)).congr hEq
  · have hEq : (fun x : ℝ => -x) =ᶠ[nhds a] (fun x : ℝ => |x|) :=
      (Real.AbsAnalytic.eventuallyEq_neg_of_neg hneg).symm
    have hNegId : AnalyticAt ℝ (fun x : ℝ => -x) a :=
      (analyticAt_id (𝕜 := ℝ) (z := a)).neg
    exact hNegId.congr hEq

/-- for `f(x) = |x|`, the function is not differentiable at `0`, hence
not real analytic at `0`; moreover, for every `a ≠ 0`, `f` is real analytic at `a`. -/
theorem Real.abs_analyticity :
    ¬DifferentiableAt ℝ (fun x : ℝ => |x|) 0 ∧
      ¬AnalyticAt ℝ (fun x : ℝ => |x|) 0 ∧
        ∀ a : ℝ, a ≠ 0 → AnalyticAt ℝ (fun x : ℝ => |x|) a := by
  constructor
  · simpa using
      (not_differentiableAt_abs_zero : ¬DifferentiableAt ℝ (fun x : ℝ => |x|) 0)
  constructor
  · exact Real.not_analyticAt_abs_zero
  · intro a ha
    exact Real.analyticAt_abs_of_ne_zero ha
