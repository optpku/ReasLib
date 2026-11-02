module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Data.Real.Basic

@[expose] public section

open Filter Topology

namespace Real

/-- A real function is differentiable at a point belonging to a set when its
punctured difference quotient has a limit along the ambient real line. -/
def DifferentiableAtOn (I : Set ℝ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  c ∈ I ∧
    ∃ L : ℝ,
      Tendsto (fun x => (f x - f c) / (x - c))
        (nhdsWithin c {x | x ≠ c}) (𝓝 L)

/-- The derivative value selected from an existing difference-quotient limit. -/
noncomputable def derivativeAtOn (I : Set ℝ) (f : ℝ → ℝ) (c : ℝ)
    (h : DifferentiableAtOn I f c) : ℝ :=
  Classical.choose h.2

/-- Existence of an ambient difference-quotient limit at a point of a set is
equivalent to membership together with existence of a derivative. -/
lemma differentiableAtOn_iff_hasDerivAt {I : Set ℝ} {f : ℝ → ℝ} {c : ℝ} :
    DifferentiableAtOn I f c ↔ c ∈ I ∧ ∃ L : ℝ, HasDerivAt f L c := by
  constructor
  · rintro ⟨hcI, L, hL⟩
    refine ⟨hcI, L, ?_⟩
    apply (hasDerivAt_iff_tendsto_slope).2
    simpa [slope_fun_def_field] using! hL
  · rintro ⟨hcI, L, hL⟩
    refine ⟨hcI, L, ?_⟩
    have hL' : Tendsto (slope f c) (𝓝[≠] c) (𝓝 L) :=
      (hasDerivAt_iff_tendsto_slope).1 hL
    simpa [slope_fun_def_field] using! hL'

/-- The selected derivative is the limit of the original punctured quotient. -/
lemma derivativeAtOn_spec (I : Set ℝ) (f : ℝ → ℝ) (c : ℝ)
    (h : DifferentiableAtOn I f c) :
    Tendsto (fun x => (f x - f c) / (x - c))
      (nhdsWithin c {x | x ≠ c}) (𝓝 (derivativeAtOn I f c h)) :=
  Classical.choose_spec h.2

/-- The selected difference-quotient limit is a derivative of the function. -/
lemma hasDerivAt_derivativeAtOn (I : Set ℝ) (f : ℝ → ℝ) (c : ℝ)
    (h : DifferentiableAtOn I f c) :
    HasDerivAt f (derivativeAtOn I f c h) c := by
  apply hasDerivAt_iff_tendsto_slope.2
  simpa [slope_fun_def_field] using! derivativeAtOn_spec I f c h

/-- The derivative selected from a difference-quotient limit equals `deriv`. -/
lemma derivativeAtOn_eq_deriv (I : Set ℝ) (f : ℝ → ℝ) (c : ℝ)
    (h : DifferentiableAtOn I f c) :
    derivativeAtOn I f c h = deriv f c :=
  (hasDerivAt_derivativeAtOn I f c h).deriv.symm

/-- Ambient difference-quotient differentiability on a set is membership
together with differentiability at the point. -/
lemma differentiableAtOn_iff {I : Set ℝ} {f : ℝ → ℝ} {c : ℝ} :
    DifferentiableAtOn I f c ↔ c ∈ I ∧ DifferentiableAt ℝ f c := by
  rw [differentiableAtOn_iff_hasDerivAt]
  constructor
  · rintro ⟨hcI, L, hL⟩
    exact ⟨hcI, hL.differentiableAt⟩
  · rintro ⟨hcI, hf⟩
    exact ⟨hcI, deriv f c, hf.hasDerivAt⟩

/-- A function with an ambient derivative at every point of a set has a
derivative function on that set's subtype. -/
noncomputable def derivativeOn (I : Set ℝ) (f : ℝ → ℝ)
    (h : ∀ c ∈ I, DifferentiableAtOn I f c) : I → ℝ :=
  fun x => derivativeAtOn I f x.1 (h x.1 x.property)

/-- Evaluation of the derivative function is the pointwise selected derivative. -/
lemma derivativeOn_apply (I : Set ℝ) (f : ℝ → ℝ)
    (h : ∀ c ∈ I, DifferentiableAtOn I f c) (x : I) :
    derivativeOn I f h x = derivativeAtOn I f x.1 (h x.1 x.property) := rfl

/-- The subtype derivative function is the restriction of `deriv` to the set. -/
lemma derivativeOn_eq_deriv (I : Set ℝ) (f : ℝ → ℝ)
    (h : ∀ c ∈ I, DifferentiableAtOn I f c) :
    derivativeOn I f h = fun x : I => deriv f x := by
  funext x
  exact derivativeAtOn_eq_deriv I f x.1 (h x.1 x.property)

/-- The slope of the absolute-value function from zero to a positive point is one. -/
lemma slope_abs_zero_pos {x : ℝ} (hx : 0 < x) :
    slope (fun x : ℝ => |x|) 0 x = 1 := by
  have hx_ne : x ≠ 0 := ne_of_gt hx
  simp [slope_def_field, abs_zero, abs_of_pos hx, hx_ne]

/-- The slope of the absolute-value function from zero to a negative point is minus one. -/
lemma slope_abs_zero_neg {x : ℝ} (hx : x < 0) :
    slope (fun x : ℝ => |x|) 0 x = -1 := by
  have hx_ne : x ≠ 0 := ne_of_lt hx
  have hx_div : (-x) / x = -1 := by
    have hx_self : x / x = (1 : ℝ) := by simpa using div_self hx_ne
    simp [neg_div, hx_self]
  simp [slope_def_field, abs_zero, abs_of_neg hx, hx_div]

end Real
