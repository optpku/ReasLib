module

public import ReasLib.Analysis.Convex.FirstOrder
public import ReasLib.Analysis.Calculus.Gradient.Monotonicity
public import ReasLib.Analysis.Calculus.Gradient.LineDeriv
public import ReasLib.LinearAlgebra.AffineMap

public section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `J` is Fréchet differentiable on a convex set `C` and its gradient is monotone
there, the derivative of its restriction to any segment in `C` is monotone on `(0, 1)`. -/
lemma monotoneOn_deriv_lineMap_of_gradientMonotoneOn
    (J : H → ℝ) {C : Set H} (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x)
    (hmono : GradientMonotoneOn J C) {x y : H} (hx : x ∈ C) (hy : y ∈ C) :
    MonotoneOn (deriv (fun t : ℝ ↦ J (AffineMap.lineMap x y t))) (Set.Ioo (0 : ℝ) 1) := by
  rw [gradientMonotoneOn_iff] at hmono
  intro t₁ ht₁ t₂ ht₂ ht12
  rcases eq_or_lt_of_le ht12 with rfl | ht12
  · exact le_rfl
  · -- Compare the gradients at the two points of the segment and rewrite the result in 1D.
    have hz₁ : AffineMap.lineMap x y t₁ ∈ C := hC.lineMap_mem hx hy ⟨ht₁.1.le, ht₁.2.le⟩
    have hz₂ : AffineMap.lineMap x y t₂ ∈ C := hC.lineMap_mem hx hy ⟨ht₂.1.le, ht₂.2.le⟩
    have hsegment :
        0 ≤ inner ℝ (gradient J (AffineMap.lineMap x y t₂) - gradient J (AffineMap.lineMap x y t₁))
          (AffineMap.lineMap x y t₂ - AffineMap.lineMap x y t₁) := by
      exact hmono hz₂ hz₁
    have hsegment' := hsegment
    rw [AffineMap.lineMap_sub_lineMap, inner_smul_right, inner_sub_left] at hsegment'
    have hdiffInner :
        0 ≤
          inner ℝ (gradient J (AffineMap.lineMap x y t₂)) (y - x) -
            inner ℝ (gradient J (AffineMap.lineMap x y t₁)) (y - x) := by
      exact nonneg_of_mul_nonneg_right hsegment' (sub_pos.mpr ht12)
    have hdiff :
        0 ≤
          deriv (fun t : ℝ ↦ J (AffineMap.lineMap x y t)) t₂ -
            deriv (fun t : ℝ ↦ J (AffineMap.lineMap x y t)) t₁ := by
      simpa [deriv_lineMap_eq_inner_gradient J x y t₂ (hJ _ hz₂),
        deriv_lineMap_eq_inner_gradient J x y t₁ (hJ _ hz₁)] using hdiffInner
    exact sub_nonneg.mp hdiff

/-- If `J` is Fréchet differentiable on a convex set `C` and its gradient is strictly
monotone there, the derivative of its restriction to a segment with distinct endpoints
in `C` is strictly monotone on `(0, 1)`. -/
lemma strictMonoOn_deriv_lineMap_of_gradientStrictMonotoneOn
    (J : H → ℝ) {C : Set H} (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x)
    (hmono : GradientStrictMonotoneOn J C) {x y : H} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    StrictMonoOn (deriv (fun t : ℝ ↦ J (AffineMap.lineMap x y t))) (Set.Ioo (0 : ℝ) 1) := by
  rw [gradientStrictMonotoneOn_iff] at hmono
  intro t₁ ht₁ t₂ ht₂ ht12
  -- Compare the strict gradient monotonicity inequality with the positive segment factor.
  have hz₁ : AffineMap.lineMap x y t₁ ∈ C := hC.lineMap_mem hx hy ⟨ht₁.1.le, ht₁.2.le⟩
  have hz₂ : AffineMap.lineMap x y t₂ ∈ C := hC.lineMap_mem hx hy ⟨ht₂.1.le, ht₂.2.le⟩
  have hlineNe : AffineMap.lineMap x y t₁ ≠ AffineMap.lineMap x y t₂ := by
    intro hEq
    exact ht12.ne <| (AffineMap.lineMap_injective (k := ℝ) hxy) hEq
  have hsegment :
      0 < inner ℝ (gradient J (AffineMap.lineMap x y t₂) - gradient J (AffineMap.lineMap x y t₁))
        (AffineMap.lineMap x y t₂ - AffineMap.lineMap x y t₁) := by
    exact hmono hz₂ hz₁ hlineNe.symm
  have hsegment' := hsegment
  rw [AffineMap.lineMap_sub_lineMap, inner_smul_right, inner_sub_left] at hsegment'
  have hdiffInner :
      0 <
        inner ℝ (gradient J (AffineMap.lineMap x y t₂)) (y - x) -
          inner ℝ (gradient J (AffineMap.lineMap x y t₁)) (y - x) := by
    exact pos_of_mul_pos_right hsegment' (sub_pos.mpr ht12).le
  have hdiff :
      0 <
        deriv (fun t : ℝ ↦ J (AffineMap.lineMap x y t)) t₂ -
          deriv (fun t : ℝ ↦ J (AffineMap.lineMap x y t)) t₁ := by
    simpa [deriv_lineMap_eq_inner_gradient J x y t₂ (hJ _ hz₂),
      deriv_lineMap_eq_inner_gradient J x y t₁ (hJ _ hz₁)] using hdiffInner
  exact sub_pos.mp hdiff

/-- A real-valued function `J` that is Fréchet differentiable on a convex set `C` is convex
there if and only if the inner product of each gradient difference with the corresponding
point displacement is nonnegative. -/
theorem convexOn_iff_inner_gradient_sub_nonneg (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x) :
    ConvexOn ℝ C J ↔
      ∀ ⦃f1 f2 : H⦄, f1 ∈ C → f2 ∈ C →
        0 ≤ inner ℝ (gradient J f1 - gradient J f2) (f1 - f2) := by
  refine (convexOn_iff_monotone_fderiv hC (fun x hx ↦ (hJ x hx).hasFDerivAt)).trans ?_
  constructor
  · intro h f₁ f₂ hf₁ hf₂
    simpa only [inner_sub_left, inner_gradient_left, sub_apply] using h f₁ hf₁ f₂ hf₂
  · intro h f₁ hf₁ f₂ hf₂
    simpa only [inner_sub_left, inner_gradient_left, sub_apply] using h hf₁ hf₂

/-- A real-valued function that is Fréchet differentiable on a convex set is convex there
if and only if its gradient is monotone on that set. -/
theorem convexOn_iff_gradientMonotoneOn (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x) :
    ConvexOn ℝ C J ↔ GradientMonotoneOn J C := by
  simpa only [gradientMonotoneOn_iff] using convexOn_iff_inner_gradient_sub_nonneg J hC hJ

/-- A real-valued function `J` that is Fréchet differentiable on a convex set `C` is strictly
convex there if and only if the gradient difference pairs positively with the point
displacement for all distinct points in `C`. -/
theorem strictConvexOn_iff_inner_gradient_sub_pos (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x) :
    StrictConvexOn ℝ C J ↔
      ∀ ⦃f1 f2 : H⦄, f1 ∈ C → f2 ∈ C → f1 ≠ f2 →
        0 < inner ℝ (gradient J f1 - gradient J f2) (f1 - f2) := by
  refine (strictConvexOn_iff_strictMono_fderiv hC (fun x hx ↦ (hJ x hx).hasFDerivAt)).trans ?_
  constructor
  · intro h f₁ f₂ hf₁ hf₂ hne
    simpa only [inner_sub_left, inner_gradient_left, sub_apply] using h f₁ hf₁ f₂ hf₂ hne
  · intro h f₁ hf₁ f₂ hf₂ hne
    simpa only [inner_sub_left, inner_gradient_left, sub_apply] using h hf₁ hf₂ hne

/-- A real-valued function that is Fréchet differentiable on a convex set is strictly convex
there if and only if its gradient is strictly monotone on that set. -/
theorem strictConvexOn_iff_gradientStrictMonotoneOn (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x) :
    StrictConvexOn ℝ C J ↔ GradientStrictMonotoneOn J C := by
  simpa only [gradientStrictMonotoneOn_iff] using strictConvexOn_iff_inner_gradient_sub_pos J hC hJ

/-- For a real-valued function Fréchet differentiable on a convex set, convexity is equivalent
to nonnegative gradient-difference pairings for all pairs of points, and strict convexity
is equivalent to positive pairings for distinct points. -/
theorem convexAndStrictConvexOn_iff_gradientMonotonicityOn (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x) :
    (ConvexOn ℝ C J ↔
      ∀ ⦃f1 f2 : H⦄, f1 ∈ C → f2 ∈ C →
        0 ≤ inner ℝ (gradient J f1 - gradient J f2) (f1 - f2)) ∧
      (StrictConvexOn ℝ C J ↔
        ∀ ⦃f1 f2 : H⦄, f1 ∈ C → f2 ∈ C → f1 ≠ f2 →
          0 < inner ℝ (gradient J f1 - gradient J f2) (f1 - f2)) := by
  exact ⟨convexOn_iff_inner_gradient_sub_nonneg J hC hJ,
    strictConvexOn_iff_inner_gradient_sub_pos J hC hJ⟩
