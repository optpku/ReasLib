import ReasLib.Analysis.Calculus.LSmooth.Cocoercive

noncomputable section
open Set InnerProductSpace

-- Zero smoothness is permitted, on a convex domain and without completeness.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} (hf : is_l_smooth_on f s 0) (hs : Convex ℝ s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    f y ≤ f x + fderiv ℝ f x (y - x) := by
  simpa using hf.upper_bound hs hx hy

-- Arbitrary subsets and constant vector fields require no convex domain or gradient.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (s : Set E) : LipschitzOnWith 1 (fun _ : E ↦ a) s := by
  apply lipschitzOnWith_of_inv_mul_norm_sub_sq_le_inner (by norm_num)
  intro x _ y _
  simp

-- Every global model field vanishes at its minimum, without any differentiability assumption.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} {L : ℝ} {xm : E} (hL : 0 < L)
    (hupper : ∀ x y, f y ≤ f x + inner ℝ (g x) (y - x) + L / 2 * ‖y - x‖ ^ 2)
    (hmin : IsMinOn f univ xm) : g xm = 0 := by
  have h := inv_two_mul_norm_sq_le_sub_of_quadratic_upper_model hL hupper hmin xm
  simp only [sub_self] at h
  have hp : 0 < 1 / (2 * L) := by positivity
  have hn := nonpos_of_mul_nonpos_right h hp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (g xm)]

-- The quadratic shift/model equivalence is valid for negative real constants.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
    -‖y‖ ^ 2 ≤ -‖x‖ ^ 2 + fderiv ℝ (fun z : E ↦ -‖z‖ ^ 2) x (y - x) - ‖y - x‖ ^ 2 := by
  have he : (fun z : E ↦ (-2 : ℝ) / 2 * ‖z‖ ^ 2 - -‖z‖ ^ 2) = (fun _ : E ↦ (0 : ℝ)) := by
    funext z
    ring
  have hc : ConvexOn ℝ univ (fun z : E ↦ (-2 : ℝ) / 2 * ‖z‖ ^ 2 - -‖z‖ ^ 2) := by
    rw [he]
    exact convexOn_const 0 convex_univ
  have hu := (convexOn_quadratic_sub_iff_fderiv_upper_model convex_univ
    (fun z _ ↦ (hasStrictFDerivAt_norm_sq z).hasFDerivAt.neg.differentiableAt)).mp hc
  have h := hu x (mem_univ x) y (mem_univ y)
  change -‖y‖ ^ 2 ≤ -‖x‖ ^ 2 +
    fderiv ℝ (fun z : E ↦ -‖z‖ ^ 2) x (y - x) + (-2 : ℝ) / 2 * ‖y - x‖ ^ 2 at h
  convert h using 1 <;> ring

-- An actual linear objective is zero-smooth in an incomplete inner-product space too.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : E) :
    is_l_smooth_on (fun x : E ↦ inner ℝ a x) univ 0 := by
  have hd (x : E) : HasFDerivAt (fun y : E ↦ inner ℝ a y) (innerSL ℝ a) x :=
    (innerSL ℝ a).hasFDerivAt
  refine ⟨fun x _ ↦ (hd x).differentiableAt, ?_⟩
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x _ y _
  simp [(hd x).fderiv, (hd y).fderiv]

-- A consumer for gradient descent: a unit step for a convex 1-smooth objective is nonexpansive.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (hc : ConvexOn ℝ univ f) (hs : is_l_smooth_on f univ 1) (x y : E) :
    ‖(x - gradient f x) - (y - gradient f y)‖ ≤ ‖x - y‖ := by
  have h := (is_l_smooth_on_univ_iff_gradient_cocoercive hc (by norm_num)).mp hs |>.2 x y
  norm_num at h
  have he : (x - gradient f x) - (y - gradient f y) =
      (x - y) - (gradient f x - gradient f y) := by abel
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [he, norm_sub_sq_real]
  rw [real_inner_comm] at h
  nlinarith [sq_nonneg ‖gradient f x - gradient f y‖]
