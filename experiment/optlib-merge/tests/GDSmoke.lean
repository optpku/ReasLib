import ReasLib.Optimization.Algorithms.GradientDescent.GradientDescent
import ReasLib.Optimization.Algorithms.GradientDescent.GradientMethod
import experiment.«optlib-merge».tests.GDDataRecovery

noncomputable section
open Set InnerProductSpace OptlibRecovery.GD

-- The multiplied potential formula includes zero steps, without division by the step.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L : NNReal} (hf : is_l_smooth_on f univ L)
    (hc : ConvexOn ℝ univ f) (x z : E) :
    0 ≤ ‖x - z‖ ^ 2 - ‖x - (0 : ℝ) • gradient f x - z‖ ^ 2 := by
  simpa using hf.gradient_step_potential hc (a := 0) (by norm_num) (by simp) x z

-- Negative steps use the exact smooth upper model; convexity is unnecessary.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L : NNReal} (hf : is_l_smooth_on f univ L) (x : E) :
    f (x + gradient f x) ≤ f x + (1 + (L : ℝ) / 2) * ‖gradient f x‖ ^ 2 := by
  have h := hf.gradient_step_upper_bound (-1) x
  simp only [neg_one_smul, sub_neg_eq_add] at h
  convert h using 1 <;> ring

-- The rate remains available at L=0 and for an arbitrary comparison point.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (hf : is_l_smooth_on f univ 0) (hc : ConvexOn ℝ univ f)
    {x : ℕ → E} {a : ℝ} (ha : 0 < a)
    (hupdate : ∀ k, x (k + 1) = x k - a • gradient f (x k)) (k : ℕ) (z : E) :
    f (x (k + 1)) - f z ≤ 1 / (2 * ((k : ℝ) + 1) * a) * ‖x 0 - z‖ ^ 2 :=
  hf.gradient_descent_rate hc ha (by simp) hupdate k z

-- The unchanged finite-dimensional orbit is one consumer of the generic Hilbert-space theorem.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {L : NNReal} (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f)
    {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ) * a ≤ 1) (x0 : E) (k : ℕ) (z : E) :
    f (_root_.gradient_method f (fun _ ↦ a) x0 (k + 1)) - f z ≤
      1 / (2 * ((k : ℝ) + 1) * a) * ‖x0 - z‖ ^ 2 := by
  have hu := fun i ↦ gradient_method_succ f (fun _ ↦ a) x0 i
  have h := hf.gradient_descent_rate hc ha hstep hu k z
  simpa only [gradient_method_zero] using h

-- Source-normalized data are consumed through their explicit fields, with no algorithm instance.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {g : E → E} {x0 : E} (p : FixedData f g x0)
    (hc : ConvexOn ℝ univ f) (hstep : (p.L : ℝ) * p.a ≤ 1) (k : ℕ) (z : E) :
    f (p.x (k + 1)) - f z ≤ 1 / (2 * ((k : ℝ) + 1) * p.a) * ‖x0 - z‖ ^ 2 := by
  simpa only [p.initial] using
    p.smooth.gradient_descent_rate hc p.step_pos hstep p.update k z

-- Original fixed-to-variable instance behavior is reproducible locally, without global registration.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {g : E → E} {x0 : E} [p : Gradient_Descent_fix_stepsize f g x0] :
    (letI : GradientDescent f g x0 := fixedToVariable (p := p)
     (inferInstance : GradientDescent f g x0).a 7) = p.a := by rfl
