/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.ExpectedGCV

/-!
# Expected generalized cross-validation for discrete Tikhonov reconstruction

At discretization index `n` and parameter `α`, the expected GCV objective for
`R n α` integrates the GCV score at the noisy datum
`(K n).toEuclideanLin (fTrue n) + η n ω`, the forward image of the true signal
plus noise. The application theorem gives this defining Bochner integral.
-/

universe u

/- vogel | Chap07.Theorem_7_29 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_29.ExpectedObjective -/
#check (_root_.TikhonovGcv.expectedObjective :
    ∀ {Ω : Type u} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    (K : ∀ n : ℕ, Matrix (Fin n.succ) (Fin n.succ) ℝ)
    (R : ∀ n : ℕ, ℝ → Matrix (Fin n.succ) (Fin n.succ) ℝ)
    (fTrue : ∀ n : ℕ, EuclideanSpace ℝ (Fin n.succ))
    (η : ∀ n : ℕ, Ω → EuclideanSpace ℝ (Fin n.succ)),
    ℕ → ℝ → ℝ)

#check (_root_.TikhonovGcv.expectedObjective_apply :
    ∀ {Ω : Type u} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    (K : ∀ n : ℕ, Matrix (Fin n.succ) (Fin n.succ) ℝ)
    (R : ∀ n : ℕ, ℝ → Matrix (Fin n.succ) (Fin n.succ) ℝ)
    (fTrue : ∀ n : ℕ, EuclideanSpace ℝ (Fin n.succ))
    (η : ∀ n : ℕ, Ω → EuclideanSpace ℝ (Fin n.succ))
    (n : ℕ) (α : ℝ),
    _root_.TikhonovGcv.expectedObjective μ K R fTrue η n α =
      ∫ ω, _root_.gcv (fun β ↦ _root_.influenceMatrix (K n) (R n β))
        ((K n).toEuclideanLin (fTrue n) + η n ω) α ∂μ)
