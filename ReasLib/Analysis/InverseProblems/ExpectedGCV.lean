module

public import ReasLib.Analysis.InverseProblems.GCV
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

public section

universe u

noncomputable section

namespace TikhonovGcv

/-- The `n`-indexed expected generalized cross-validation objective for a discrete
Tikhonov reconstruction family `R n α` integrates the GCV value at the noisy datum
`(K n).toEuclideanLin (fTrue n) + η n ω` against `μ`. -/
@[expose] def expectedObjective
    {Ω : Type u} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    (K : ∀ n : ℕ, Matrix (Fin n.succ) (Fin n.succ) ℝ)
    (R : ∀ n : ℕ, ℝ → Matrix (Fin n.succ) (Fin n.succ) ℝ)
    (fTrue : ∀ n : ℕ, EuclideanSpace ℝ (Fin n.succ))
    (η : ∀ n : ℕ, Ω → EuclideanSpace ℝ (Fin n.succ)) :
    ℕ → ℝ → ℝ :=
  fun n α ↦
    ∫ ω, gcv (fun β ↦ influenceMatrix (K n) (R n β))
      ((K n).toEuclideanLin (fTrue n) + η n ω) α ∂μ

/-- At index `n` and parameter `α`, the expected GCV objective equals the Bochner
integral against `μ` of the GCV value for the influence family induced by `K n` and
`R n`, evaluated at the noisy datum `(K n).toEuclideanLin (fTrue n) + η n ω`. -/
@[simp] theorem expectedObjective_apply
    {Ω : Type u} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    (K : ∀ n : ℕ, Matrix (Fin n.succ) (Fin n.succ) ℝ)
    (R : ∀ n : ℕ, ℝ → Matrix (Fin n.succ) (Fin n.succ) ℝ)
    (fTrue : ∀ n : ℕ, EuclideanSpace ℝ (Fin n.succ))
    (η : ∀ n : ℕ, Ω → EuclideanSpace ℝ (Fin n.succ))
    (n : ℕ) (α : ℝ) :
    expectedObjective μ K R fTrue η n α =
      ∫ ω, gcv (fun β ↦ influenceMatrix (K n) (R n β))
        ((K n).toEuclideanLin (fTrue n) + η n ω) α ∂μ := by
  -- This is the defining equation of `expectedObjective`.
  rfl

end TikhonovGcv
