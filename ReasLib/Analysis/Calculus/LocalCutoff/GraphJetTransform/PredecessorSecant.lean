/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib/Analysis/Calculus/LocalCutoff/GraphJetTransform/LiveAllOnesPredecessorBridge.lean
-/

module

public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetTransform

/-!
# The all-ones composition term and predecessor secants

In the graph jet transform, the composition indexed by all ones evaluates the
top stable coefficient on repeated first-order inverse-coordinate values.
When the lower endpoint jets come from a predecessor function, this term
equals the factorial-normalized secant of its order-$(r - 1)$ derivative
minus the specified defect.
-/

public section

open scoped NNReal

universe u

namespace LocalCutoff.GraphTransform.JetTransform

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [FiniteDimensional ℝ X]
variable {radius slope : ℝ≥0}

/-- The all-ones composition branch of the stable jet of a top-updated graph jet
evaluated on ones is the outer coefficient evaluated on repeated degree-one
values of the inverse-coordinate jet. -/
theorem topUpdatedStableJet_ones_apply
    (r : ℕ) (hr : 0 < r) (χ : ℝ × X → ℝ) (ρ : ℝ) (L : X →L[ℝ] X)
    (N : ℝ × X → ℝ × X) (J : BoundedGraphJet X radius slope r)
    (a : BoundedContinuousFunction ℝ (ℝ [×r]→L[ℝ] X))
    (u ū : ℝ) (inverse : ℝ → ℝ) :
    ((stableJet r χ ρ L N
        (topUpdatedGraphJet r hr J a) u).toFormalMultilinearSeries.compAlongComposition
          (FiniteTaylorJet.ofFunction ℝ r inverse ū).toFormalMultilinearSeries
          (Composition.ones r)) (fun _ : Fin r ↦ (1 : ℝ)) =
      (stableJet r χ ρ L N
          (topUpdatedGraphJet r hr J a) u).toFormalMultilinearSeries
          (Composition.ones r).length
        (fun _ : Fin (Composition.ones r).length ↦
          (FiniteTaylorJet.ofFunction ℝ r inverse ū).toFormalMultilinearSeries 1
            (fun _ : Fin 1 ↦ (1 : ℝ))) := by
  rw [FormalMultilinearSeries.compAlongComposition_apply,
    FormalMultilinearSeries.applyComposition_ones]

/-- When the two lower endpoint jets are the jets of a predecessor function
and the defect is the normalized coefficient secant minus the outer branch
value, the all-ones branch of the top-updated stable jet equals the
factorial-normalized predecessor derivative secant minus that defect. -/
theorem topUpdatedStableJet_ones_eq_predecessorSecant_sub
    (r : ℕ) (hr : 0 < r) (χ : ℝ × X → ℝ) (ρ : ℝ) (L : X →L[ℝ] X)
    (N : ℝ × X → ℝ × X) (J : BoundedGraphJet X radius slope r)
    (a : BoundedContinuousFunction ℝ (ℝ [×r]→L[ℝ] X))
    (u ū t : ℝ) (inverse : ℝ → ℝ) (predecessor : ℝ → X)
    (y₁ y₀ : ℝ) (K₁ K₀ : FiniteTaylorJet ℝ ℝ X (r - 1))
    (liveDefect : X)
    (hK₁ : K₁ = FiniteTaylorJet.ofFunction ℝ (r - 1) predecessor y₁)
    (hK₀ : K₀ = FiniteTaylorJet.ofFunction ℝ (r - 1) predecessor y₀)
    (hliveDefect :
      (r.factorial : ℝ)⁻¹ •
          (t⁻¹ • (((r - 1).factorial : ℝ) •
            ((K₁.coeff ⟨r - 1, Nat.lt_succ_self (r - 1)⟩ -
                K₀.coeff ⟨r - 1, Nat.lt_succ_self (r - 1)⟩)
              (fun _ : Fin (r - 1) ↦ (1 : ℝ))))) -
        (stableJet r χ ρ L N
            (topUpdatedGraphJet r hr J a) u).toFormalMultilinearSeries
            (Composition.ones r).length
          (fun _ : Fin (Composition.ones r).length ↦
            (FiniteTaylorJet.ofFunction ℝ r inverse ū).toFormalMultilinearSeries
              1
              (fun _ : Fin 1 ↦ (1 : ℝ))) =
        liveDefect) :
    ((stableJet r χ ρ L N
        (topUpdatedGraphJet r hr J a) u).toFormalMultilinearSeries.compAlongComposition
          (FiniteTaylorJet.ofFunction ℝ r inverse ū).toFormalMultilinearSeries
          (Composition.ones r)) (fun _ : Fin r ↦ (1 : ℝ)) =
      (r.factorial : ℝ)⁻¹ •
          (t⁻¹ •
            (iteratedFDeriv ℝ (r - 1) predecessor y₁
                (fun _ : Fin (r - 1) ↦ (1 : ℝ)) -
              iteratedFDeriv ℝ (r - 1) predecessor y₀
                (fun _ : Fin (r - 1) ↦ (1 : ℝ)))) -
        liveDefect := by
  rw [topUpdatedStableJet_ones_apply r hr χ ρ L N J a u ū inverse]
  have hfactorial : (((r - 1).factorial : ℝ)) ≠ 0 := by
    positivity
  have hfactorial_cancel (z : X) :
      ((r - 1).factorial : ℝ) •
          (((r - 1).factorial : ℝ)⁻¹ • z) = z := by
    rw [smul_smul, mul_inv_cancel₀ hfactorial, one_smul]
  have hnormalized :
      (r.factorial : ℝ)⁻¹ •
          (t⁻¹ • (((r - 1).factorial : ℝ) •
            ((K₁.coeff ⟨r - 1, Nat.lt_succ_self (r - 1)⟩ -
                K₀.coeff ⟨r - 1, Nat.lt_succ_self (r - 1)⟩)
              (fun _ : Fin (r - 1) ↦ (1 : ℝ))))) =
        (r.factorial : ℝ)⁻¹ •
          (t⁻¹ •
            (iteratedFDeriv ℝ (r - 1) predecessor y₁
                (fun _ : Fin (r - 1) ↦ (1 : ℝ)) -
              iteratedFDeriv ℝ (r - 1) predecessor y₀
                (fun _ : Fin (r - 1) ↦ (1 : ℝ)))) := by
    rw [hK₁, hK₀, sub_apply,
      FiniteTaylorJet.coeff_ofFunction_apply,
      FiniteTaylorJet.coeff_ofFunction_apply]
    simp only [Fin.val_mk]
    rw [← smul_sub, hfactorial_cancel]
  rw [← hnormalized, ← hliveDefect]
  abel

end LocalCutoff.GraphTransform.JetTransform
