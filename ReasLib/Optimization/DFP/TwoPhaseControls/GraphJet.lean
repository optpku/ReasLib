/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Polynomial graph jets for the two-leg DFP map

`graphJetPath` parameterizes graphs through `(0, 2, 1)` with independent cubic
and quartic coefficients in the shape and high-eigenvalue coordinates. The
parameterization is jointly analytic in the coefficients and signed scale at
zero scale for every coefficient tuple.

`slowGraphJetPath` specifies the polynomial approximation to the invariant slow
graph through degree four. Its shape coordinate has cubic coefficient `198 / 5`
and quartic coefficient `-9 / 5`, and its high coordinate has cubic coefficient
`8` and zero quartic coefficient.
-/

public section

namespace DFP.TwoLeg

/- ReasLib/Optimization/DFP/TwoPhaseControls/GraphJet.lean: Polynomial graph paths from DFP-ReasBook-4-32-1. -/
/-- The polynomial graph path with independently specified cubic and quartic
coefficients in the shape and high-eigenvalue coordinates. -/
@[expose] def graphJetPath (P₃ H₃ P₄ H₄ ε : ℝ) : ℝ × ℝ × ℝ :=
  (ε, 2 + P₃ * ε ^ 3 + P₄ * ε ^ 4, 1 + H₃ * ε ^ 3 + H₄ * ε ^ 4)

/-- The three coordinates of the polynomial graph path. -/
theorem graphJetPath_apply (P₃ H₃ P₄ H₄ ε : ℝ) :
    graphJetPath P₃ H₃ P₄ H₄ ε =
      (ε, 2 + P₃ * ε ^ 3 + P₄ * ε ^ 4, 1 + H₃ * ε ^ 3 + H₄ * ε ^ 4) := by
  rfl

/-- The cubic coefficient pair followed by the quartic coefficient pair, each
ordered by shape and high-eigenvalue coordinate. -/
abbrev GraphJetCoeffs := (ℝ × ℝ) × (ℝ × ℝ)

/-- The polynomial graph path as a function of its coefficients and signed scale. -/
@[expose] def jointGraphJetPath (z : GraphJetCoeffs × ℝ) : ℝ × ℝ × ℝ :=
  graphJetPath z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2

/-- Evaluating the joint path applies the polynomial graph path to the four
coefficients in order and the signed scale. -/
theorem jointGraphJetPath_apply (z : GraphJetCoeffs × ℝ) :
    jointGraphJetPath z = graphJetPath z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2 := by
  rfl

/-- The graph path is analytic at its zero-scale base point for every coefficient tuple. -/
theorem jointGraphJetPath_analyticAt
    (θ : GraphJetCoeffs) :
    AnalyticAt ℝ jointGraphJetPath (θ, 0) := by
  have hθ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1) (θ, 0) :=
    analyticAt_fst
  have hθ₁ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1.1) (θ, 0) :=
    analyticAt_fst.comp hθ
  have hθ₂ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1.2) (θ, 0) :=
    analyticAt_snd.comp hθ
  have hP₃ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1.1.1) (θ, 0) :=
    analyticAt_fst.comp hθ₁
  have hH₃ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1.1.2) (θ, 0) :=
    analyticAt_snd.comp hθ₁
  have hP₄ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1.2.1) (θ, 0) :=
    analyticAt_fst.comp hθ₂
  have hH₄ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1.2.2) (θ, 0) :=
    analyticAt_snd.comp hθ₂
  have hε : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.2) (θ, 0) :=
    analyticAt_snd
  have htwo :
      AnalyticAt ℝ (fun _ : GraphJetCoeffs × ℝ => (2 : ℝ)) (θ, 0) :=
    analyticAt_const
  have hone :
      AnalyticAt ℝ (fun _ : GraphJetCoeffs × ℝ => (1 : ℝ)) (θ, 0) :=
    analyticAt_const
  have hp : AnalyticAt ℝ
      (fun z : GraphJetCoeffs × ℝ =>
        2 + z.1.1.1 * z.2 ^ 3 + z.1.2.1 * z.2 ^ 4) (θ, 0) :=
    (htwo.add (hP₃.mul (hε.pow 3))).add (hP₄.mul (hε.pow 4))
  have hh : AnalyticAt ℝ
      (fun z : GraphJetCoeffs × ℝ =>
        1 + z.1.1.2 * z.2 ^ 3 + z.1.2.2 * z.2 ^ 4) (θ, 0) :=
    (hone.add (hH₃.mul (hε.pow 3))).add (hH₄.mul (hε.pow 4))
  apply (hε.prod (hp.prod hh)).congr
  exact Filter.Eventually.of_forall (fun z => by
    simp only [jointGraphJetPath_apply, graphJetPath_apply])

/-- The graph path takes the distinguished base value at zero scale. -/
theorem jointGraphJetPath_zero
    (θ : GraphJetCoeffs) :
    jointGraphJetPath (θ, 0) = ((0, 2, 1) : ℝ × ℝ × ℝ) := by
  simp [jointGraphJetPath_apply, graphJetPath_apply]

/-- The polynomial approximation to the invariant slow graph through degree four. -/
@[expose] noncomputable def slowGraphJetPath (ε : ℝ) : ℝ × ℝ × ℝ :=
  graphJetPath (198 / 5) 8 (-9 / 5) 0 ε

/-- The three coordinates of the polynomial slow-graph approximation. -/
theorem slowGraphJetPath_apply (ε : ℝ) :
    slowGraphJetPath ε =
      (ε, 2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4, 1 + 8 * ε ^ 3) := by
  simp [slowGraphJetPath, graphJetPath, sub_eq_add_neg, neg_div, neg_mul]

/-- The polynomial slow-graph path starts at the base two-leg state `(0, 2, 1)`. -/
theorem slowGraphJetPath_zero :
    slowGraphJetPath 0 = ((0, 2, 1) : ℝ × ℝ × ℝ) := by
  rw [slowGraphJetPath_apply]
  norm_num

end DFP.TwoLeg
