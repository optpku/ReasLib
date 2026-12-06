/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.RegularizationError

/-!
# Error terms in linear reconstruction

The truncation error is the reconstruction bias `((R ∘L K) - 1) fTrue`.
The noise error is the propagated perturbation `R η`.
-/

universe u v

/- vogel | Chap01.Exercise_1_4 | ComputationalMethodsInverseProblems_Vogel_2002.Chap01.Exercise_1_4.ErrorTerms -/
#check (_root_.FilterRegularization.truncationError :
  ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F],
    (F →L[ℝ] E) → (E →L[ℝ] F) → E → E)

/- The defining formula for `truncationError`. -/
#check (_root_.FilterRegularization.truncationError_eq :
  ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : F →L[ℝ] E) (K : E →L[ℝ] F) (fTrue : E),
    _root_.FilterRegularization.truncationError R K fTrue =
      ((R ∘L K) - (1 : E →L[ℝ] E)) fTrue)

#check (_root_.FilterRegularization.noiseError :
  ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F], (F →L[ℝ] E) → F → E)

/- The defining formula for `noiseError`. -/
#check (_root_.FilterRegularization.noiseError_eq :
  ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (R : F →L[ℝ] E) (η : F),
    _root_.FilterRegularization.noiseError R η = R η)
