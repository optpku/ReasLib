/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.GCV.Basic
public import ReasLib.Analysis.InverseProblems.UPRE

/-!
# Generalized cross-validation

The generalized cross-validation objective evaluates the fixed-matrix score along a
family of influence matrices. A generalized cross-validation parameter minimizes this
objective over all parameters.
-/

universe u w

#check (_root_.gcvValue :
  ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℝ → EuclideanSpace ℝ n → ℝ)

#check (_root_.gcvValue_def :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (d : EuclideanSpace ℝ n),
    gcvValue A d =
      predictiveRisk (regularizedResidual A d) /
        ((Matrix.trace (1 - A) / (Fintype.card n : ℝ)) ^ 2))

/- vogel | Chap07.Definition_7_2 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Definition_7_2
Definition 7.2-extra-1 (1). The generalized cross-validation objective associated
to a family of influence matrices. -/
#check (_root_.gcv :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] {τ : Type w},
    (τ → Matrix n n ℝ) → EuclideanSpace ℝ n → τ → ℝ)

#check (_root_.gcv_eq_gcvValue :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] {τ : Type w}
    (Afamily : τ → Matrix n n ℝ) (d : EuclideanSpace ℝ n) (a : τ),
    gcv Afamily d a = gcvValue (Afamily a) d)

/- Definition 7.2-extra-1 (2). A parameter is a generalized cross-validation
parameter when it minimizes `gcv` on `Set.univ`. -/
#check (_root_.IsGCVParameter :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] {τ : Type w},
    (τ → Matrix n n ℝ) → EuclideanSpace ℝ n → τ → Prop)

#check (_root_.IsGCVParameter_iff :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] {τ : Type w}
    (Afamily : τ → Matrix n n ℝ) (d : EuclideanSpace ℝ n) (a : τ),
    IsGCVParameter Afamily d a ↔ IsMinOn (gcv Afamily d) Set.univ a)
