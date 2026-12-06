/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Optimality.OptimalFamily

/-!
# Optimal parameter families

Vogel's notation for pointwise optimality of a parameter family with
admissible sets that may vary with data size.
-/

universe u

/- vogel | Chap07.Notation_7_7 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Notation_7_7.OptimalFamily

A parameter family `a` is optimal for an `n`-indexed objective family on an
`n`-indexed admissible family when `a n` minimizes the `n`th objective on the
`n`th admissible set for every data size `n`.
-/
#check (_root_.ParameterChoice.IsOptimalParameterFamily :
  ∀ {τ : Type u}, (objective : ℕ → τ → ℝ) → (admissible : ℕ → Set τ) →
    (a : ℕ → τ) → Prop)

/- The defining pointwise minimizer characterization of
`IsOptimalParameterFamily`. -/
#check (_root_.ParameterChoice.isOptimalParameterFamily_iff :
  ∀ {τ : Type u},
    ∀ (objective : ℕ → τ → ℝ) (admissible : ℕ → Set τ) (a : ℕ → τ),
      ParameterChoice.IsOptimalParameterFamily objective admissible a ↔
        ∀ n, IsMinOn (objective n) (admissible n) (a n))

/- For a constant admissible set `S`, `IsOptimalParameterFamily` is equivalent
to minimizing each objective `objective n` on `S`. -/
#check (_root_.ParameterChoice.isOptimalParameterFamily_const_iff :
  ∀ {τ : Type u},
    ∀ (objective : ℕ → τ → ℝ) (S : Set τ) (a : ℕ → τ),
      ParameterChoice.IsOptimalParameterFamily objective (fun _ ↦ S) a ↔
        ∀ n, IsMinOn (objective n) S (a n))
