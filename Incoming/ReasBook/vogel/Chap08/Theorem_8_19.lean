/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.VariationalMinimizer
public import ReasLib.Analysis.Convex.Set

/-!
Theorem 8.19.

This file checks a compact-constraint version for the Chapter 8 functional
`(8.73)`. The admissible set must contain a finite-TV point: without this
condition the objective can be infinite everywhere, so uniqueness is false.

Compactness of the admissible set is an explicit stronger hypothesis than
the source's closed-convex constraint. Recovering the general source theorem
requires the BV compact-embedding and coercivity results; this version does
not claim to have established those results.
-/

namespace VariationalRegularization

variable {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
  [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]

/- vogel | Chap08.Theorem_8_19 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_19:
thm_8_19. Compact-constraint version of Theorem 8.19. A compact convex
admissible set containing a finite-TV point has a unique constrained minimizer
of `(8.73)` when `K` is injective and `α > 0`. Under this stronger constraint
hypothesis no restriction on `p` beyond `1 ≤ p` is needed. -/
#check (_root_.VariationalRegularization.existsUnique_tvMinimizer_on_compact : ∀
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω)))
    (_hC_compact : IsCompact C)
    (_hC_convex : Convex ℝ C)
    (_hC_finiteTV : ∃ f ∈ C, totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) f) < ⊤)
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (_hK_injective : Function.Injective K)
    (datum : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    {α : ℝ} (_hα : 0 < α),
    ∃! fStar : MeasureTheory.Lp ℝ p (domainMeasure Ω),
      fStar ∈ C ∧
        IsMinOn
          (fun f : MeasureTheory.Lp ℝ p (domainMeasure Ω) ↦
            ((‖K f - datum‖ ^ 2 / 2 : ℝ) : EReal) +
              (α : EReal) * totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
                (show (1 : ENNReal) ≤ p from Fact.out) f))
          C fStar)

end VariationalRegularization
