/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.InverseProblems.VariationalObjective
public import ReasLib.MeasureTheory.Function.Lp
public import ReasLib.Order.Minimizer

/-!
# Constrained total-variation minimizers

On a finite-measure open Euclidean domain, a feasible point minimizes the extended-real
least-squares objective with distributional total variation evaluated along the inclusion
from `Lᵖ` into `L¹`. The predicates characterize global minimality and uniqueness at a
specified point.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/-- On a finite-measure domain with `1 ≤ p`, the point `f` belongs to `C` and globally
minimizes the extended-real objective on `C`. The objective adds half the squared
`L²` residual for `K` and `datum` to `α` times the distributional total variation
of the image under the canonical inclusion from `Lᵖ` to `L¹`. -/
@[expose] def IsTvRegularizedMinimizer
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω)))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (datum : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (f : MeasureTheory.Lp ℝ p (domainMeasure Ω)) : Prop :=
  f ∈ constrained_problem_solutions
    (tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K datum α) C

namespace IsTvRegularizedMinimizer

/-- Construct a constrained TV-regularized minimizer from admissibility and
minimality on the constraint set. -/
theorem ofMemAndIsMinOn
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω))}
    {K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω)}
    {datum : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)}
    {α : ℝ}
    {f : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hf_mem : f ∈ C)
    (hf_isMinOn : IsMinOn
      (tvRegularizedLeastSquaresPullback
        (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out)) K datum α) C f) :
    IsTvRegularizedMinimizer C K datum α f :=
  ⟨hf_mem, hf_isMinOn⟩

/-- A constrained TV-regularized minimizer is admissible. -/
theorem mem
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω))}
    {K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω)}
    {datum : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)}
    {α : ℝ}
    {f : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hf : IsTvRegularizedMinimizer C K datum α f) :
    f ∈ C :=
  hf.1

/-- A constrained TV-regularized minimizer globally minimizes the objective on
the constraint set. -/
theorem isMinOn
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω))}
    {K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω)}
    {datum : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)}
    {α : ℝ}
    {f : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hf : IsTvRegularizedMinimizer C K datum α f) :
    IsMinOn
      (tvRegularizedLeastSquaresPullback
        (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out)) K datum α) C f :=
  hf.2

end IsTvRegularizedMinimizer

/-- A point is a constrained TV-regularized minimizer exactly when it belongs
to `C` and globally minimizes the TV-regularized least-squares objective on `C`. -/
theorem isTvRegularizedMinimizer_iff
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω)))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (datum : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (f : MeasureTheory.Lp ℝ p (domainMeasure Ω)) :
    IsTvRegularizedMinimizer C K datum α f ↔
      f ∈ C ∧ IsMinOn
        (tvRegularizedLeastSquaresPullback
          (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
            (show (1 : ENNReal) ≤ p from Fact.out)) K datum α) C f :=
  Iff.rfl

/-- The point `fStar` is a constrained TV-regularized least-squares minimizer on
`C`, and every constrained minimizer of that objective on `C` equals `fStar`. -/
@[expose] def IsUniqueTvRegularizedMinimizer
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω)))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (datum : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (fStar : MeasureTheory.Lp ℝ p (domainMeasure Ω)) : Prop :=
  IsTvRegularizedMinimizer C K datum α fStar ∧
    ∀ f : MeasureTheory.Lp ℝ p (domainMeasure Ω),
      IsTvRegularizedMinimizer C K datum α f → f = fStar

namespace IsUniqueTvRegularizedMinimizer

/-- Construct a unique TV-regularized minimizer from a minimizer and the
corresponding uniqueness statement. -/
theorem ofIsTvRegularizedMinimizer
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω))}
    {K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω)}
    {datum : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)}
    {α : ℝ}
    {fStar : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hfStar : IsTvRegularizedMinimizer C K datum α fStar)
    (hunique :
      ∀ f : MeasureTheory.Lp ℝ p (domainMeasure Ω),
        IsTvRegularizedMinimizer C K datum α f → f = fStar) :
    IsUniqueTvRegularizedMinimizer C K datum α fStar :=
  ⟨hfStar, hunique⟩

/-- A unique TV-regularized minimizer is in particular a TV-regularized
minimizer. -/
theorem minimizer
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω))}
    {K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω)}
    {datum : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)}
    {α : ℝ}
    {fStar : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hfStar : IsUniqueTvRegularizedMinimizer C K datum α fStar) :
    IsTvRegularizedMinimizer C K datum α fStar :=
  hfStar.1

/-- A unique TV-regularized minimizer is admissible. -/
theorem mem
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω))}
    {K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω)}
    {datum : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)}
    {α : ℝ}
    {fStar : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hfStar : IsUniqueTvRegularizedMinimizer C K datum α fStar) :
    fStar ∈ C :=
  hfStar.1.1

/-- A unique constrained TV-regularized minimizer globally minimizes the objective
on the constraint set. -/
theorem isMinOn
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω))}
    {K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω)}
    {datum : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)}
    {α : ℝ}
    {fStar : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hfStar : IsUniqueTvRegularizedMinimizer C K datum α fStar) :
    IsMinOn
      (tvRegularizedLeastSquaresPullback
        (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out)) K datum α) C fStar :=
  hfStar.1.2

/-- Any constrained TV-regularized minimizer agrees with the unique one. -/
theorem eq
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω))}
    {K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω)}
    {datum : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)}
    {α : ℝ}
    {fStar f : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hfStar : IsUniqueTvRegularizedMinimizer C K datum α fStar)
    (hf : IsTvRegularizedMinimizer C K datum α f) :
    f = fStar :=
  hfStar.2 f hf

end IsUniqueTvRegularizedMinimizer

/-- A point is the unique constrained TV-regularized minimizer exactly when it
is feasible, globally minimizes the objective on `C`, and agrees with every
feasible point that globally minimizes the objective on `C`. -/
theorem isUniqueTvRegularizedMinimizer_iff
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω)))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (datum : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (fStar : MeasureTheory.Lp ℝ p (domainMeasure Ω)) :
    IsUniqueTvRegularizedMinimizer C K datum α fStar ↔
      (fStar ∈ C ∧ IsMinOn
        (tvRegularizedLeastSquaresPullback
          (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
            (show (1 : ENNReal) ≤ p from Fact.out)) K datum α) C fStar) ∧
        ∀ f : MeasureTheory.Lp ℝ p (domainMeasure Ω),
          f ∈ C →
            IsMinOn
              (tvRegularizedLeastSquaresPullback
                (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
                  (show (1 : ENNReal) ≤ p from Fact.out)) K datum α) C f →
              f = fStar := by
  constructor
  · intro hfStar
    refine ⟨hfStar.1, ?_⟩
    intro f hf_mem hf_isMinOn
    exact hfStar.2 f ⟨hf_mem, hf_isMinOn⟩
  · rintro ⟨hfStar, hunique⟩
    refine ⟨hfStar, ?_⟩
    intro f hf
    exact hunique f hf.1 hf.2

end VariationalRegularization
