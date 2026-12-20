/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import ReasLib.Analysis.InverseProblems.VariationalObjective
public import ReasLib.MeasureTheory.Function.Lp
public import ReasLib.Order.Minimizer
import Mathlib.Tactic.Linarith
import ReasLib.Analysis.InnerProductSpace.NormSquare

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

variable {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
  [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]

/-- Two feasible minimizers on a convex constraint coincide if one has finite
objective value, the forward operator is injective, and the TV weight is positive. -/
theorem tvMinimizers_eq_of_value_lt_top
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω))) (hC : Convex ℝ C)
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ] MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (hK : Function.Injective K) (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    {α : ℝ} (hα : 0 < α) {x y : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hx : x ∈ C) (hy : y ∈ C)
    (hminx : IsMinOn (tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α) C x)
    (hminy : IsMinOn (tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α) C y)
    (hfinite : tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α x < ⊤) : x = y := by
  have hval : tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α x =
      tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α y :=
    le_antisymm (hminx hy) (hminy hx)
  have hxtv := totalVariation_ne_top_of_tvObjective_lt_top K g hα hfinite
  have hytv := totalVariation_ne_top_of_tvObjective_lt_top K g hα (hval ▸ hfinite)
  let w := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hw : w ∈ C := hC hx hy (by norm_num) (by norm_num) (by norm_num)
  have htv := totalVariation_inclusion_midpoint_le x y hxtv hytv
  have hupper : tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α w ≤
      ((‖K w - g‖ ^ 2 / 2 + α *
        (((totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out) x)).toReal + (totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out) y)).toReal) / 2) : ℝ) : EReal) := by
    rw [tvRegularizedLeastSquaresPullback_apply, EReal.coe_add, EReal.coe_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htv
      (show (0 : EReal) ≤ (α : EReal) by exact_mod_cast hα.le))
  have hmin := (hminx hw).trans hupper
  rw [tvRegularizedLeastSquaresPullback_apply, ← totalVariation_inclusion_coe_toReal hxtv,
    ← EReal.coe_mul, ← EReal.coe_add] at hmin
  simp only [EReal.toReal_coe] at hmin
  have hreal := EReal.coe_le_coe_iff.1 hmin
  have hvalreal : ‖K x - g‖ ^ 2 / 2 + α * (totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
    (show (1 : ENNReal) ≤ p from Fact.out) x)).toReal =
      ‖K y - g‖ ^ 2 / 2 + α * (totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out) y)).toReal := by
    rw [tvRegularizedLeastSquaresPullback_apply, tvRegularizedLeastSquaresPullback_apply,
      ← totalVariation_inclusion_coe_toReal hxtv, ← totalVariation_inclusion_coe_toReal hytv,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add] at hval
    simpa only [EReal.toReal_coe] using EReal.coe_injective hval
  have hquad := InnerProductSpace.half_norm_sub_sq_midpoint (K x) (K y) g
  have hKw : K w = (1 / 2 : ℝ) • K x + (1 / 2 : ℝ) • K y := by simp [w]
  rw [hKw] at hreal
  have hzero : ‖K x - K y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖K x - K y‖]
  exact hK (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hzero)))

/-- For an injective forward operator and positive TV weight, any two minimizers
in a convex constraint with a finite-TV feasible point coincide. -/
theorem tvMinimizers_eq_of_finiteTV_feasible
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω))) (hC : Convex ℝ C)
    (hfinite : ∃ f ∈ C, totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) f) < ⊤)
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ] MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (hK : Function.Injective K) (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    {α : ℝ} (hα : 0 < α) {x y : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hx : x ∈ C) (hy : y ∈ C)
    (hminx : IsMinOn (tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α) C x)
    (hminy : IsMinOn (tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α) C y) : x = y := by
  obtain ⟨f₀, hf₀, htv₀⟩ := hfinite
  exact tvMinimizers_eq_of_value_lt_top C hC K hK g hα hx hy hminx hminy
    ((hminx hf₀).trans_lt (tvObjective_lt_top_of_totalVariation_lt_top K g α htv₀))

/-- On a compact convex constraint with a finite-TV feasible point, an injective
forward operator and a positive TV weight give exactly one feasible minimizer.
Compactness gives attainment, while convexity suffices for the uniqueness step. -/
theorem existsUnique_tvMinimizer_on_compact
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω))) (hC : IsCompact C)
    (hconv : Convex ℝ C)
    (hfinite : ∃ f ∈ C, totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) f) < ⊤)
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ] MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (hK : Function.Injective K) (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    {α : ℝ} (hα : 0 < α) :
    ∃! f, f ∈ C ∧ IsMinOn (tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α) C f := by
  obtain ⟨f₀, hf₀, htv₀⟩ := hfinite
  obtain ⟨f, hf, hmin⟩ :=
    ((tvRegularizedLeastSquares_lowerSemicontinuous K g hα).lowerSemicontinuousOn C).exists_isMinOn ⟨f₀, hf₀⟩ hC
  refine ⟨f, ⟨hf, hmin⟩, ?_⟩
  intro y hy
  exact tvMinimizers_eq_of_finiteTV_feasible C hconv ⟨f₀, hf₀, htv₀⟩
    K hK g hα hy.1 hf hy.2 hmin

end VariationalRegularization
