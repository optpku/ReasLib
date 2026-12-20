/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Distribution.TotalVariation.Basic

/-!
# Functions of bounded variation

For an open Euclidean domain `Ω`, the space `BV(Ω)` consists of `L¹(Ω)`
elements whose `L¹` norm plus distributional total variation is finite.
The module provides a constructor and a projection to the underlying
`L¹` element. The norm on `BV(Ω)` is the real value of that finite sum.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 8.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/-- An `L¹(Ω)` function has bounded variation when the sum of its `L¹` norm
and distributional total variation is finite in `EReal`. -/
@[expose]
def IsBV
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) : Prop :=
  ((‖f‖ : ℝ) : EReal) + totalVariation f < ⊤

/-- The space of functions of bounded distributional variation on the canonical
`L¹(Ω)` carrier. -/
@[expose]
def BV
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :=
  {f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) // IsBV f}

/-- Bounded variation is equivalent to finiteness of the extended-real sum
of the `L¹` norm and distributional total variation. -/
theorem isBV_iff
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    IsBV f ↔ ((‖f‖ : ℝ) : EReal) + totalVariation f < ⊤ := by
  -- Expose `IsBV` exactly as its defining finiteness inequality.
  rfl

/-- The bounded-variation space over `Ω`. -/
notation "BV(" Ω ")" => BV Ω

namespace BV

/-- Construct a bounded-variation element from an `L¹(Ω)` function and
a proof of its bounded variation. -/
@[expose]
def ofLp
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (hf : IsBV f) :
    BV Ω :=
  ⟨f, hf⟩

/-- The underlying canonical `L¹(Ω)` element of a bounded-variation function. -/
@[expose]
def toL1
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (u : BV Ω) :
    MeasureTheory.Lp ℝ 1 (domainMeasure Ω) :=
  u.1

/-- Projecting a bounded-variation element constructed by `ofLp` recovers
the supplied `L¹(Ω)` function. -/
theorem ofLp_toL1
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (hf : IsBV f) :
    (ofLp f hf).toL1 = f := by
  -- The constructor stores `f` as the subtype's first projection.
  rfl

/-- The underlying `L¹(Ω)` function of a bounded-variation element
satisfies the bounded-variation finiteness condition. -/
theorem isBV_toL1
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (u : BV Ω) :
    IsBV u.toL1 := by
  -- Transport the stored subtype witness to the projection `u.toL1`.
  simpa [toL1] using u.2

end BV

/-- The norm on `BV(Ω)` is `EReal.toReal` of the sum of the underlying
`L¹` norm and distributional total variation. -/
instance instNormBV
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} :
    Norm (BV Ω) where
  norm u := ((((‖u.toL1‖ : ℝ) : EReal) + totalVariation u.toL1).toReal)

namespace BV

/-- The bounded-variation norm is the real value of the extended-real sum
of the underlying `L¹` norm and distributional total variation. -/
theorem norm_def
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (u : BV Ω) :
    ‖u‖ = ((((‖u.toL1‖ : ℝ) : EReal) + totalVariation u.toL1).toReal) := by
  -- Unfold the `Norm` instance once to expose the declared BV norm formula.
  rfl

/-- Every bounded-variation element has finite extended-real sum of its
underlying `L¹` norm and distributional total variation. -/
theorem norm_add_totalVariation_lt_top
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (u : BV Ω) :
    ((‖u.toL1‖ : ℝ) : EReal) + totalVariation u.toL1 < ⊤ := by
  -- Re-express the stored BV witness as the explicit finiteness inequality.
  simpa [IsBV] using isBV_toL1 u

end BV

end VariationalRegularization
