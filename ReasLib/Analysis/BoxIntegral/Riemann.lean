/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.BoxIntegral.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Riemann box integration on real intervals

The box associated to `a < b` represents `(a, b]` and has closed hull
`[a, b]` under the unique-coordinate identification. Riemann integrability on
the unit interval is expressed by lifting the integrand to this box and weighting
its integral sums by volume.

The module also shows that replacing tags by points in their respective closed
subboxes preserves the Riemann base-set condition at constant radius.
-/

public section

open MeasureTheory
open scoped NNReal

namespace BoxIntegral

namespace Box

/-- Strictly ordered real endpoints give strictly ordered singleton vectors. -/
private theorem ofRealInterval_lower_lt_upper (a b : ℝ) (hab : a < b) :
    ∀ i : Fin 1, (![a] : Fin 1 → ℝ) i < (![b] : Fin 1 → ℝ) i := by
  intro i
  fin_cases i
  exact hab

/-- The one-dimensional box `(a, b]` with closed hull `[a, b]`, for `a < b`. -/
@[expose] def ofRealInterval (a b : ℝ) (hab : a < b) : Box (Fin 1) :=
  Box.mk ![a] ![b] (by exact ofRealInterval_lower_lt_upper a b hab)

/-- The lower endpoint of the interval box has value `a` in its sole coordinate. -/
@[simp] theorem ofRealInterval_lower (a b : ℝ) (hab : a < b) (i : Fin 1) :
    (ofRealInterval a b hab).lower i = a := by
  fin_cases i
  rfl

/-- The upper endpoint of the interval box has value `b` in its sole coordinate. -/
@[simp] theorem ofRealInterval_upper (a b : ℝ) (hab : a < b) (i : Fin 1) :
    (ofRealInterval a b hab).upper i = b := by
  fin_cases i
  rfl

/-- The closed hull of the interval box consists of the vectors between its endpoints. -/
theorem Icc_ofRealInterval (a b : ℝ) (hab : a < b) :
    Box.Icc (ofRealInterval a b hab) = Set.Icc ![a] ![b] := by
  rw [Box.Icc_def]
  rfl

/-- The interval box consists of the vectors whose unique coordinate lies in `(a, b]`. -/
theorem coe_ofRealInterval (a b : ℝ) (hab : a < b) :
    (ofRealInterval a b hab : Set (Fin 1 → ℝ)) = Set.Ioc ![a] ![b] := by
  ext x
  change x ∈ ofRealInterval a b hab ↔ x ∈ Set.Ioc ![a] ![b]
  rw [Box.mem_def, Set.mem_Ioc, Pi.lt_def, Pi.le_def, Pi.le_def]
  constructor
  · intro hx
    exact ⟨⟨fun i ↦ (hx i).1.le, ⟨0, (hx 0).1⟩⟩, fun i ↦ (hx i).2⟩
  · rintro ⟨⟨_, ⟨j, hj⟩⟩, hupper⟩ i
    have hji : j = i := Subsingleton.elim _ _
    subst j
    exact ⟨hj, hupper i⟩

end Box

/-- Riemann integrability on the unit interval, modeled by pulling back along the single
coordinate of the box and using the Lebesgue-volume scalar action. -/
abbrev RiemannIntegrableOnUnitInterval (f : ℝ → ℝ) : Prop :=
  BoxIntegral.Integrable (Box.ofRealInterval 0 1 zero_lt_one) IntegrationParams.Riemann
    (fun x ↦ f (x 0)) volume.toBoxAdditive.toSMul

namespace TaggedPrepartition

variable {ι : Type*} {I : Box ι} [DecidableEq (Box ι)]

/-- Replacing the tags of member boxes by points in their own closed hulls keeps every tag
inside the closed hull of the ambient box. -/
private lemma retag_tag_mem_Icc (π : TaggedPrepartition I)
    (τ : Box ι → ι → ℝ) (hτ : ∀ J, τ J ∈ Box.Icc J) (J : Box ι) :
    (if J ∈ π.boxes then τ J else π.tag J) ∈ Box.Icc I := by
  by_cases hJ : J ∈ π.boxes
  · rw [ite_eq_left hJ]
    exact Box.le_iff_Icc.1 (π.le_of_mem' J hJ) (hτ J)
  · rw [ite_eq_right hJ]
    exact π.tag_mem_Icc J

/-- Replace the tags of member boxes by prescribed points in their closed hulls, keeping
the underlying prepartition and the tags of all other boxes. -/
def retag (π : TaggedPrepartition I) (τ : Box ι → ι → ℝ)
    (hτ : ∀ J, τ J ∈ Box.Icc J) : TaggedPrepartition I where
  toPrepartition := π.toPrepartition
  tag J := if J ∈ π.boxes then τ J else π.tag J
  tag_mem_Icc := retag_tag_mem_Icc π τ hτ

/-- Retagging preserves the underlying prepartition. -/
@[simp] theorem retag_toPrepartition (π : TaggedPrepartition I)
    (τ : Box ι → ι → ℝ) (hτ : ∀ J, τ J ∈ Box.Icc J) :
    (π.retag τ hτ).toPrepartition = π.toPrepartition := by
  rfl

/-- On a member box, retagging uses the prescribed replacement tag. -/
theorem retag_tag_of_mem (π : TaggedPrepartition I)
    (τ : Box ι → ι → ℝ) (hτ : ∀ J, τ J ∈ Box.Icc J) {J : Box ι}
    (hJ : J ∈ π) : (π.retag τ hτ).tag J = τ J := by
  exact ite_eq_left hJ

/-- Off the prepartition, retagging keeps the original tag. -/
theorem retag_tag_of_not_mem (π : TaggedPrepartition I)
    (τ : Box ι → ι → ℝ) (hτ : ∀ J, τ J ∈ Box.Icc J) {J : Box ι}
    (hJ : J ∉ π) : (π.retag τ hτ).tag J = π.tag J := by
  exact ite_eq_right hJ

/-- If a tagged prepartition satisfies the Riemann base-set condition at constant radius
`r / 2`, retagging it within its boxes gives the same condition at constant radius `r`. -/
theorem retag_memBaseSet_riemann [Fintype ι] {c : ℝ≥0}
    (π : TaggedPrepartition I) {r : ℝ} (hr : 0 < r) (hr2 : 0 < r / 2)
    (hπ : IntegrationParams.Riemann.MemBaseSet I c (fun _ ↦ ⟨r / 2, hr2⟩) π)
    (τ : Box ι → ι → ℝ) (hτ : ∀ J, τ J ∈ Box.Icc J) :
    IntegrationParams.Riemann.MemBaseSet I c (fun _ ↦ ⟨r, hr⟩) (π.retag τ hτ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro J hJ y hy
    rw [π.retag_tag_of_mem τ hτ hJ, Metric.mem_closedBall]
    have hy_old : dist y (π.tag J) ≤ r / 2 :=
      Metric.mem_closedBall.1 (hπ.isSubordinate J hJ hy)
    have hnew_old : dist (π.tag J) (τ J) ≤ r / 2 := by
      rw [dist_comm]
      exact Metric.mem_closedBall.1 (hπ.isSubordinate J hJ (hτ J))
    calc
      dist y (τ J) ≤ dist y (π.tag J) + dist (π.tag J) (τ J) := dist_triangle _ _ _
      _ ≤ r / 2 + r / 2 := add_le_add hy_old hnew_old
      _ = r := by ring
  · intro _ J hJ
    rw [π.retag_tag_of_mem τ hτ hJ]
    exact hτ J
  · intro hD
    cases hD
  · intro hD
    cases hD

end TaggedPrepartition

end BoxIntegral
