/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Semicontinuity.Defs
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Topology.Semicontinuity.WithTop

/-!
# Two-block objectives for PALM

The objective `Ψ(x, y) = f(x) + g(y) + H(x, y)` combines two penalties that
can take the value `+∞` with a finite coupling. The standing assumptions
require the penalties to be proper and lower semicontinuous and the coupling
to be continuously differentiable. Under these assumptions the sum is proper
and lower semicontinuous.

The module also gives a pointwise characterization of global minimizers and
evaluation formulas for the zero-dimensional second block and for the lift
to `EReal`.
-/

public section

namespace PALM

/-- The two-block objective Ψ combines `f` and `g` with the real-valued coupling `H`. -/
@[expose] noncomputable def objective {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → WithTop ℝ :=
  fun p ↦ f p.1 + g p.2 + (H p : WithTop ℝ)

/-- Evaluating the objective on a pair gives the sum of the two block terms and the coupling. -/
theorem objective_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    objective f g H (x, y) = f x + g y + (H (x, y) : WithTop ℝ) := by
  -- Unfolding the objective reduces the two projections of `(x, y)`.
  rfl

/-- For a zero-dimensional second block with zero penalty, the PALM objective at
`(x, 0)` is `f x` plus the coupling restricted to the slice `fun z ↦ H (z, 0)`. -/
theorem objective_apply_zeroBlock {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    objective f (fun _ ↦ 0) H (x, 0) = f x + WithTop.some (H (x, 0)) := by
  -- The second block contributes only an additive zero.
  simp only [PALM.objective, add_zero]

/-- A pair `p` minimizes the two-block objective on the whole product exactly when
its objective value is at most that of every pair `(x, y)`. -/
theorem isMinOn_objective_univ_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    IsMinOn (PALM.objective f g H) Set.univ p ↔
      ∀ x y, PALM.objective f g H p ≤ PALM.objective f g H (x, y) := by
  -- On the whole domain, minimality compares the value at `p` with every competitor.
  rw [isMinOn_univ_iff]
  constructor
  · intro h x y
    exact h (x, y)
  · -- An arbitrary competitor is determined by its two coordinates.
    rintro h ⟨x, y⟩
    exact h x y

/-- Standing regularity for a two-block objective: the block terms `f` and `g` are proper and
lower semicontinuous, and the real-valued coupling `H` is C¹ on the entire product. -/
@[expose] def ObjectiveAssumptions {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  (WithTop.IsProper f ∧ LowerSemicontinuous f) ∧
  (WithTop.IsProper g ∧ LowerSemicontinuous g) ∧ ContDiff ℝ 1 H

/-- The standing regularity assumptions are equivalent to properness and lower semicontinuity
of each block term and global C¹ regularity of the real-valued coupling on the product. -/
theorem objectiveAssumptions_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) :
    ObjectiveAssumptions f g H ↔ (WithTop.IsProper f ∧ LowerSemicontinuous f) ∧
      (WithTop.IsProper g ∧ LowerSemicontinuous g) ∧ ContDiff ℝ 1 H :=
  Iff.rfl

/-- The PALM objective is proper whenever both block
objectives are proper. -/
theorem objective_isProper {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ} {g : EuclideanSpace ℝ (Fin m) → WithTop ℝ}
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : WithTop.IsProper f) (hg : WithTop.IsProper g) :
    WithTop.IsProper (PALM.objective f g H) := by
  -- Pair independently chosen finite points; the coupling is real-valued.
  obtain ⟨x, hx⟩ := hf
  obtain ⟨y, hy⟩ := hg
  refine ⟨(x, y), ?_⟩
  exact WithTop.add_lt_top.mpr ⟨WithTop.add_lt_top.mpr ⟨hx, hy⟩, WithTop.coe_lt_top _⟩

/-- Lower semicontinuity of the block objectives and
continuity of the coupling imply lower semicontinuity of the PALM objective. -/
theorem objective_lowerSemicontinuous {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ} {g : EuclideanSpace ℝ (Fin m) → WithTop ℝ}
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) (hH : Continuous H) :
    LowerSemicontinuous (PALM.objective f g H) := by
  exact LowerSemicontinuous.withTop_add_continuous_real
    (LowerSemicontinuous.withTop_add (hf.comp continuous_fst) (hg.comp continuous_snd)) hH

/-- The lifted objective at a lifted point agrees with the
original objective embedded in `EReal`. -/
theorem lifted_objective_apply {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {g : EuclideanSpace ℝ (Fin m) → WithTop ℝ}
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (WithBot.some ∘ objective f g H ∘ WithLp.ofLp) (WithLp.toLp 2 p) =
      (WithBot.some (objective f g H p) : EReal) := by
  -- Forgetting the ℓ² lift returns the original point before evaluating the objective.
  rw [Function.comp_apply, Function.comp_apply, WithLp.ofLp_toLp]

end PALM
