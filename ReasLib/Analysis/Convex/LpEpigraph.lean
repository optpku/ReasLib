/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.PowerCone
public import ReasLib.Analysis.Convex.WithTopFunction
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-!
# ℓₚ epigraph cones and lifted logarithmic barriers

The height-first epigraph cone consists of pairs `(τ, z)` for which
the coordinate ℓₚ seminorm of `z` is at most `τ`. The lifted domain
uses an auxiliary vector `x` whose coordinates sum to `τ` and requires
each triple `(xᵢ, τ, zᵢ)` to lie in a scalar power cone.

The barrier domain requires positive scale and strict coordinatewise
power-cone inequalities. The lifted logarithmic barrier is the sum of
the scalar power-cone barriers, with an explicit formula in terms of
the positive bases and squared slacks.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapter 5.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

open scoped EuclideanSpaceLp

/-- The finite-dimensional `ℓ_p` epigraph cone for `1 ≤ p < ∞` consists of pairs `(τ, z)`
with `‖z‖_[p] ≤ τ`. It is the constrained epigraph over the whole Euclidean space, pulled
back along `Prod.swap` to put the height first. -/
def lpNormEpigraphCone (n : ℕ) (p : EuclideanSpace.LpExponent) :
    Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
  Prod.swap ⁻¹' constrainedEpigraph Set.univ
    (fun z : EuclideanSpace ℝ (Fin n) ↦ (‖z‖_[p] : WithTop ℝ))

/-- A height-vector pair belongs to the finite-dimensional `ℓ_p` epigraph cone exactly when
the vector's intrinsic `ℓ_p` seminorm is at most the height. -/
@[simp] theorem mem_lpNormEpigraphCone_iff
    (n : ℕ) {p : EuclideanSpace.LpExponent} {τ : ℝ} {z : EuclideanSpace ℝ (Fin n)} :
    (τ, z) ∈ lpNormEpigraphCone n p ↔ ‖z‖_[p] ≤ τ := by
  change
    ((z, τ) : EuclideanSpace ℝ (Fin n) × ℝ) ∈
        constrainedEpigraph Set.univ
          (fun w : EuclideanSpace ℝ (Fin n) ↦ (‖w‖_[p] : WithTop ℝ)) ↔
      ‖z‖_[p] ≤ τ
  rw [mem_constrainedEpigraph_iff]
  simp

/-- A vector specified by its real coordinates belongs to the height-first `ℓ_p` epigraph
at height `τ` exactly when the `WithLp` norm of those coordinates is at most `τ`. -/
theorem mem_lpNormEpigraphCone_coord_iff
    (n : ℕ) (p : EuclideanSpace.LpExponent) {τ : ℝ} {z : Fin n → ℝ} :
    (τ, (EuclideanSpace.equiv (Fin n) ℝ).symm z) ∈ lpNormEpigraphCone n p ↔
      ‖WithLp.toLp (p : ENNReal) z‖ ≤ τ := by
  rw [mem_lpNormEpigraphCone_iff, EuclideanSpace.lpNorm_eq_sum]
  rw [PiLp.norm_eq_sum p.toReal_pos (WithLp.toLp (p : ENNReal) z)]
  simp [EuclideanSpace.equiv, Real.norm_eq_abs]

namespace LpEpigraph

variable (n : ℕ)

/-- The coordinate map sends the scale `τ` and vectors `x`, `z` to the scalar triple
`((x i, τ), z i)` at coordinate `i`. -/
abbrev powerConeCoord (τ : ℝ) (x z : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ((ℝ × ℝ) × ℝ) :=
  ((x i, τ), z i)

/-- The lifted domain for the `ℓ_p` epigraph cone consists of triples `(τ, x, z)` such that
each `((x i, τ), z i)` belongs to the scalar power cone and the sum of `x i` equals `τ`. -/
def liftDomain (α : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p |
    (∀ i : Fin n, powerConeCoord n p.1 p.2.1 p.2.2 i ∈ PowerCone.carrier α) ∧
      ∑ i : Fin n, p.2.1 i = p.1}

/-- A triple belongs to the lifted epigraph domain exactly when its vector coordinates are
nonnegative, satisfy the weighted geometric-mean bounds on `|z i|`, and sum to the scale. -/
theorem mem_liftDomain_iff
    (α τ : ℝ) (x z : EuclideanSpace ℝ (Fin n)) :
    (τ, x, z) ∈ liftDomain n α ↔
      (∀ i : Fin n, 0 ≤ x i) ∧
        (∀ i : Fin n, Real.rpow (x i) α * Real.rpow τ (1 - α) ≥ |z i|) ∧
          ∑ i : Fin n, x i = τ := by
  constructor
  · rintro ⟨hp, hsum⟩
    refine ⟨?_, ?_, hsum⟩
    · intro i
      rcases (PowerCone.mem_carrier_iff α (x i) τ (z i)).1 (hp i) with ⟨hxi, -, -⟩
      exact hxi
    · intro i
      rcases (PowerCone.mem_carrier_iff α (x i) τ (z i)).1 (hp i) with ⟨-, -, hzi⟩
      exact hzi
  · rintro ⟨hx, hz, hsum⟩
    refine ⟨?_, hsum⟩
    have hτ : 0 ≤ τ := by
      have hsum_nonneg : 0 ≤ ∑ i : Fin n, x i :=
        Finset.sum_nonneg fun i _ ↦ hx i
      simpa [hsum] using hsum_nonneg
    intro i
    exact (PowerCone.mem_carrier_iff α (x i) τ (z i)).2 ⟨hx i, hτ, hz i⟩

/-- The strict lifted domain of the `ℓ_p`-epigraph logarithmic barrier requires each
`((x i, τ), z i)` to lie in the scalar power-cone interior, with `τ > 0` and
the sum of `x i` equal to `τ`. -/
def barrierDomain (α : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p |
    (∀ i : Fin n, powerConeCoord n p.1 p.2.1 p.2.2 i ∈ interior (PowerCone.carrier α)) ∧
      0 < p.1 ∧
        (∑ i : Fin n, p.2.1 i) = p.1}

/-- Membership in the strict lifted domain is equivalent to coordinatewise scalar
power-cone interior membership, positivity of the scale, and the normalization equation. -/
theorem mem_barrierDomain_iff_interior
    (α τ : ℝ) (x z : EuclideanSpace ℝ (Fin n)) :
    (τ, x, z) ∈ barrierDomain n α ↔
      (∀ i : Fin n, powerConeCoord n τ x z i ∈ interior (PowerCone.carrier α)) ∧
        0 < τ ∧
          (∑ i : Fin n, x i) = τ :=
  Iff.rfl

/-- A triple belongs to the strict lifted domain exactly when its scale and bases are
positive, each squared slack is positive, and the bases sum to the scale. -/
theorem mem_barrierDomain_iff
    (α τ : ℝ) (x z : EuclideanSpace ℝ (Fin n)) :
    (τ, x, z) ∈ barrierDomain n α ↔
      (∀ i : Fin n, 0 < x i) ∧
        0 < τ ∧
          (∀ i : Fin n,
            0 < Real.rpow (x i) (2 * α) * Real.rpow τ (2 * (1 - α)) - (z i) ^ (2 : ℕ)) ∧
            (∑ i : Fin n, x i) = τ := by
  rw [mem_barrierDomain_iff_interior]
  constructor
  · rintro ⟨hcoord, hτ, hsum⟩
    have hstrict (i : Fin n) :=
      (PowerCone.mem_interior_iff α (x i) τ (z i)).1 (hcoord i)
    exact ⟨fun i ↦ (hstrict i).1, hτ,
      fun i ↦ (PowerCone.strictSlack_iff_sqSlackPos (hstrict i).1 hτ).1 (hstrict i).2.2,
      hsum⟩
  · rintro ⟨hx, hτ, hslack, hsum⟩
    refine ⟨?_, hτ, hsum⟩
    intro i
    exact (PowerCone.mem_interior_iff α (x i) τ (z i)).2
      ⟨hx i, hτ, (PowerCone.strictSlack_iff_sqSlackPos (hx i) hτ).2 (hslack i)⟩

/-- The subtype of points in the strict lifted `ℓ_p`-epigraph barrier domain. -/
abbrev BarrierPoint (α : ℝ) :=
  {p : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) // p ∈ barrierDomain n α}

/-- The ambient lifted barrier sums the scalar power-cone logarithmic barriers over
the coordinate triples `((x i, τ), z i)`. -/
def barrierAmbient (α : ℝ) : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ
  | (τ, x, z) => ∑ i : Fin n, PowerCone.logBarrier α (powerConeCoord n τ x z i)

/-- The lifted logarithmic barrier is the restriction of the ambient coordinate sum
to the strict lifted domain. -/
def barrier (α : ℝ) : BarrierPoint n α → ℝ :=
  fun p ↦ barrierAmbient n α p.1

/-- Evaluating the ambient lifted barrier at a triple gives the sum of the scalar
power-cone barriers at its coordinate triples. -/
theorem barrierAmbient_apply
    (α τ : ℝ) (x z : EuclideanSpace ℝ (Fin n)) :
    barrierAmbient n α (τ, x, z) =
      ∑ i : Fin n, PowerCone.logBarrier α (powerConeCoord n τ x z i) :=
  rfl

/-- For nonnegative scale and bases, the ambient lifted barrier is the negative sum
of the logarithms of each squared slack and the corresponding two bases. -/
theorem barrierAmbient_apply_formula
    (α τ : ℝ) (x z : EuclideanSpace ℝ (Fin n)) (hτ : 0 ≤ τ) (hx : ∀ i : Fin n, 0 ≤ x i) :
    barrierAmbient n α (τ, x, z) =
      -∑ i : Fin n,
        (Real.log
            (Real.rpow (x i) (2 * α) * Real.rpow τ (2 * (1 - α)) - (z i) ^ (2 : ℕ)) +
          Real.log (x i) + Real.log τ) := by
  let _ := hτ
  let _ := hx
  unfold barrierAmbient
  calc
    ∑ i : Fin n, PowerCone.logBarrier α (powerConeCoord n τ x z i)
      = ∑ i : Fin n,
          (-(Real.log
              (Real.rpow (x i) (2 * α) * Real.rpow τ (2 * (1 - α)) - (z i) ^ (2 : ℕ)) +
            Real.log (x i) + Real.log τ)) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [PowerCone.logBarrier_apply α (x i) τ (z i)]
          ring_nf
    _ = -∑ i : Fin n,
          (Real.log
              (Real.rpow (x i) (2 * α) * Real.rpow τ (2 * (1 - α)) - (z i) ^ (2 : ℕ)) +
            Real.log (x i) + Real.log τ) := by
          rw [Finset.sum_neg_distrib]

/-- On a strict-domain point the lifted barrier evaluates the ambient map at its underlying triple. -/
@[simp] theorem barrier_apply
    (α : ℝ) (p : BarrierPoint n α) :
    barrier n α p =
      barrierAmbient n α p :=
  rfl

/-- At a triple in the strict lifted domain the barrier is the sum of the scalar
power-cone barriers at its coordinate triples. -/
theorem barrier_apply_triple
    (α τ : ℝ) (x z : EuclideanSpace ℝ (Fin n))
    (h : (τ, x, z) ∈ barrierDomain n α) :
    barrier n α ⟨(τ, x, z), h⟩ =
      ∑ i : Fin n, PowerCone.logBarrier α (powerConeCoord n τ x z i) :=
  rfl

/-- At a triple in the strict lifted domain the barrier is the negative sum of the
logarithms of each squared slack and the corresponding two bases. -/
theorem barrier_apply_triple_formula
    (α τ : ℝ) (x z : EuclideanSpace ℝ (Fin n))
    (h : (τ, x, z) ∈ barrierDomain n α) :
    barrier n α ⟨(τ, x, z), h⟩ =
      -∑ i : Fin n,
        (Real.log
            (Real.rpow (x i) (2 * α) * Real.rpow τ (2 * (1 - α)) - (z i) ^ (2 : ℕ)) +
          Real.log (x i) + Real.log τ) := by
  have hstrict := (mem_barrierDomain_iff n α τ x z).1 h
  have hx : ∀ i : Fin n, 0 ≤ x i := fun i ↦ (hstrict.1 i).le
  have hτ : 0 ≤ τ := hstrict.2.1.le
  simpa [barrier] using
    barrierAmbient_apply_formula n α τ x z hτ hx

end LpEpigraph
