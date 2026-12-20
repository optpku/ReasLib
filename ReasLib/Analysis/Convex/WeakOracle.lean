/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.MetricSpace.Thickening
public import ReasLib.Complexity.QuerySolver
public import ReasLib.InformationTheory.EncodingSize
import Mathlib.Tactic.NormNum

/-!
# Weak optimization and separation oracles

A circumscribed convex set packages a coordinate-space convex body with a
rational radius for a ball centered at the origin that contains it.
A weak optimization answer gives a rational point within the closed
tolerance neighborhood and bounds the objective on the body up to that
tolerance. A weak separation answer certifies proximity or supplies a
rational normal of sup norm one whose pairing satisfies the relaxed
separation inequality.

The module records the query and instance encoding sizes and uses them to
define polynomial-time query solvers for both problems.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Chapter 7, Section 7.6.
-/

@[expose] public section

variable {n : ℕ}

/-- A circumscribed convex set `(K; n, R)` consists of a convex body `K` in `ℝ^n`
and a chosen rational radius `R` such that the closed ball of radius `R` centered at
zero contains `K`. -/
def CircumscribedConvexSet (n : ℕ) :=
  {p : ConvexBody (Fin n → ℝ) × ℚ //
    ∀ {x : Fin n → ℝ}, x ∈ p.1 → x ∈ Metric.closedBall (0 : Fin n → ℝ) (p.2 : ℝ)}

namespace CircumscribedConvexSet

/-- Construct a circumscribed convex set from a convex body, a rational radius and a proof
that every point of the body lies in the closed ball centered at zero. -/
def mk (body : ConvexBody (Fin n → ℝ)) (radius : ℚ)
    (body_subset_closedBall : ∀ {x : Fin n → ℝ}, x ∈ body →
      x ∈ Metric.closedBall (0 : Fin n → ℝ) (radius : ℝ)) : CircumscribedConvexSet n :=
  ⟨(body, radius), body_subset_closedBall⟩

/-- The convex body of a circumscribed convex set. -/
def body (K : CircumscribedConvexSet n) : ConvexBody (Fin n → ℝ) :=
  K.1.1

/-- The chosen rational outer radius of a circumscribed convex set. -/
def radius (K : CircumscribedConvexSet n) : ℚ :=
  K.1.2

/-- Every point in the underlying convex body belongs to the closed ball of the chosen radius
centered at zero. -/
theorem body_subset_closedBall (K : CircumscribedConvexSet n) {x : Fin n → ℝ}
    (hx : x ∈ K.body) : x ∈ Metric.closedBall (0 : Fin n → ℝ) (K.radius : ℝ) :=
  K.2 hx

/-- The coercion from a circumscribed convex set to its underlying convex body. -/
instance instCoeConvexBody : Coe (CircumscribedConvexSet n) (ConvexBody (Fin n → ℝ)) where
  coe K := K.body

/-- Membership in a circumscribed convex set is membership in its underlying convex body. -/
instance instMembership : Membership (Fin n → ℝ) (CircumscribedConvexSet n) where
  mem K x := x ∈ K.body

/-- A point belongs to a circumscribed convex set exactly when it belongs to the underlying
convex body. -/
@[simp] theorem mem_body_iff {K : CircumscribedConvexSet n} {x : Fin n → ℝ} :
    x ∈ K ↔ x ∈ K.body := by
  rfl

/-- The encoding size of a circumscribed convex set records only the explicit dimension and chosen
outer radius from `(K; n, R)`. -/
def encodingSize (K : CircumscribedConvexSet n) : ℕ :=
  n + EncodingSize.rational K.radius

/-- The enclosing closed-ball condition already forces the chosen outer radius to be nonnegative. -/
theorem radius_nonneg (K : CircumscribedConvexSet n) : 0 ≤ K.radius := by
  obtain ⟨x, hx⟩ := K.body.nonempty
  have hr : (0 : ℝ) ≤ (K.radius : ℝ) := by
    exact le_trans dist_nonneg (show dist x 0 ≤ (K.radius : ℝ) from K.body_subset_closedBall hx)
  exact_mod_cast hr

/-- Every point of a circumscribed convex set lies in the chosen enclosing closed ball. -/
theorem mem_closedBall_of_mem
    {K : CircumscribedConvexSet n}
    {x : Fin n → ℝ}
    (hx : x ∈ K) :
    x ∈ Metric.closedBall (0 : Fin n → ℝ) (K.radius : ℝ) :=
  K.body_subset_closedBall hx

end CircumscribedConvexSet

/-- A weak optimization query consists of a rational objective vector and a positive rational
tolerance. -/
structure WeakOptimizationQuery (n : ℕ) where
  objective : Fin n → ℚ
  epsilon : ℚ
  epsilon_pos : 0 < epsilon

namespace WeakOptimizationQuery

/-- The encoding size of a weak optimization query is the size of the rational objective vector
and the tolerance. -/
def encodingSize (query : WeakOptimizationQuery n) : ℕ :=
  EncodingSize.rationalVector query.objective +
    EncodingSize.rational query.epsilon

end WeakOptimizationQuery

/-- The encoding size of a weak optimization instance is the size of `(K; n, R)` together with the
optimization query. -/
def CircumscribedConvexSet.weakOptimizationEncodingSize
    (K : CircumscribedConvexSet n)
    (query : WeakOptimizationQuery n) : ℕ :=
  K.encodingSize + query.encodingSize

/-- A weak optimization solution is a rational point in the closed `ε`-thickening of the convex
body `K`. Its objective value plus `ε` bounds the value of the rational objective `c`
at every point of `K`. -/
structure WeakOptimizationSolution
    (K : ConvexBody (Fin n → ℝ)) (c : Fin n → ℚ) (ε : ℚ) where
  point : Fin n → ℚ
  point_mem :
    (fun i ↦ (point i : ℝ)) ∈ Metric.cthickening (ε : ℝ) K
  near_optimal {x : Fin n → ℝ} (hx : x ∈ K) :
    (fun i ↦ (c i : ℝ)) ⬝ᵥ x ≤
      (fun i ↦ (c i : ℝ)) ⬝ᵥ (fun i ↦ (point i : ℝ)) + (ε : ℝ)

namespace WeakOptimizationSolution

variable {K : ConvexBody (Fin n → ℝ)} {c : Fin n → ℚ} {ε : ℚ}

/-- The real vector obtained by casting each coordinate of the rational solution point. -/
def realPoint (solution : WeakOptimizationSolution K c ε) : Fin n → ℝ :=
  fun i ↦ (solution.point i : ℝ)

/-- Each coordinate of the real solution point is the corresponding rational coordinate cast
to the reals. -/
@[simp] theorem realPoint_apply (solution : WeakOptimizationSolution K c ε) (i : Fin n) :
    solution.realPoint i = (solution.point i : ℝ) :=
  rfl

end WeakOptimizationSolution

/-- An oracle-polynomial-time weak optimization solver for `K` returns a weak optimization
solution for each query. Its recorded runtime is bounded by a polynomial in the full input
encoding size. -/
abbrev WeakOptimizationSolver (K : CircumscribedConvexSet n) :=
  PolynomialTimeQuerySolver
    (WeakOptimizationQuery n)
    (fun query ↦ WeakOptimizationSolution K.body query.objective query.epsilon)
    K.weakOptimizationEncodingSize

/-- A weak separation query consists of a rational query point and a positive rational tolerance.
-/
structure WeakSeparationQuery (n : ℕ) where
  point : Fin n → ℚ
  delta : ℚ
  delta_pos : 0 < delta

namespace WeakSeparationQuery

/-- The encoding size of a weak separation query is the size of the rational query point and the
tolerance. -/
def encodingSize (query : WeakSeparationQuery n) : ℕ :=
  EncodingSize.rationalVector query.point +
    EncodingSize.rational query.delta

end WeakSeparationQuery

/-- The encoding size of a weak separation instance is the size of `(K; n, R)` together with the
separation query. -/
def CircumscribedConvexSet.weakSeparationEncodingSize
    (K : CircumscribedConvexSet n)
    (query : WeakSeparationQuery n) : ℕ :=
  K.encodingSize + query.encodingSize

/-- A weak separation certificate for a convex body `K` and rational query point `y` has a
rational normal whose value at each point of `K` is at most its value at `y` plus `δ`.
The coordinatewise `L∞` normalization fixes the scale by bounding the absolute values
of all coordinates by one and requiring equality at some coordinate. -/
structure WeakSeparationCertificate
    (K : ConvexBody (Fin n → ℝ)) (y : Fin n → ℚ) (δ : ℚ) where
  normal : Fin n → ℚ
  normal_abs_le_one (i : Fin n) : |normal i| ≤ 1
  normal_abs_eq_one : ∃ i : Fin n, |normal i| = 1
  separates {x : Fin n → ℝ} (hx : x ∈ K) :
    (fun i ↦ (normal i : ℝ)) ⬝ᵥ x ≤
      (fun i ↦ (normal i : ℝ)) ⬝ᵥ (fun i ↦ (y i : ℝ)) + (δ : ℝ)

namespace WeakSeparationCertificate

variable {K : ConvexBody (Fin n → ℝ)} {y : Fin n → ℚ} {δ : ℚ}

/-- The real vector obtained by casting each coordinate of the rational separating normal. -/
def realNormal (certificate : WeakSeparationCertificate K y δ) : Fin n → ℝ :=
  fun i ↦ (certificate.normal i : ℝ)

/-- Each coordinate of the real normal is the corresponding rational coordinate cast to the
reals. -/
@[simp] theorem realNormal_apply (certificate : WeakSeparationCertificate K y δ) (i : Fin n) :
    certificate.realNormal i = (certificate.normal i : ℝ) :=
  rfl

/-- The normal of a weak separation certificate is nonzero because one coordinate has absolute
value one. -/
theorem normal_ne_zero
    {K : ConvexBody (Fin n → ℝ)} {y : Fin n → ℚ} {δ : ℚ}
    (certificate : WeakSeparationCertificate K y δ) :
    certificate.normal ≠ 0 := by
  intro hzero
  rcases certificate.normal_abs_eq_one with ⟨i, hi⟩
  have hfalse : (0 : ℚ) = 1 := by
    simpa [hzero] using hi
  norm_num at hfalse

end WeakSeparationCertificate

/-- A weak separation answer either certifies that the rational query point lies in the closed
`δ`-thickening of `K` or returns a rational separating certificate. -/
inductive WeakSeparationAnswer
    (K : ConvexBody (Fin n → ℝ)) (y : Fin n → ℚ) (δ : ℚ) where
  | near :
      (fun i ↦ (y i : ℝ)) ∈ Metric.cthickening (δ : ℝ) K →
        WeakSeparationAnswer K y δ
  | separated :
      WeakSeparationCertificate K y δ →
        WeakSeparationAnswer K y δ

/-- An oracle-polynomial-time weak separation solver for `K` answers each separation query,
and bounds its recorded runtime by a polynomial in the full input encoding size. -/
abbrev WeakSeparationSolver (K : CircumscribedConvexSet n) :=
  PolynomialTimeQuerySolver
    (WeakSeparationQuery n)
    (fun query ↦ WeakSeparationAnswer K.body query.point query.delta)
    K.weakSeparationEncodingSize
