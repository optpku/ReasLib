/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.ClosedBox
public import Mathlib.Order.Interval.Set.ProjIcc
import ReasLib.Analysis.InnerProductSpace.BoxProjection
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Closed cubes in real Euclidean space

`euclideanClosedCube` is the compact coordinate cube `[-T, T]^d`. The cubes
are monotone in the radius, contain the origin for nonnegative radii, and
reduce to the singleton origin at radius zero.

For nonnegative radii, coordinatewise interval projection gives a retraction
onto the cube. This clipping map is nonexpansive for both distance and
extended distance.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

public section

open scoped NNReal

namespace ProbabilityTheory

variable {d : ℕ}

/-- The closed cube `[-T, T]^d` in `ℝ^d`, viewed as a subset of
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def euclideanClosedCube (d : ℕ) (T : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  EuclideanSpace.closedBox
    (WithLp.toLp 2 fun _ : Fin d ↦ -T) (WithLp.toLp 2 fun _ : Fin d ↦ T)

/-- Membership in `euclideanClosedCube d T` is exactly the
coordinatewise condition `x i ∈ [-T, T]`. -/
theorem mem_euclideanClosedCube_iff {T : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanClosedCube d T ↔ ∀ i : Fin d, x i ∈ Set.Icc (-T) T :=
  Iff.rfl

/-- The origin belongs to every nonnegative closed cube. -/
theorem zero_mem_euclideanClosedCube {T : ℝ} (hT : 0 ≤ T) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ euclideanClosedCube d T := by
  apply mem_euclideanClosedCube_iff.mpr
  intro i
  simp [hT]

/-- A smaller Euclidean closed cube sits inside every larger one. -/
theorem euclideanClosedCube_mono {S T : ℝ} (hST : S ≤ T) :
    euclideanClosedCube d S ⊆ euclideanClosedCube d T := by
  intro x hx
  apply mem_euclideanClosedCube_iff.mpr
  intro i
  rcases mem_euclideanClosedCube_iff.mp hx i with ⟨hxL, hxR⟩
  constructor
  · linarith
  · exact le_trans hxR hST

/-- On the zero-radius cube, every point is the origin. -/
theorem eq_zero_of_mem_euclideanClosedCube_zero
    (t : euclideanClosedCube d (0 : ℝ)) :
    (t : EuclideanSpace ℝ (Fin d)) = 0 := by
  -- Proof comment: each coordinate lies in the degenerate interval `[0, 0]`, so every
  -- coordinate vanishes.
  ext i
  have hi : t.1 i ∈ Set.Icc (0 : ℝ) 0 := by
    simpa using mem_euclideanClosedCube_iff.mp t.2 i
  exact le_antisymm (Set.mem_Icc.mp hi).2 (Set.mem_Icc.mp hi).1

/-- The closed cube `euclideanClosedCube d T` is compact. -/
theorem isCompact_euclideanClosedCube (T : ℝ) :
    IsCompact (euclideanClosedCube d T) := by
  -- Proof comment: in finite-dimensional Euclidean space, closed and bounded sets are compact.
  have hClosed : IsClosed (euclideanClosedCube d T) := by
    have hEq :
        euclideanClosedCube d T =
          ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | x i ∈ Set.Icc (-T) T} := by
      ext x
      simp [mem_euclideanClosedCube_iff]
    rw [hEq]
    refine isClosed_iInter fun i ↦ ?_
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i :=
      (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))
    exact
      (isClosed_Icc : IsClosed (Set.Icc (-T) T : Set ℝ)).preimage
        hcont
  have hBounded :
      Bornology.IsBounded (euclideanClosedCube d T) := by
    have hsubset :
        euclideanClosedCube d T ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (((d : ℝ) + 1) * |T|) := by
      intro x hx
      have hcoord : ∀ i : Fin d, |x i| ≤ |T| := by
        intro i
        rcases mem_euclideanClosedCube_iff.mp hx i with ⟨hL, hR⟩
        have hTnonneg : 0 ≤ T := by
          linarith
        have hL' : -|T| ≤ x i := by
          simpa [abs_of_nonneg hTnonneg] using hL
        have hR' : x i ≤ |T| := by
          simpa [abs_of_nonneg hTnonneg] using hR
        exact abs_le.2 ⟨hL', hR'⟩
      have hsq :
          ‖x‖ ^ 2 ≤ (d : ℝ) * |T| ^ 2 := by
        calc
          ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
            simpa [EuclideanSpace.real_norm_sq_eq]
          _ ≤ ∑ i : Fin d, |T| ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hsq_i : (x i) ^ 2 ≤ |T| ^ 2 := by
                  have habs_sq : |x i| ^ 2 ≤ |T| ^ 2 := by
                    nlinarith [abs_nonneg (x i), abs_nonneg T, hcoord i]
                  simpa [sq_abs] using habs_sq
                exact hsq_i
          _ = (d : ℝ) * |T| ^ 2 := by
                simp
      have hsq_bound :
          (d : ℝ) * |T| ^ 2 ≤ ((((d : ℝ) + 1) * |T|) : ℝ) ^ 2 := by
        nlinarith [abs_nonneg T]
      have hnorm : ‖x‖ ≤ (((d : ℝ) + 1) * |T| : ℝ) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        exact le_trans hsq hsq_bound
      simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm
    exact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (((d : ℝ) + 1) * |T|)).isBounded.subset
        hsubset
  exact Metric.isCompact_of_isClosed_isBounded hClosed hBounded

/-- Clip one real coordinate to the interval `[-T, T]`. -/
private noncomputable def clippedCubeCoordinate (T : ℝ≥0) (x : ℝ) : ℝ :=
  (Set.projIcc (-(T : ℝ)) (T : ℝ) (neg_le_self T.2) x : Set.Icc (-(T : ℝ)) (T : ℝ))

/-- Project each coordinate onto `[-T, T]`, giving a point in
`euclideanClosedCube d T`. -/
noncomputable def clipToEuclideanClosedCube
    (T : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanClosedCube d (T : ℝ) :=
  let lower := WithLp.toLp 2 fun _ : Fin d ↦ -(T : ℝ)
  let upper := WithLp.toLp 2 fun _ : Fin d ↦ (T : ℝ)
  let bounds : ∀ i, lower i ≤ upper i := fun _ ↦ neg_le_self T.2
  ⟨EuclideanSpace.projectBox lower upper bounds x,
    EuclideanSpace.projectBox_mem_closedBox lower upper bounds x⟩

/-- Each coordinate of the retracted cube point is its projection onto `[-T, T]`. -/
theorem clipToEuclideanClosedCube_apply
    (T : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (clipToEuclideanClosedCube (d := d) T x : EuclideanSpace ℝ (Fin d)) i =
      (Set.projIcc (-(T : ℝ)) (T : ℝ) (neg_le_self T.2) (x i) : ℝ) := by
  rfl

/-- Clipping fixes points that already lie in the closed cube. -/
theorem clipToEuclideanClosedCube_eq_self
    {T : ℝ≥0} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ euclideanClosedCube d (T : ℝ)) :
    (clipToEuclideanClosedCube (d := d) T x : EuclideanSpace ℝ (Fin d)) = x := by
  -- Proof comment: on coordinates already lying in `[-T, T]`, `Set.projIcc` acts as the
  -- identity.
  ext i
  have hcoord :
      clippedCubeCoordinate T (x i) = x i := by
    unfold clippedCubeCoordinate
    exact congrArg Subtype.val <|
      Set.projIcc_of_mem (a := -(T : ℝ)) (b := (T : ℝ)) (h := neg_le_self T.2)
        (mem_euclideanClosedCube_iff.mp hx i)
  rw [clipToEuclideanClosedCube_apply]
  exact hcoord

/-- Clipping one coordinate to `[-T, T]` is `1`-Lipschitz. -/
private lemma dist_clippedCubeCoordinate_le
    (T : ℝ≥0) (x y : ℝ) :
    dist (clippedCubeCoordinate T x) (clippedCubeCoordinate T y) ≤ dist x y := by
  have hprojLip :
      LipschitzWith 1 fun t : ℝ ↦ (Set.projIcc (-(T : ℝ)) (T : ℝ) (neg_le_self T.2) t : ℝ) := by
    -- Proof comment: projection to a closed interval is itself `1`-Lipschitz on `ℝ`.
    simpa only [mul_one, Function.comp_def] using
      (LipschitzWith.subtype_val (Set.Icc (-(T : ℝ)) (T : ℝ))).comp
        (LipschitzWith.projIcc (a := -(T : ℝ)) (b := T) (h := neg_le_self T.2))
  -- Proof comment: `clippedCubeCoordinate` is just that interval projection with the subtype
  -- coercion erased.
  simpa [clippedCubeCoordinate] using hprojLip.dist_le_mul x y

/-- Coordinatewise clipping into `[-T, T]^d` does not increase the
ambient Euclidean distance. -/
theorem dist_clipToEuclideanClosedCube_le
    (T : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) :
    dist
        ((clipToEuclideanClosedCube (d := d) T x : euclideanClosedCube d (T : ℝ)) :
          EuclideanSpace ℝ (Fin d))
        ((clipToEuclideanClosedCube (d := d) T y : euclideanClosedCube d (T : ℝ)) :
          EuclideanSpace ℝ (Fin d)) ≤
      dist x y := by
  let xT : euclideanClosedCube d (T : ℝ) := clipToEuclideanClosedCube (d := d) T x
  let yT : euclideanClosedCube d (T : ℝ) := clipToEuclideanClosedCube (d := d) T y
  have hcoord :
      ∀ i : Fin d,
        |((xT : EuclideanSpace ℝ (Fin d)) i) - ((yT : EuclideanSpace ℝ (Fin d)) i)| ≤
          |x i - y i| := by
    intro i
    -- Proof comment: each coordinate is clipped by a `1`-Lipschitz interval projection.
    simpa [xT, yT, clipToEuclideanClosedCube_apply, clippedCubeCoordinate, Real.dist_eq] using
      dist_clippedCubeCoordinate_le T (x i) (y i)
  have hsq :
      ‖((xT : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d)) -
          ((yT : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤
        ‖x - y‖ ^ 2 := by
    calc
      ‖((xT : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d)) -
          ((yT : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d))‖ ^ 2
          =
            ∑ i : Fin d,
              ((((xT : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d)) i) -
                (((yT : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d)) i)) ^ 2 := by
              simpa [EuclideanSpace.real_norm_sq_eq]
      _ ≤ ∑ i : Fin d, (x i - y i) ^ 2 := by
            refine Finset.sum_le_sum ?_
            intro i _
            have hi := hcoord i
            have hi_sq :
                |((xT : EuclideanSpace ℝ (Fin d)) i) - ((yT : EuclideanSpace ℝ (Fin d)) i)| ^ 2 ≤
                  |x i - y i| ^ 2 := by
              exact sq_le_sq.mpr (by simpa using hi)
            simpa [sq_abs] using hi_sq
      _ = ‖x - y‖ ^ 2 := by
            simpa [EuclideanSpace.real_norm_sq_eq]
  have hnorm :
      ‖((xT : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d)) -
          ((yT : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d))‖ ≤
        ‖x - y‖ := by
    nlinarith [norm_nonneg
      (((xT : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d)) -
        ((yT : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d))),
      norm_nonneg (x - y), hsq]
  simpa [dist_eq_norm, xT, yT] using hnorm

/-- Coordinatewise clipping into `[-T, T]^d` does not increase extended distance. -/
theorem edist_clipToEuclideanClosedCube_le
    (T : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) :
    edist
        ((clipToEuclideanClosedCube (d := d) T x : euclideanClosedCube d (T : ℝ)) :
          EuclideanSpace ℝ (Fin d))
        ((clipToEuclideanClosedCube (d := d) T y : euclideanClosedCube d (T : ℝ)) :
          EuclideanSpace ℝ (Fin d)) ≤
      edist x y := by
  simpa [edist_dist] using
    ENNReal.ofReal_le_ofReal (dist_clipToEuclideanClosedCube_le (d := d) T x y)

end ProbabilityTheory
