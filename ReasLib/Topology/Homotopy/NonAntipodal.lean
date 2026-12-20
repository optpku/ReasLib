/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ze Yuan, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

module

public import ReasLib.Analysis.Normed.Normalize
public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Analysis.Normed.Module.Ball.Action
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Homotopies of non-antipodal sphere pairs

The straight segment between two non-antipodal points on a unit sphere avoids the origin,
so normalizing it gives a homotopy between the two projections from the space of such
pairs. Keeping the first coordinate fixed during the homotopy preserves non-antipodality.
Consequently, the diagonal inclusion of the sphere into the space of non-antipodal pairs
is a homotopy equivalence with the first projection as its inverse up to homotopy.

## References

* J. P. May, *A Concise Course in Algebraic Topology* (1999), Chapter 2.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

open scoped unitInterval ContinuousMap TopCat

noncomputable section

namespace TopCat.Sphere

/-- The subspace of `S^n × S^n` consisting of pairs of non-antipodal points. -/
abbrev NonAntipodalPairs (n : ℕ) :=
  {pq : 𝕊 n × 𝕊 n | pq.1.down ≠ -pq.2.down}

/-- The diagonal map from `S^n` to the space of non-antipodal pairs in `S^n × S^n`. -/
def diagonal (n : ℕ) : C(𝕊 n, NonAntipodalPairs n) where
  toFun p := ⟨(p, p), ne_neg_of_mem_unit_sphere ℝ p.down⟩
  continuous_toFun := (continuous_id.prodMk continuous_id).subtype_mk
    (fun p ↦ ne_neg_of_mem_unit_sphere ℝ p.down)

/-- Evaluating the diagonal map returns the diagonal pair. -/
@[simp] theorem diagonal_apply (n : ℕ) (p : 𝕊 n) :
    diagonal n p =
      ⟨(p, p), ne_neg_of_mem_unit_sphere ℝ p.down⟩ :=
  rfl

/-- Forgetting the non-antipodal condition gives a continuous map into
`S^n × S^n`. -/
def pairVal (n : ℕ) : C(NonAntipodalPairs n, 𝕊 n × 𝕊 n) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Projection to the first sphere coordinate. -/
def firstProjection (n : ℕ) : C(NonAntipodalPairs n, 𝕊 n) :=
  ContinuousMap.fst.comp (pairVal n)

/-- Projection to the second sphere coordinate. -/
def secondProjection (n : ℕ) : C(NonAntipodalPairs n, 𝕊 n) :=
  ContinuousMap.snd.comp (pairVal n)

/-- The ambient straight-line segment from `p` to `q`. -/
def segmentVector (n : ℕ) (t : ℝ) (p q : 𝕊 n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (1 - t) • (p.down : EuclideanSpace ℝ (Fin (n + 1))) +
    t • (q.down : EuclideanSpace ℝ (Fin (n + 1)))

/-- A non-antipodal pair has no zero convex combination on the segment
joining its endpoints on the sphere. -/
lemma segmentVector_ne_zero (n : ℕ) {p q : 𝕊 n} (h : p.down ≠ -q.down)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    segmentVector n t p q ≠ 0 := by
  let pv : EuclideanSpace ℝ (Fin (n + 1)) := (p.down : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  let qv : EuclideanSpace ℝ (Fin (n + 1)) := (q.down : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  intro hw
  have hw' : t • qv + (1 - t) • pv = 0 := by
    simpa [segmentVector, pv, qv, add_comm] using hw
  have hEq : t • qv = -((1 - t) • pv) := eq_neg_of_add_eq_zero_left hw'
  -- Compare norms to force the convex coefficients to coincide.
  have hnorm' : |t| = |1 - t| := by
    have := congrArg norm hEq
    simpa [pv, qv, norm_smul] using this
  have hnorm : t = 1 - t := by
    rwa [abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)] at hnorm'
  have hnorm2 : 1 - t = t := hnorm.symm
  have ht_pos : 0 < t := by
    by_contra ht
    have ht' : t = 0 := by linarith
    linarith [hnorm]
  have hqv : qv = -pv := by
    apply (smul_right_injective (M := (EuclideanSpace ℝ (Fin (n + 1)))) (show t ≠ 0 by linarith))
    calc
      t • qv = -((1 - t) • pv) := hEq
      _ = t • (-pv) := by rw [hnorm2, smul_neg]
  have hpv : pv = -qv := by
    simpa [eq_comm] using congrArg Neg.neg hqv
  have hcontra : p.down = -q.down := by
    apply Subtype.ext
    simpa [pv, qv] using hpv
  exact h hcontra

/-- The normalized point on the straight-line segment from `p` to `q`. -/
def segmentPoint (n : ℕ) (t : ℝ) (p q : 𝕊 n) (h : p.down ≠ -q.down)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  NormedSpace.normalizeToSphere (segmentVector n t p q) (segmentVector_ne_zero n h ht0 ht1)

/-- At time `0`, the normalized segment returns the first endpoint. -/
@[simp] lemma segmentPoint_zero (n : ℕ) (p q : 𝕊 n) (h : p.down ≠ -q.down) :
    segmentPoint n 0 p q h le_rfl zero_le_one = p.down := by
  -- The segment vector is exactly `p`, so normalization fixes it.
  apply Subtype.ext
  simp [segmentPoint, segmentVector, NormedSpace.normalizeToSphere,
    NormedSpace.normalize_eq_self_of_norm_eq_one]

/-- At time `1`, the normalized segment returns the second endpoint. -/
@[simp] lemma segmentPoint_one (n : ℕ) (p q : 𝕊 n) (h : p.down ≠ -q.down) :
    segmentPoint n 1 p q h zero_le_one le_rfl = q.down := by
  -- The segment vector is exactly `q`, so normalization fixes it.
  apply Subtype.ext
  simp [segmentPoint, segmentVector, NormedSpace.normalizeToSphere,
    NormedSpace.normalize_eq_self_of_norm_eq_one]

/-- The normalized segment never lands at the antipode of the initial
point. -/
lemma segmentPoint_ne_neg_left (n : ℕ) {p q : 𝕊 n} (h : p.down ≠ -q.down)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    segmentPoint n t p q h ht0 ht1 ≠ -p.down := by
  let pv : EuclideanSpace ℝ (Fin (n + 1)) := (p.down : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  let qv : EuclideanSpace ℝ (Fin (n + 1)) := (q.down : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  let w : EuclideanSpace ℝ (Fin (n + 1)) := segmentVector n t p q
  intro hneg
  have hvec : NormedSpace.normalize w = -(pv : EuclideanSpace ℝ (Fin (n + 1))) := by
    exact congrArg Subtype.val hneg
  have hw_eq : w = -(‖w‖ • pv) := by
    -- Rewrite the segment vector using the assumed antipodality of its normalization.
    calc
      w = ‖w‖ • NormedSpace.normalize w := by simp [w]
      _ = -(‖w‖ • pv) := by rw [hvec, smul_neg]
  have hsum : t • qv + ((1 - t) + ‖w‖) • pv = 0 := by
    have hsum0 : w + ‖w‖ • pv = 0 := eq_neg_iff_add_eq_zero.mp hw_eq
    simpa [segmentVector, pv, qv, w, add_assoc, add_left_comm, add_comm, add_smul] using
      hsum0
  have hw_eq' : t • qv = -(((1 - t) + ‖w‖) • pv) := eq_neg_of_add_eq_zero_left hsum
  -- Norms now identify the positive coefficient of `pv` with the coefficient `t` of `qv`.
  have hnorm : t = (1 - t) + ‖w‖ := by
    have := congrArg norm hw_eq'
    simpa [pv, qv, norm_smul, abs_of_nonneg ht0,
      abs_of_nonneg (add_nonneg (sub_nonneg.mpr ht1) (norm_nonneg _))] using this
  have hnorm2 : (1 - t) + ‖w‖ = t := hnorm.symm
  have hqv : qv = -pv := by
    apply (smul_right_injective (M := (EuclideanSpace ℝ (Fin (n + 1)))) (show t ≠ 0 by
      intro ht
      linarith [norm_nonneg w]))
    calc
      t • qv = -(((1 - t) + ‖w‖) • pv) := hw_eq'
      _ = t • (-pv) := by rw [hnorm2, smul_neg]
  have hpv : pv = -qv := by
    simpa [eq_comm] using congrArg Neg.neg hqv
  have hcontra : p.down = -q.down := by
    apply Subtype.ext
    simpa [pv, qv] using hpv
  exact h hcontra

/-- The ambient segment vector varies continuously with time and the
non-antipodal pair. -/
private lemma segmentVector_continuous (n : ℕ) :
    Continuous fun x : unitInterval × NonAntipodalPairs n =>
      segmentVector n x.1 x.2.1.1 x.2.1.2 := by
  -- This is a direct continuity check for the explicit affine formula.
  simpa [segmentVector] using
    (show Continuous fun x : unitInterval × NonAntipodalPairs n =>
      (1 - (x.1 : ℝ)) • (((x.2.1.1).down : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : EuclideanSpace ℝ (Fin (n + 1))) +
        (x.1 : ℝ) • (((x.2.1.2).down : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : EuclideanSpace ℝ (Fin (n + 1))) by
      fun_prop)

/-- The ambient segment vector as a continuous map. -/
def segmentVectorMap (n : ℕ) : C(unitInterval × NonAntipodalPairs n, EuclideanSpace ℝ (Fin (n + 1))) where
  toFun x := segmentVector n x.1 x.2.1.1 x.2.1.2
  continuous_toFun := by exact segmentVector_continuous n

/-- The normalized segment as a continuous map into the raw sphere. -/
def segmentRawMap (n : ℕ) :
    C(unitInterval × NonAntipodalPairs n, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ContinuousMap.normalizeToSphere (segmentVectorMap n)
    (fun x ↦ segmentVector_ne_zero n x.2.2 x.1.2.1 x.1.2.2)

/-- The normalized segment as a continuous map into `S^n`. -/
def segmentMap (n : ℕ) : C(unitInterval × NonAntipodalPairs n, 𝕊 n) :=
  ⟨ULift.up ∘ segmentRawMap n, continuous_uliftUp.comp (segmentRawMap n).continuous⟩

/-- The segment homotopy starts at the first projection. -/
lemma segmentMap_zero (n : ℕ) (pq : NonAntipodalPairs n) :
    segmentMap n (0, pq) = firstProjection n pq := by
  -- Unwrap the `ULift` and use the `t = 0` endpoint computation.
  apply ULift.ext
  change segmentPoint n 0 pq.1.1 pq.1.2 pq.2 le_rfl zero_le_one = pq.1.1.down
  exact segmentPoint_zero n pq.1.1 pq.1.2 pq.2

/-- The segment homotopy ends at the second projection. -/
lemma segmentMap_one (n : ℕ) (pq : NonAntipodalPairs n) :
    segmentMap n (1, pq) = secondProjection n pq := by
  -- Unwrap the `ULift` and use the `t = 1` endpoint computation.
  apply ULift.ext
  change segmentPoint n 1 pq.1.1 pq.1.2 pq.2 zero_le_one le_rfl = pq.1.2.down
  exact segmentPoint_one n pq.1.1 pq.1.2 pq.2

/-- The normalized segment gives a homotopy from the first projection to
the second projection. -/
def projectionHomotopy (n : ℕ) :
    (firstProjection n).Homotopy (secondProjection n) where
  toContinuousMap := segmentMap n
  map_zero_left := segmentMap_zero n
  map_one_left := segmentMap_one n

/-- The product deformation keeps the first coordinate fixed and moves
the second coordinate along the normalized segment. -/
def pairDeformationProductMap (n : ℕ) :
    C(unitInterval × NonAntipodalPairs n, 𝕊 n × 𝕊 n) :=
  ((firstProjection n).comp ContinuousMap.snd).prodMk (segmentMap n)

/-- The product deformation always lands back in the non-antipodal
subspace. -/
private lemma pairDeformationProductMap_mem (n : ℕ) (x : unitInterval × NonAntipodalPairs n) :
    (pairDeformationProductMap n x).1.down ≠ -(pairDeformationProductMap n x).2.down := by
  -- This is exactly the non-antipodality lemma for the normalized segment.
  change x.2.1.1.down ≠ -(segmentRawMap n x)
  intro hneg
  have hneg' : segmentRawMap n x = -x.2.1.1.down := by
    simpa [eq_comm] using congrArg Neg.neg hneg
  exact segmentPoint_ne_neg_left n x.2.2 x.1.2.1 x.1.2.2 (by
    simpa [segmentRawMap, segmentPoint, ContinuousMap.normalizeToSphere,
      segmentVectorMap] using hneg')

/-- The fixed-first-coordinate deformation is pointwise non-antipodal. -/
lemma pairDeformation_nonantipodal (n : ℕ) (x : unitInterval × NonAntipodalPairs n) :
    x.2.1.1.down ≠ -(segmentMap n x).down := by
  -- This is exactly the same normalization argument as above, specialized to the fixed first
  -- coordinate.
  intro hneg
  have hneg' : segmentRawMap n x = -x.2.1.1.down := by
    simpa [segmentMap, segmentRawMap, eq_comm] using congrArg Neg.neg hneg
  exact segmentPoint_ne_neg_left n x.2.2 x.1.2.1 x.1.2.2 (by
    simpa [segmentRawMap, segmentPoint, ContinuousMap.normalizeToSphere,
      segmentVectorMap] using hneg')

/-- The product deformation viewed as a continuous map into the
non-antipodal pair space. -/
def pairDeformationMap (n : ℕ) :
    C(unitInterval × NonAntipodalPairs n, NonAntipodalPairs n) where
  toFun x := ⟨(x.2.1.1, segmentMap n x), by exact pairDeformation_nonantipodal.{_, _, 0} n x⟩
  continuous_toFun := by
    exact Continuous.subtype_mk
      (show Continuous fun x : unitInterval × NonAntipodalPairs n =>
        (x.2.1.1, segmentMap n x) by fun_prop)
      (pairDeformation_nonantipodal.{_, _, 0} n)

/-- The product deformation starts at the diagonal of the first
projection. -/
lemma pairDeformation_zero (n : ℕ) (pq : NonAntipodalPairs n) :
    pairDeformationMap n (0, pq) =
      ((diagonal n).comp (firstProjection n)) pq := by
  -- Compare the underlying pair and then use the `t = 0` endpoint for the moving coordinate.
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change segmentMap n (0, pq) = firstProjection n pq
    exact segmentMap_zero n pq

/-- The product deformation ends at the identity map. -/
lemma pairDeformation_one (n : ℕ) (pq : NonAntipodalPairs n) :
    pairDeformationMap n (1, pq) = ContinuousMap.id (NonAntipodalPairs n) pq := by
  -- Again compare the underlying pair and use the `t = 1` endpoint for the moving coordinate.
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change segmentMap n (1, pq) = secondProjection n pq
    exact segmentMap_one n pq

/-- The first projection is a right homotopy inverse to the diagonal
map. -/
def diagonal_firstProjection_homotopy (n : ℕ) :
    ((diagonal n).comp (firstProjection n)).Homotopy
      (ContinuousMap.id (NonAntipodalPairs n)) where
  toContinuousMap := pairDeformationMap n
  map_zero_left := pairDeformation_zero n
  map_one_left := pairDeformation_one n

/-- The diagonal map `p ↦ (p, p)` from `S^n` to the space of non-antipodal pairs in
`S^n × S^n` is the forward map of a homotopy equivalence. -/
theorem diagonal_homotopyEquiv (n : ℕ) :
    ∃ e : 𝕊 n ≃ₕ NonAntipodalPairs n,
      e.toFun = diagonal n := by
  -- Keeping the first coordinate fixed makes the inverse exactly the first
  -- projection, and the normalized segment supplies the required right homotopy.
  refine ⟨{ toFun := diagonal n
            invFun := firstProjection n
            left_inv := ?_
            right_inv := ⟨diagonal_firstProjection_homotopy n⟩ }, rfl⟩
  -- The left inverse is definitional once we project a diagonal pair.
  refine ⟨(ContinuousMap.Homotopy.refl (ContinuousMap.id (𝕊 n))).cast ?_ rfl⟩
  ext p
  rfl

end TopCat.Sphere
