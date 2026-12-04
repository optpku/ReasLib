/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Basic.Real.Sign
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
public import ReasLib.Optimization.Proximal.Seminorm
public import ReasLib.Analysis.Normed.Lp.Dual
public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct.CoordinatewiseMax

/-!
# Proximal mapping and subdifferential of the coordinate sup norm

On a finite Euclidean product, the dual unit ball of the coordinate sup norm
is the closed ℓ¹ unit ball. The proximal mapping of the sup norm weighted by
`λ > 0` subtracts `λ` times the Euclidean projection of `x / λ` onto that ball
from `x`. At zero the subdifferential is the full ℓ¹ unit ball. At a nonzero
point it is the signed face supported by the coordinates of maximal absolute
value. The final lemmas identify this face with the corresponding set of
norming vectors for the ℓ¹–ℓ∞ pairing.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

open WithLp (ofLp toLp)

noncomputable section

section

variable {ι : Type*} [Fintype ι]

/-- The real sign always has norm at most `1`. -/
lemma real_sign_norm_le_one (r : ℝ) : ‖Real.sign r‖ ≤ 1 := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · simp [Real.sign_of_neg hneg]
  · simp
  · simp [Real.sign_of_pos hpos]

/-- Coordinate multiplying a real number by its sign gives its absolute value. -/
lemma real_mul_sign_eq_abs (r : ℝ) : r * Real.sign r = |r| := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · simp [Real.sign_of_neg hneg, abs_of_neg hneg]
  · simp
  · simp [Real.sign_of_pos hpos, abs_of_pos hpos]

/-- The coordinate sign vector has `ℓ∞` norm at most `1`. -/
lemma coordinate_sign_vector_norm_le_one (y : EuclideanSpace ℝ ι) :
    ‖(WithLp.toLp (p := (⊤ : ENNReal)) (fun i : ι ↦ Real.sign (y.ofLp i)))‖ ≤ 1 := by
  -- Each coordinate sign has norm at most `1`, so the coordinate supremum does too.
  have hnn :
      ‖(WithLp.toLp (p := (⊤ : ENNReal)) (fun i : ι ↦ Real.sign (y.ofLp i)))‖₊ ≤
        (1 : NNReal) := by
    rw [PiLp.nnnorm_toLp, Pi.nnnorm_def]
    refine Finset.sup_le fun i hi ↦ ?_
    exact_mod_cast real_sign_norm_le_one (y.ofLp i)
  exact_mod_cast hnn

-- Proof sketch: use Example 6.47's dual-ball criterion. If `y` lies in the dual ball of the
-- coordinate `ℓ∞` seminorm, test against the coordinate sign vector to recover `EuclideanSpace.l1Norm y ≤ 1`.
-- Conversely, Hölder's `ℓ¹`/`ℓ∞` estimate bounds every pairing by `‖z.ofLp‖`.
/-- The dual unit ball of the coordinate `ℓ∞` seminorm is exactly the
closed `ℓ¹` unit ball `{u : EuclideanSpace ℝ ι | EuclideanSpace.l1Norm u ≤ 1}`. -/
theorem coordinateLinftyDualUnitBall_eq_l1ClosedUnitBall :
    alphaDualUnitBall coordinateLinftySeminorm = ({u : EuclideanSpace ℝ ι | EuclideanSpace.l1Norm u ≤ 1} : Set (EuclideanSpace ℝ ι)) := by
  ext y
  rw [mem_alphaDualUnitBall_iff_le_seminorm]
  change (∀ z, inner ℝ y z ≤ coordinateLinftySeminorm z) ↔ EuclideanSpace.l1Norm y ≤ 1
  constructor
  · intro hy
    let z : EuclideanSpace ℝ ι := WithLp.toLp (p := (2 : ENNReal)) (fun i : ι ↦ Real.sign (y.ofLp i))
    have hz_norm' : ‖WithLp.toLp (p := (⊤ : ENNReal)) z.ofLp‖ ≤ 1 := by
      simpa [z] using coordinate_sign_vector_norm_le_one (ι := ι) y
    have hz_norm : ‖z.ofLp‖ ≤ 1 := by
      simpa using hz_norm'
    have hsum : inner ℝ y z = EuclideanSpace.l1Norm y := by
      calc
        inner ℝ y z = ∑ i, y.ofLp i * Real.sign (y.ofLp i) := by
          simpa [z, dotProduct, mul_comm] using
            EuclideanSpace.inner_toLp_toLp (y.ofLp) (fun i : ι ↦ Real.sign (y.ofLp i))
        _ = ∑ i, |y.ofLp i| := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          exact real_mul_sign_eq_abs (y.ofLp i)
        _ = EuclideanSpace.l1Norm y := by
          symm
          simp [EuclideanSpace.l1Norm_eq_sum_abs]
    have hbound : EuclideanSpace.l1Norm y ≤ ‖z.ofLp‖ := by
      simpa [coordinateLinftySeminorm_apply, hsum] using hy z
    exact hbound.trans hz_norm
  · intro hy z
    have hcoord (i : ι) : |z.ofLp i| ≤ ‖z.ofLp‖ := by
      have hcoord' : ‖z.ofLp i‖₊ ≤ ‖z.ofLp‖₊ := by
        rw [Pi.nnnorm_def]
        exact Finset.le_sup (f := fun b : ι => ‖z.ofLp b‖₊) (Finset.mem_univ i)
      exact_mod_cast hcoord'
    have hinner_eq : inner ℝ y z = ∑ i, y.ofLp i * z.ofLp i := by
      simpa [dotProduct, mul_comm] using EuclideanSpace.inner_toLp_toLp (y.ofLp) (z.ofLp)
    have hinner_le : inner ℝ y z ≤ ∑ i, |y.ofLp i| * |z.ofLp i| := by
      calc
        inner ℝ y z ≤ |inner ℝ y z| := le_abs_self _
        _ = |∑ i, y.ofLp i * z.ofLp i| := by rw [hinner_eq]
        _ ≤ ∑ i, |y.ofLp i * z.ofLp i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |y.ofLp i| * |z.ofLp i| := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [abs_mul]
    calc
      inner ℝ y z ≤ ∑ i, |y.ofLp i| * |z.ofLp i| := hinner_le
      _ ≤ ∑ i, |y.ofLp i| * ‖z.ofLp‖ := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact mul_le_mul_of_nonneg_left (hcoord i) (abs_nonneg _)
      _ = EuclideanSpace.l1Norm y * ‖z.ofLp‖ := by
        rw [← Finset.sum_mul]
        simp [EuclideanSpace.l1Norm_eq_sum_abs]
      _ = ‖z.ofLp‖ * EuclideanSpace.l1Norm y := by rw [mul_comm]
      _ ≤ ‖z.ofLp‖ * 1 := by
        exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
      _ = ‖z.ofLp‖ := by ring
      _ ≤ coordinateLinftySeminorm z := by
        simp [coordinateLinftySeminorm_apply]

/-- The scaled coordinate `ℓ∞` penalty is `alphaNormPenalty` for
`coordinateLinftySeminorm`. -/
lemma coordinateLinftyPenalty_eq_alphaNormPenalty (lam : ℝ) :
    (fun y : EuclideanSpace ℝ ι ↦ ((lam * ‖y.ofLp‖ : ℝ) : EReal)) = alphaNormPenalty coordinateLinftySeminorm lam :=
  by
  funext y
  -- Evaluate the generic penalty and then rewrite the auxiliary seminorm pointwise.
  rw [alphaNormPenalty_apply, coordinateLinftySeminorm_apply]

/-- On a finite Euclidean product `EuclideanSpace ℝ ι`, specializing to `ℝ^n` when `ι = Fin n`, the proximal mapping of the scaled `ℓ∞` norm
`y ↦ λ ‖y.ofLp‖` is the affine image of the projection set onto the closed `ℓ¹` unit ball
`{u : EuclideanSpace ℝ ι | EuclideanSpace.l1Norm u ≤ 1}`. Equivalently, this is the set-valued identity
`prox_{λ ‖·‖∞}(x) = x - λ P_{B_{‖·‖₁}[0,1]}(x / λ)`. -/
theorem prox_linftyNorm_eq_sub_smul_projection_mapping_l1ClosedUnitBall
    (lam : ℝ) (hlam : 0 < lam) (x : EuclideanSpace ℝ ι) :
    prox[fun y : EuclideanSpace ℝ ι ↦ ((lam * ‖y.ofLp‖ : ℝ) : EReal)] x =
      Set.image (fun u : EuclideanSpace ℝ ι ↦ x - lam • u)
        (P[({u : EuclideanSpace ℝ ι | EuclideanSpace.l1Norm u ≤ 1} : Set (EuclideanSpace ℝ ι))] (lam⁻¹ • x)) := by
  -- Rewrite the target penalty through Example 6.47's generic seminorm owner.
  rw [coordinateLinftyPenalty_eq_alphaNormPenalty]
  -- Apply the generic prox formula for a norm and identify its dual unit ball with `{u : EuclideanSpace ℝ ι | EuclideanSpace.l1Norm u ≤ 1}`.
  rw [prox_alphaNormPenalty_eq_sub_smul_projection_mapping_alphaDualUnitBall
    (alpha := coordinateLinftySeminorm) lam hlam x]
  rw [coordinateLinftyDualUnitBall_eq_l1ClosedUnitBall]


end

open scoped BigOperators
open InnerProductSpace (toDualMap)
universe u
section
variable {ι : Type u} [Fintype ι]
-- Local declaration justification (source-local notation): the migrated finite-coordinate API uses one stable EuclideanSpace abbreviation throughout its binders.
local notation "E" => EuclideanSpace ℝ ι
/-- every coordinate of a finite real-valued function is bounded by
its `ℓ∞` norm. -/
lemma abs_le_pi_norm (a : ι → ℝ) (i : ι) :
    |a i| ≤ ‖a‖ := by
  -- Rewrite the sup norm as the finite supremum of coordinate norms.
  have hcoord_nnnorm : ‖a i‖₊ ≤ ‖a‖₊ := by
    rw [Pi.nnnorm_def]
    let f : ι → NNReal := fun j ↦ ‖a j‖₊
    change f i ≤ Finset.univ.sup f
    exact Finset.le_sup (by simp)
  have hcoord : ‖a i‖ ≤ ‖a‖ := by
    exact_mod_cast hcoord_nnnorm
  simpa [Real.norm_eq_abs] using hcoord

/-- coordinatewise bounds by `1` imply an `ℓ∞` norm bound by `1`. -/
lemma piNorm_le_one_of_abs_le_one
    {a : ι → ℝ} (ha : ∀ i, |a i| ≤ 1) :
    ‖a‖ ≤ 1 := by
  -- Reassemble the sup bound from the coordinatewise inequalities.
  have hnnnorm : ‖a‖₊ ≤ 1 := by
    rw [Pi.nnnorm_def]
    refine Finset.sup_le ?_
    intro i hi
    have hcoord : ‖a i‖ ≤ 1 := by
      simpa [Real.norm_eq_abs] using ha i
    exact_mod_cast hcoord
  exact_mod_cast hnnnorm

/-- in `ℝ`, multiplying by `Real.sign` recovers the absolute value.
-/
lemma real_sign_mul_self
    (t : ℝ) :
    Real.sign t * t = |t| := by
  -- Split into the negative, zero, and positive scalar cases.
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · simp [Real.sign_of_neg hneg, abs_of_neg hneg]
  · simp
  · simp [Real.sign_of_pos hpos, abs_of_pos hpos]

/-- the Euclidean/Riesz pairing is the coordinate dot product. -/
private lemma toDualMap_apply_eq_dotProduct (u v : E) :
    ((toDualMap ℝ E v) u : ℝ) = dotProduct (ofLp u) (ofLp v) := by
  -- Convert the Euclidean inner product to coordinates.
  simpa [InnerProductSpace.toDualMap_apply_apply, dotProduct, mul_comm] using
    (EuclideanSpace.inner_toLp_toLp (ofLp v) (ofLp u))

/-- pairing against a translated point splits into a dot-product
difference. -/
lemma toDualMap_apply_sub_eq_dotProduct_sub
    (x z y : E) :
    ((toDualMap ℝ E z) (y - x) : ℝ) =
      dotProduct (ofLp y) (ofLp z) - dotProduct (ofLp x) (ofLp z) := by
  -- Expand the pairing on the translated vector and separate the two dot products.
  rw [toDualMap_apply_eq_dotProduct]
  simp [sub_eq_add_neg, add_dotProduct, neg_dotProduct]

section NonemptyIndex

variable [Nonempty ι]

/-- `coordinatewiseMax (fun i ↦ |x i|)` is the ambient `ℓ∞` norm.
-/
lemma coordinatewiseMax_abs_eq_linf (x : E) :
    coordinatewiseMax (fun i ↦ |ofLp x i|) = ‖ofLp x‖ := by
  classical
  -- Choose a coordinate with maximal absolute value and compare both max descriptions to it.
  obtain ⟨i, hi⟩ :=
    Finset.exists_maximalFor
      (fun j : ι ↦ ‖ofLp x j‖₊) Finset.univ Finset.univ_nonempty
  have hmax : ∀ j : ι, |ofLp x j| ≤ |ofLp x i| := by
    intro j
    have hle_nnnorm : ‖ofLp x j‖₊ ≤ ‖ofLp x i‖₊ :=
      hi.le (by simp)
    have hle_norm : ‖ofLp x j‖ ≤ ‖ofLp x i‖ := by
      exact_mod_cast hle_nnnorm
    simpa [Real.norm_eq_abs] using hle_norm
  calc
    coordinatewiseMax (fun j ↦ |ofLp x j|) = |ofLp x i| := by
      rw [coordinatewiseMax_eq_sup']
      refine le_antisymm ?_ ?_
      · exact
          Finset.sup'_le Finset.univ_nonempty (fun j : ι ↦ |ofLp x j|) <|
            by
              intro j hj
              exact hmax j
      · exact
          Finset.le_sup' (fun j : ι ↦ |ofLp x j|) (Finset.mem_univ i)
    _ = ‖ofLp x‖ := by
      simpa using (linf_norm_eq_abs_of_coordinate_maximizer (ofLp x) i hmax).symm

end NonemptyIndex

/-- an `ℓ₁`-unit vector pairs with every `ℓ∞` vector by at most the
`ℓ∞` norm. -/
lemma dotProduct_le_linf_of_l1_norm_le_one
    (z : E) (hz : EuclideanSpace.l1Norm z ≤ 1) (v : ι → ℝ) :
    dotProduct v (ofLp z) ≤ ‖v‖ := by
  -- Bound each coordinate contribution by the sup norm and then sum the `ℓ₁` coefficients.
  have hnorm_l1 : EuclideanSpace.l1Norm z = ∑ i, |ofLp z i| := by
    change EuclideanSpace.l1Norm z = ∑ i, |z i|
    exact EuclideanSpace.l1Norm_eq_sum_abs z
  calc
    dotProduct v (ofLp z) = ∑ i, v i * ofLp z i := by
      rfl
    _ ≤ ∑ i, |v i| * |ofLp z i| := by
      refine Finset.sum_le_sum ?_
      intro i hi
      simpa [abs_mul] using (le_abs_self (v i * ofLp z i))
    _ ≤ ∑ i, ‖v‖ * |ofLp z i| := by
      refine Finset.sum_le_sum ?_
      intro i hi
      exact mul_le_mul_of_nonneg_right (abs_le_pi_norm v i) (abs_nonneg _)
    _ = ‖v‖ * ∑ i, |ofLp z i| := by
      rw [Finset.mul_sum]
    _ = ‖v‖ * EuclideanSpace.l1Norm z := by
      rw [hnorm_l1]
    _ ≤ ‖v‖ * 1 := by
      gcongr
    _ = ‖v‖ := by
      ring

/-- a vector whose pairing is bounded by the `ℓ∞` norm has `ℓ₁`
norm at most `1`. -/
lemma l1_norm_le_one_of_dotProduct_le_linf
    (z : E) (hz : ∀ v : ι → ℝ, dotProduct v (ofLp z) ≤ ‖v‖) :
    EuclideanSpace.l1Norm z ≤ 1 := by
  -- Test the support inequality on the coordinatewise sign vector of `z`.
  have hsign_norm : ‖fun i : ι ↦ Real.sign (ofLp z i)‖ ≤ 1 := by
    refine piNorm_le_one_of_abs_le_one ?_
    intro i
    rcases lt_trichotomy (ofLp z i) 0 with hneg | hzero | hpos
    · simp [Real.sign_of_neg hneg]
    · simp [hzero]
    · simp [Real.sign_of_pos hpos]
  have hpair :
      dotProduct (fun i : ι ↦ Real.sign (ofLp z i)) (ofLp z) =
        EuclideanSpace.l1Norm z := by
    calc
      dotProduct (fun i : ι ↦ Real.sign (ofLp z i)) (ofLp z) =
          ∑ i, Real.sign (ofLp z i) * ofLp z i := by
            rfl
      _ = ∑ i, |ofLp z i| := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            exact real_sign_mul_self (ofLp z i)
      _ = EuclideanSpace.l1Norm z := by
            exact (EuclideanSpace.l1Norm_eq_sum_abs z).symm
  calc
    EuclideanSpace.l1Norm z =
        dotProduct (fun i : ι ↦ Real.sign (ofLp z i)) (ofLp z) := hpair.symm
    _ ≤ ‖fun i : ι ↦ Real.sign (ofLp z i)‖ := hz _
    _ ≤ 1 := hsign_norm

/-- Euclidean subgradients of `x ↦ ‖ofLp x‖` are exactly the
`ℓ₁`-unit vectors that attain the support value at the base point. -/
lemma mem_euclideanSubdifferentialAt_linf_iff
    {x z : E} :
    z ∈ euclideanSubdifferentialAt (fun y : E ↦ ‖ofLp y‖) x ↔
      EuclideanSpace.l1Norm z ≤ 1 ∧ (toDualMap ℝ E z) x = ‖ofLp x‖ := by
  constructor
  · intro hz
    rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential,
      mem_subdifferential, is_subgradient_at_coe_iff] at hz
    -- Test the subgradient inequality at `0` and `2 • x` to recover the support equality.
    have hzero : ‖ofLp (0 : E)‖ ≥ ‖ofLp x‖ + (toDualMap ℝ E z) (0 - x) := hz 0
    have hge : ‖ofLp x‖ ≤ (toDualMap ℝ E z) x := by
      have hzero' : 0 ≥ ‖ofLp x‖ - (toDualMap ℝ E z) x := by
        simpa using hzero
      linarith
    have htwo : ‖ofLp ((2 : ℝ) • x)‖ ≥ ‖ofLp x‖ + (toDualMap ℝ E z) ((2 : ℝ) • x - x) := by
      simpa using hz ((2 : ℝ) • x)
    have hle : (toDualMap ℝ E z) x ≤ ‖ofLp x‖ := by
      have htwo' : ‖ofLp x + ofLp x‖ ≥ ‖ofLp x‖ + (toDualMap ℝ E z) x := by
        simpa [two_smul] using htwo
      have hnorm2 : ‖ofLp x + ofLp x‖ = 2 * ‖ofLp x‖ := by
        simpa [two_smul] using (norm_smul (2 : ℝ) (ofLp x))
      have htwo'' : 2 * ‖ofLp x‖ ≥ ‖ofLp x‖ + (toDualMap ℝ E z) x := by
        rw [← hnorm2]
        exact htwo'
      linarith
    have hpairEq : (toDualMap ℝ E z) x = ‖ofLp x‖ := le_antisymm hle hge
    -- Rewrite the translated affine inequality as the dual support bound.
    have hsupport : ∀ v : ι → ℝ, dotProduct v (ofLp z) ≤ ‖v‖ := by
      intro v
      have hv : ‖ofLp (toLp 2 v)‖ ≥ ‖ofLp x‖ + (toDualMap ℝ E z) (toLp 2 v - x) := by
        simpa using hz (toLp 2 v)
      have hpairv :
          (toDualMap ℝ E z) (toLp 2 v - x) =
            dotProduct v (ofLp z) - ‖ofLp x‖ := by
        calc
          (toDualMap ℝ E z) (toLp 2 v - x) =
              dotProduct (ofLp (toLp 2 v)) (ofLp z) - dotProduct (ofLp x) (ofLp z) := by
                simpa using toDualMap_apply_sub_eq_dotProduct_sub x z (toLp 2 v)
          _ = dotProduct v (ofLp z) - dotProduct (ofLp x) (ofLp z) := by
                simp
          _ = dotProduct v (ofLp z) - (toDualMap ℝ E z) x := by
                rw [toDualMap_apply_eq_dotProduct]
          _ = dotProduct v (ofLp z) - ‖ofLp x‖ := by
                rw [hpairEq]
      calc
        dotProduct v (ofLp z) = ‖ofLp x‖ + (toDualMap ℝ E z) (toLp 2 v - x) := by
          rw [hpairv]
          ring
        _ ≤ ‖ofLp (toLp 2 v)‖ := hv
        _ = ‖v‖ := by
          simp
    exact ⟨l1_norm_le_one_of_dotProduct_le_linf z hsupport, hpairEq⟩
  · rintro ⟨hzNorm, hpairEq⟩
    rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential,
      mem_subdifferential, is_subgradient_at_coe_iff]
    intro y
    -- Combine the dual support bound with the attained support value at `x`.
    have hySupport : dotProduct (ofLp y) (ofLp z) ≤ ‖ofLp y‖ :=
      dotProduct_le_linf_of_l1_norm_le_one z hzNorm (ofLp y)
    have hpairy :
        (toDualMap ℝ E z) (y - x) = dotProduct (ofLp y) (ofLp z) - ‖ofLp x‖ := by
      calc
        (toDualMap ℝ E z) (y - x) =
            dotProduct (ofLp y) (ofLp z) - dotProduct (ofLp x) (ofLp z) := by
              simpa using toDualMap_apply_sub_eq_dotProduct_sub x z y
        _ = dotProduct (ofLp y) (ofLp z) - (toDualMap ℝ E z) x := by
              rw [toDualMap_apply_eq_dotProduct]
        _ = dotProduct (ofLp y) (ofLp z) - ‖ofLp x‖ := by
              rw [hpairEq]
    calc
      ‖ofLp y‖ ≥ dotProduct (ofLp y) (ofLp z) := hySupport
      _ = ‖ofLp x‖ + (toDualMap ℝ E z) (y - x) := by
            rw [hpairy]
            ring

/-- at the origin, membership in the `ℓ∞` subdifferential is exactly
the `ℓ₁` unit-ball condition. -/
lemma mem_euclideanSubdifferentialAt_linf_zero_iff_l1_norm_le_one
    {z : E} :
    z ∈ euclideanSubdifferentialAt (fun y : E ↦ ‖ofLp y‖) (0 : E) ↔
      EuclideanSpace.l1Norm z ≤ 1 := by
  -- Specialize the support-value characterization to the origin.
  rw [mem_euclideanSubdifferentialAt_linf_iff]
  simp

omit [Fintype ι] in
/-- a nonzero coordinate vector forces the index type to be
nonempty. -/
private lemma nonemptyIndex_of_ne_zero
    {x : E} (hx : x ≠ 0) :
    Nonempty ι := by
  classical
  by_contra hι
  apply hx
  ext i
  exact (hι ⟨i⟩).elim

namespace CoordinateLinfty

/-- any signed active-coordinate simplex vector is a valid Euclidean
subgradient of the `ℓ∞` norm. -/
lemma signed_mem_subdiff_of_mem_activeFace
    {x : E} (hx : x ≠ 0) {coeff : ι → ℝ}
    (hcoeff : coeff ∈ activeCoordinateFace (fun i ↦ |ofLp x i|)) :
    toLp 2 (fun i ↦ coeff i * Real.sign (ofLp x i)) ∈
      euclideanSubdifferentialAt (fun y : E ↦ ‖ofLp y‖) x := by
  classical
  -- Local instance justification (proof-local temporary data): nonzero x supplies the finite index witness needed only by this proof.
  letI : Nonempty ι := nonemptyIndex_of_ne_zero hx
  rcases mem_activeCoordinateFace_iff.mp hcoeff with ⟨hSimplex, hInactive⟩
  -- First check the `ℓ₁` unit-ball constraint on the signed vector.
  have hzNorm :
      ‖toLp 1 (ofLp (toLp 2 fun i ↦ coeff i * Real.sign (ofLp x i)))‖ ≤ 1 := by
    calc
      ‖toLp 1 (ofLp (toLp 2 fun i ↦ coeff i * Real.sign (ofLp x i)))‖ =
          ∑ i, |coeff i * Real.sign (ofLp x i)| := by
            simp [Real.norm_eq_abs, PiLp.norm_eq_of_L1]
      _ ≤ ∑ i, coeff i := by
            refine Finset.sum_le_sum ?_
            intro i hi
            have hcoeff_nonneg : 0 ≤ coeff i := hSimplex.1 i
            have hsign_le_one : |Real.sign (ofLp x i)| ≤ 1 := by
              rcases lt_trichotomy (ofLp x i) 0 with hneg | hzero | hpos
              · simp [Real.sign_of_neg hneg]
              · simp [hzero]
              · simp [Real.sign_of_pos hpos]
            calc
              |coeff i * Real.sign (ofLp x i)| = coeff i * |Real.sign (ofLp x i)| := by
                rw [abs_mul, abs_of_nonneg hcoeff_nonneg]
              _ ≤ coeff i * 1 := mul_le_mul_of_nonneg_left hsign_le_one hcoeff_nonneg
              _ = coeff i := by ring
      _ = 1 := hSimplex.2
  -- Then compute the supporting value exactly on the active coordinates.
  have hweighted :
      ∑ i, coeff i * |ofLp x i| = coordinatewiseMax (fun i ↦ |ofLp x i|) := by
    calc
      ∑ i, coeff i * |ofLp x i| =
          ∑ i, coeff i * coordinatewiseMax (fun j ↦ |ofLp x j|) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            by_cases hactive : coordinatewiseMax (fun j ↦ |ofLp x j|) = |ofLp x i|
            · rw [hactive]
            · simp [hInactive i hactive]
      _ = (∑ i, coeff i) * coordinatewiseMax (fun j ↦ |ofLp x j|) := by
            rw [Finset.sum_mul]
      _ = coordinatewiseMax (fun i ↦ |ofLp x i|) := by
            rw [hSimplex.2, one_mul]
  have hpair :
      (toDualMap ℝ E (toLp 2 fun i ↦ coeff i * Real.sign (ofLp x i))) x = ‖ofLp x‖ := by
    -- Rewrite the pairing as the weighted sum of the active absolute values.
    calc
      (toDualMap ℝ E (toLp 2 fun i ↦ coeff i * Real.sign (ofLp x i))) x =
          dotProduct (ofLp x) (fun i ↦ coeff i * Real.sign (ofLp x i)) := by
            rw [toDualMap_apply_eq_dotProduct]
      _ = ∑ i, coeff i * |ofLp x i| := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            calc
              ofLp x i * (coeff i * Real.sign (ofLp x i)) =
                  coeff i * (Real.sign (ofLp x i) * ofLp x i) := by
                    ring
              _ = coeff i * |ofLp x i| := by
                    rw [real_sign_mul_self]
      _ = coordinatewiseMax (fun i ↦ |ofLp x i|) := hweighted
      _ = ‖ofLp x‖ := coordinatewiseMax_abs_eq_linf x
  rw [mem_euclideanSubdifferentialAt_linf_iff]
  exact ⟨hzNorm, hpair⟩

end CoordinateLinfty

/-- a nonzero Euclidean subgradient of the `ℓ∞` norm is obtained by
taking the absolute coefficients, which form the active-coordinate simplex face. -/
lemma absCoeff_mem_activeCoordinateFace_of_mem_euclideanSubdifferentialAt_linf
    {x z : E} (hx : x ≠ 0)
    (hz : z ∈ euclideanSubdifferentialAt (fun y : E ↦ ‖ofLp y‖) x) :
    let coeff : ι → ℝ := fun i ↦ |ofLp z i|
    coeff ∈ activeCoordinateFace (fun i ↦ |ofLp x i|) ∧
      z = toLp 2 (fun i ↦ coeff i * Real.sign (ofLp x i)) := by
  classical
  -- Local instance justification (proof-local temporary data): nonzero x supplies the finite index witness needed only by this proof.
  letI : Nonempty ι := nonemptyIndex_of_ne_zero hx
  let coeff : ι → ℝ := fun i ↦ |ofLp z i|
  rw [mem_euclideanSubdifferentialAt_linf_iff] at hz
  have hz' := hz
  have hzNorm : EuclideanSpace.l1Norm z ≤ 1 := hz'.1
  have hpair : dotProduct (ofLp x) (ofLp z) = ‖ofLp x‖ := by
    simpa [toDualMap_apply_eq_dotProduct] using! hz'.2
  have hxnorm_pos : 0 < ‖ofLp x‖ := by
    have hx' : ofLp x ≠ 0 := by
      simpa using hx
    exact norm_pos_iff.mpr hx'
  have hsum_coeff_le_one : ∑ i, coeff i ≤ 1 := by
    have hnorm_l1 : EuclideanSpace.l1Norm z = ∑ i, coeff i := by
      change EuclideanSpace.l1Norm z = ∑ i, |z i|
      exact EuclideanSpace.l1Norm_eq_sum_abs z
    rw [hnorm_l1] at hzNorm
    exact hzNorm
  have hdot_le :
      dotProduct (ofLp x) (ofLp z) ≤ ∑ i, |ofLp x i| * coeff i := by
    -- Replace each coordinate product by its absolute value.
    calc
      dotProduct (ofLp x) (ofLp z) = ∑ i, ofLp x i * ofLp z i := by
        rfl
      _ ≤ ∑ i, |ofLp x i| * coeff i := by
            refine Finset.sum_le_sum ?_
            intro i hi
            dsimp [coeff]
            simpa [abs_mul, mul_comm, mul_left_comm, mul_assoc] using
              (le_abs_self (ofLp x i * ofLp z i))
  have habs_le :
      ∑ i, |ofLp x i| * coeff i ≤ ‖ofLp x‖ * ∑ i, coeff i := by
    -- Bound each active absolute value by the ambient `ℓ∞` norm.
    calc
      ∑ i, |ofLp x i| * coeff i ≤ ∑ i, ‖ofLp x‖ * coeff i := by
            refine Finset.sum_le_sum ?_
            intro i hi
            dsimp [coeff]
            exact mul_le_mul_of_nonneg_right (abs_le_pi_norm (ofLp x) i) (abs_nonneg _)
      _ = ‖ofLp x‖ * ∑ i, coeff i := by
            rw [Finset.mul_sum]
  have hsum_coeff_eq_one : ∑ i, coeff i = 1 := by
    have hge_one : 1 ≤ ∑ i, coeff i := by
      have hbound : ‖ofLp x‖ ≤ ‖ofLp x‖ * ∑ i, coeff i := by
        exact le_trans (by simpa [hpair] using hdot_le) habs_le
      nlinarith
    linarith
  have hsum_abs_eq : ∑ i, |ofLp x i| * coeff i = ‖ofLp x‖ := by
    refine le_antisymm ?_ ?_
    · calc
        ∑ i, |ofLp x i| * coeff i ≤ ‖ofLp x‖ * ∑ i, coeff i := habs_le
        _ = ‖ofLp x‖ := by
              rw [hsum_coeff_eq_one, mul_one]
    · simpa [hpair] using hdot_le
  have hgap_zero :
      ∀ i, coeff i * (‖ofLp x‖ - |ofLp x i|) = 0 := by
    -- Equality in the weighted upper bound forces every inactive coefficient to vanish.
    have hnonneg :
        ∀ i, 0 ≤ coeff i * (‖ofLp x‖ - |ofLp x i|) := by
      intro i
      dsimp [coeff]
      exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (abs_le_pi_norm (ofLp x) i))
    have hsum_zero :
        ∑ i, coeff i * (‖ofLp x‖ - |ofLp x i|) = 0 := by
      calc
        ∑ i, coeff i * (‖ofLp x‖ - |ofLp x i|) =
            ∑ i, (coeff i * ‖ofLp x‖ - coeff i * |ofLp x i|) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              ring
        _ = ∑ i, coeff i * ‖ofLp x‖ - ∑ i, coeff i * |ofLp x i| := by
              rw [Finset.sum_sub_distrib]
        _ = ‖ofLp x‖ * ∑ i, coeff i - ∑ i, |ofLp x i| * coeff i := by
              simp_rw [mul_comm (coeff _) ‖ofLp x‖, mul_comm (coeff _) (|ofLp x _|)]
              rw [Finset.mul_sum]
        _ = 0 := by
              rw [hsum_coeff_eq_one, hsum_abs_eq]
              ring
    have hgap_fun : (fun i ↦ coeff i * (‖ofLp x‖ - |ofLp x i|)) = 0 :=
      (Fintype.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum_zero
    intro i
    exact congrFun hgap_fun i
  have hsignGap_zero :
      ∀ i, |ofLp x i| * coeff i - ofLp x i * ofLp z i = 0 := by
    -- Equality in the absolute-value bound fixes the sign on every active coordinate.
    have hnonneg :
        ∀ i, 0 ≤ |ofLp x i| * coeff i - ofLp x i * ofLp z i := by
      intro i
      dsimp [coeff]
      exact sub_nonneg.mpr <| by
        simpa [abs_mul, mul_comm, mul_left_comm, mul_assoc] using
          (le_abs_self (ofLp x i * ofLp z i))
    have hsum_zero :
        ∑ i, (|ofLp x i| * coeff i - ofLp x i * ofLp z i) = 0 := by
      have hsum_prod : ∑ i, ofLp x i * ofLp z i = ‖ofLp x‖ := by
        simpa [dotProduct] using hpair
      calc
        ∑ i, (|ofLp x i| * coeff i - ofLp x i * ofLp z i) =
            ∑ i, |ofLp x i| * coeff i - ∑ i, ofLp x i * ofLp z i := by
              rw [Finset.sum_sub_distrib]
        _ = 0 := by
              rw [hsum_abs_eq, hsum_prod]
              simp
    have hsign_fun : (fun i ↦ |ofLp x i| * coeff i - ofLp x i * ofLp z i) = 0 :=
      (Fintype.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum_zero
    intro i
    exact congrFun hsign_fun i
  have hcoeff_face : coeff ∈ activeCoordinateFace (fun i ↦ |ofLp x i|) := by
    rw [mem_activeCoordinateFace_iff]
    refine ⟨?_, ?_⟩
    · -- The absolute coefficients form a simplex vector.
      exact ⟨fun i ↦ abs_nonneg _, hsum_coeff_eq_one⟩
    · intro i hiInactive
      have hneqNorm : |ofLp x i| ≠ ‖ofLp x‖ := by
        intro hEq
        apply hiInactive
        calc
          coordinatewiseMax (fun j ↦ |ofLp x j|) = ‖ofLp x‖ := coordinatewiseMax_abs_eq_linf x
          _ = |ofLp x i| := hEq.symm
      have hlt : |ofLp x i| < ‖ofLp x‖ :=
        lt_of_le_of_ne (abs_le_pi_norm (ofLp x) i) hneqNorm
      have hgap_pos : 0 < ‖ofLp x‖ - |ofLp x i| := sub_pos.mpr hlt
      rcases mul_eq_zero.mp (hgap_zero i) with hcoeff_zero | hgap_eq_zero
      · exact hcoeff_zero
      · linarith
  have hz_coord :
      ∀ i, ofLp z i = coeff i * Real.sign (ofLp x i) := by
    intro i
    by_cases hactive : coordinatewiseMax (fun j ↦ |ofLp x j|) = |ofLp x i|
    · -- On an active coordinate, equality in the product bound forces the correct sign.
      have hxi_ne : ofLp x i ≠ 0 := by
        apply abs_ne_zero.mp
        have hpos : 0 < |ofLp x i| := by
          calc
            0 < coordinatewiseMax (fun j ↦ |ofLp x j|) := by
                  simpa [coordinatewiseMax_abs_eq_linf x] using hxnorm_pos
            _ = |ofLp x i| := hactive
        exact hpos.ne'
      have hprod_eq : |ofLp x i| * coeff i = ofLp x i * ofLp z i := by
        linarith [hsignGap_zero i]
      have htarget :
          (coeff i * Real.sign (ofLp x i)) * ofLp x i = ofLp z i * ofLp x i := by
        calc
          (coeff i * Real.sign (ofLp x i)) * ofLp x i = coeff i * |ofLp x i| := by
                rw [mul_assoc, real_sign_mul_self]
          _ = ofLp z i * ofLp x i := by
                simpa [mul_comm, mul_left_comm, mul_assoc] using hprod_eq
      exact (mul_right_cancel₀ hxi_ne htarget).symm
    · -- On an inactive coordinate, the coefficient and the coordinate both vanish.
      have hcoeff_zero : coeff i = 0 := by
        exact hcoeff_face.2 i hactive
      have hz_zero : ofLp z i = 0 := by
        exact abs_eq_zero.mp (by simpa [coeff] using hcoeff_zero)
      simp [coeff, hcoeff_zero, hz_zero]
  -- Repackage the recovered absolute coefficients and sign constraints.
  dsimp [coeff]
  refine ⟨hcoeff_face, ?_⟩
  ext i
  simpa using hz_coord i

/-- The Euclidean subdifferential of the coordinate ℓ∞ norm is the ℓ₁ unit ball at the origin and the signed active-coordinate image away from the origin. -/
theorem euclidean_subdifferentialAt_linf_eq_piecewise
    (x : E) :
    euclideanSubdifferentialAt (fun y : E ↦ ‖ofLp y‖) x =
      if x = 0 then
        {z : E | EuclideanSpace.l1Norm z ≤ 1}
      else
        (fun coeff : ι → ℝ ↦ toLp 2 fun i ↦ coeff i * Real.sign (ofLp x i)) ''
          activeCoordinateFace (fun i ↦ |ofLp x i|) := by
  by_cases hx : x = 0
  · -- The origin branch is exactly the `ℓ₁` unit-ball characterization.
    subst x
    rw [ite_eq_left rfl]
    ext z
    exact mem_euclideanSubdifferentialAt_linf_zero_iff_l1_norm_le_one
  · -- Away from the origin, convert both directions through the signed active-face helpers.
    rw [ite_eq_right hx]
    ext z
    constructor
    · intro hz
      have hz' :=
        absCoeff_mem_activeCoordinateFace_of_mem_euclideanSubdifferentialAt_linf
          hx hz
      dsimp at hz'
      rcases hz' with ⟨hcoeff, hzEq⟩
      refine ⟨fun i ↦ |ofLp z i|, hcoeff, hzEq.symm⟩
    · rintro ⟨coeff, hcoeff, rfl⟩
      exact
        CoordinateLinfty.signed_mem_subdiff_of_mem_activeFace hx hcoeff

namespace CoordinateLinfty

/-- Away from the origin, membership in the Euclidean/vector-side subdifferential of `x ↦ ‖x‖∞`
is exactly the signed active-coordinate parametrization. -/
theorem mem_subdiff_iff_exists_signed_activeFace
    {x z : E} (hx : x ≠ 0) :
    z ∈ euclideanSubdifferentialAt (fun y : E ↦ ‖ofLp y‖) x ↔
      ∃ coeff : ι → ℝ,
        coeff ∈ activeCoordinateFace (fun i ↦ |ofLp x i|) ∧
          z = toLp 2 (fun i ↦ coeff i * Real.sign (ofLp x i)) := by
  rw [euclidean_subdifferentialAt_linf_eq_piecewise x, ite_eq_right hx, Set.mem_image]
  constructor
  · rintro ⟨coeff, hcoeff, hz⟩
    exact ⟨coeff, hcoeff, hz.symm⟩
  · rintro ⟨coeff, hcoeff, hz⟩
    exact ⟨coeff, hcoeff, hz.symm⟩

end CoordinateLinfty

/-- At the origin, the Euclidean/vector-side subdifferential of `x ↦ ‖x‖∞` is the canonical
`ℓ₁` unit ball in `EuclideanSpace ℝ ι`. -/
@[simp] theorem euclidean_subdifferentialAt_linf_zero_eq_l1_unitBall :
    euclideanSubdifferentialAt (fun y : E ↦ ‖ofLp y‖) (0 : E) =
      {z : E | EuclideanSpace.l1Norm z ≤ 1} := by
  simpa using euclidean_subdifferentialAt_linf_eq_piecewise (0 : E)

/-- Away from the origin, the Euclidean/vector-side subdifferential of `x ↦ ‖x‖∞` is the signed
active-coordinate face. -/
theorem euclidean_subdifferentialAt_linf_eq_signed_activeCoordinateFace
    (x : E) (hx : x ≠ 0) :
    euclideanSubdifferentialAt (fun y : E ↦ ‖ofLp y‖) x =
      (fun coeff : ι → ℝ ↦ toLp 2 fun i ↦ coeff i * Real.sign (ofLp x i)) ''
        activeCoordinateFace (fun i ↦ |ofLp x i|) := by
  simpa [hx] using euclidean_subdifferentialAt_linf_eq_piecewise x

end


section
variable {ι : Type*} [Fintype ι]
-- Local declaration justification (source-local notation): the migrated finite-coordinate API uses these stable coordinate-space abbreviations in its theorem binders.
local notation "E" => WithLp 1 (ι → ℝ)
-- Local declaration justification (source-local notation): the migrated finite-coordinate API uses these stable coordinate-space abbreviations in its theorem binders.
local notation "E₂" => EuclideanSpace ℝ ι
-- Local declaration justification (source-local notation): the migrated finite-coordinate API uses these stable coordinate-space abbreviations in its theorem binders.
local notation "E*" => WithLp (⊤ : ENNReal) (ι → ℝ)
-- Local declaration justification (source-local notation): the migrated finite-coordinate API uses this transport abbreviation in its theorem binders.
local notation "coordToL1" => (fun z : E₂ ↦ toLp (1 : ENNReal) (ofLp z))
-- Local declaration justification (source-local notation): the migrated theorem preserves the established primal-counterpart notation in its statement.
local notation "Λ[" a "]" => primalCounterparts a
/-- membership in the `coordToL1` image is equivalent to membership
of the canonical Euclidean coordinate representative. -/
lemma coordToL1_mem_image_iff (S : Set E₂) {x : E} :
    x ∈ coordToL1 '' S ↔ toLp 2 (ofLp x) ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    refine ⟨toLp 2 (ofLp x), hx, ?_⟩
    rfl

/-- transporting the signed active-face parameterization through
`coordToL1` only changes the target `WithLp` exponent from `2` to `1`. -/
lemma coordToL1_image_signed_map (a : E*) (S : Set (ι → ℝ)) :
    coordToL1 '' ((fun coeff : ι → ℝ ↦ toLp 2 (fun i ↦ coeff i * Real.sign (a i))) '' S) =
      (fun coeff : ι → ℝ ↦ toLp 1 (fun i ↦ coeff i * Real.sign (a i))) '' S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨coeff, hcoeff, rfl⟩
    refine ⟨coeff, hcoeff, ?_⟩
    rfl
  · rintro ⟨coeff, hcoeff, rfl⟩
    refine ⟨toLp 2 (fun i ↦ coeff i * Real.sign (a i)), ?_, ?_⟩
    · exact ⟨coeff, hcoeff, rfl⟩
    · rfl

/-- the Chapter 10 `Λ[lpPairingDual 1 a]` condition is equivalent
to the Euclidean `ℓ∞` subgradient condition at the same coordinate vector. -/
lemma mem_pc_lpDual_one_iff_subdiff_linf
    (a : E*) {x : E} :
    x ∈ Λ[LinearMap.toContinuousLinearMap (lpPairingDual (1 : ENNReal) (ofLp a))] ↔
      toLp 2 (ofLp x) ∈
        euclideanSubdifferentialAt (fun y : E₂ ↦ ‖ofLp y‖) (toLp 2 (ofLp a)) := by
  constructor
  · intro hx
    rw [mem_innerProductSubdifferentialAt_iff, mem_strongDualSubdifferential, mem_subdifferential,
      is_subgradient_at_coe_iff]
    -- Extract the norming-vector data from the Chapter 10 owner condition.
    have hx' :
        ‖x‖ ≤ 1 ∧
          LinearMap.toContinuousLinearMap (lpPairingDual (1 : ENNReal) (ofLp a)) x =
            ‖LinearMap.toContinuousLinearMap (lpPairingDual (1 : ENNReal) (ofLp a))‖ := by
      change ‖x‖ ≤ 1 ∧
        LinearMap.toContinuousLinearMap (lpPairingDual (1 : ENNReal) (ofLp a)) x =
          ‖LinearMap.toContinuousLinearMap (lpPairingDual (1 : ENNReal) (ofLp a))‖ at hx
      exact hx
    have hxnorm : ‖x‖ ≤ 1 := hx'.1
    have hxa :
        dotProduct (ofLp x) (ofLp a) = ‖ofLp a‖ := by
      calc
        dotProduct (ofLp x) (ofLp a) =
            ‖LinearMap.toContinuousLinearMap (lpPairingDual (1 : ENNReal) (ofLp a))‖ := by
          simpa [lpPairingDual_apply] using hx'.2
        _ = ‖ofLp a‖ := lpPairingDual_one_operatorNorm_eq_linf a
    have hxa_symm : dotProduct (ofLp a) (ofLp x) = ‖ofLp a‖ := by
      -- Commute the dot product so the later translated-pairing identities match the source term.
      simpa [dotProduct_comm] using hxa
    -- Rewrite the Euclidean subgradient inequality as the support inequality `v · x ≤ ‖v‖∞`.
    intro y
    have hy :
        dotProduct (ofLp y) (ofLp x) ≤ ‖ofLp y‖ :=
      dotProduct_le_linf_of_l1_norm_le_one (toLp 2 (ofLp x)) (by
        simpa [PiLp.norm_eq_of_L1, EuclideanSpace.l1Norm_eq_sum_abs] using hxnorm) (ofLp y)
    have hpair :
        ((toDualMap ℝ E₂ (toLp 2 (ofLp x))) (y - toLp 2 (ofLp a)) : ℝ) =
          dotProduct (ofLp y) (ofLp x) - ‖ofLp a‖ := by
      calc
        ((toDualMap ℝ E₂ (toLp 2 (ofLp x))) (y - toLp 2 (ofLp a)) : ℝ) =
            dotProduct (ofLp y) (ofLp x) - dotProduct (ofLp a) (ofLp x) :=
          toDualMap_apply_sub_eq_dotProduct_sub (toLp 2 (ofLp a)) (toLp 2 (ofLp x)) y
        _ = dotProduct (ofLp y) (ofLp x) - ‖ofLp a‖ := by
          rw [hxa_symm]
    -- Normalize the translated affine inequality back to the support estimate `y · x ≤ ‖y‖∞`.
    calc
      ‖ofLp y‖ ≥ dotProduct (ofLp y) (ofLp x) := hy
      _ = ‖ofLp a‖ + ((toDualMap ℝ E₂ (toLp 2 (ofLp x))) (y - toLp 2 (ofLp a)) : ℝ) := by
        rw [hpair]
        ring
  · intro hx
    rw [mem_innerProductSubdifferentialAt_iff, mem_strongDualSubdifferential, mem_subdifferential,
      is_subgradient_at_coe_iff] at hx
    -- First recover the supporting equality `x · a = ‖a‖∞` from the Euclidean subgradient rule.
    have hzero := hx 0
    have hge :
        ‖ofLp a‖ ≤ dotProduct (ofLp x) (ofLp a) := by
      have hpair0 :
          ((toDualMap ℝ E₂ (toLp 2 (ofLp x))) (0 - toLp 2 (ofLp a)) : ℝ) =
            -dotProduct (ofLp a) (ofLp x) := by
        calc
          ((toDualMap ℝ E₂ (toLp 2 (ofLp x))) (0 - toLp 2 (ofLp a)) : ℝ) =
              dotProduct (ofLp (0 : E₂)) (ofLp x) - dotProduct (ofLp a) (ofLp x) :=
            toDualMap_apply_sub_eq_dotProduct_sub (toLp 2 (ofLp a)) (toLp 2 (ofLp x)) 0
          _ = -dotProduct (ofLp a) (ofLp x) := by simp
      have hzero' : 0 ≥ ‖ofLp a‖ - dotProduct (ofLp a) (ofLp x) := by
        -- Specializing the subgradient inequality at `0` gives the lower supporting bound.
        simpa [hpair0] using! hzero
      have hge' : ‖ofLp a‖ ≤ dotProduct (ofLp a) (ofLp x) := by
        linarith
      simpa [dotProduct_comm] using hge'
    have htwo := hx (toLp 2 ((2 : ℝ) • ofLp a))
    have hle :
        dotProduct (ofLp x) (ofLp a) ≤ ‖ofLp a‖ := by
      have hpair2 :
          ((toDualMap ℝ E₂ (toLp 2 (ofLp x)))
              (toLp 2 ((2 : ℝ) • ofLp a) - toLp 2 (ofLp a)) : ℝ) =
            dotProduct (ofLp a) (ofLp x) := by
        calc
          ((toDualMap ℝ E₂ (toLp 2 (ofLp x)))
              (toLp 2 ((2 : ℝ) • ofLp a) - toLp 2 (ofLp a)) : ℝ) =
            dotProduct ((2 : ℝ) • ofLp a) (ofLp x) - dotProduct (ofLp a) (ofLp x) :=
            toDualMap_apply_sub_eq_dotProduct_sub (toLp 2 (ofLp a)) (toLp 2 (ofLp x)) (toLp 2 ((2 : ℝ) • ofLp a))
          _ = (2 : ℝ) * dotProduct (ofLp a) (ofLp x) - dotProduct (ofLp a) (ofLp x) := by
            simp [smul_dotProduct]
          _ = dotProduct (ofLp a) (ofLp x) := by
            ring
      have hle' : dotProduct (ofLp a) (ofLp x) ≤ ‖ofLp a‖ := by
        have hnorm2 : ‖(toLp 2 ((2 : ℝ) • ofLp a)).ofLp‖ = 2 * ‖ofLp a‖ := by
          simpa using norm_smul (2 : ℝ) (ofLp a)
        have htwo' : ‖(toLp 2 ((2 : ℝ) • ofLp a)).ofLp‖ ≥
            ‖ofLp a‖ + dotProduct (ofLp a) (ofLp x) := by
          calc
            ‖(toLp 2 ((2 : ℝ) • ofLp a)).ofLp‖ ≥
                ‖ofLp a‖ +
                  ((toDualMap ℝ E₂ (toLp 2 (ofLp x)))
                    (toLp 2 ((2 : ℝ) • ofLp a) - toLp 2 (ofLp a)) : ℝ) := by
              simpa using htwo
            _ = ‖ofLp a‖ + dotProduct (ofLp a) (ofLp x) := by
              rw [hpair2]
        have htwo'' : 2 * ‖ofLp a‖ ≥ ‖ofLp a‖ + dotProduct (ofLp a) (ofLp x) := by
          simpa [hnorm2] using htwo'
        linarith
      simpa [dotProduct_comm] using hle'
    have hxa : dotProduct (ofLp x) (ofLp a) = ‖ofLp a‖ := le_antisymm hle hge
    have hxa_symm : dotProduct (ofLp a) (ofLp x) = ‖ofLp a‖ := by
      -- The symmetric form is the one that appears in the translated-pairing computations.
      simpa [dotProduct_comm] using hxa
    -- Then every coordinate vector satisfies the dual support inequality `v · x ≤ ‖v‖∞`.
    have hsupport : ∀ v : ι → ℝ, dotProduct v (ofLp x) ≤ ‖v‖ := by
      intro v
      have hv := hx (toLp 2 v)
      have hpairv :
          ((toDualMap ℝ E₂ (toLp 2 (ofLp x))) (toLp 2 v - toLp 2 (ofLp a)) : ℝ) =
            dotProduct v (ofLp x) - ‖ofLp a‖ := by
        calc
          ((toDualMap ℝ E₂ (toLp 2 (ofLp x))) (toLp 2 v - toLp 2 (ofLp a)) : ℝ) =
              dotProduct v (ofLp x) - dotProduct (ofLp a) (ofLp x) :=
            toDualMap_apply_sub_eq_dotProduct_sub (toLp 2 (ofLp a)) (toLp 2 (ofLp x)) (toLp 2 v)
          _ = dotProduct v (ofLp x) - ‖ofLp a‖ := by
            rw [hxa_symm]
      have hv' :
          ‖ofLp a‖ + ((toDualMap ℝ E₂ (toLp 2 (ofLp x))) (toLp 2 v - toLp 2 (ofLp a)) : ℝ) ≤ ‖v‖ := by
        simpa using hv
      -- Normalize the translated affine inequality back to the support estimate `v · x ≤ ‖v‖∞`.
      calc
        dotProduct v (ofLp x) =
            ‖ofLp a‖ + ((toDualMap ℝ E₂ (toLp 2 (ofLp x))) (toLp 2 v - toLp 2 (ofLp a)) : ℝ) := by
          rw [hpairv]
          ring
        _ ≤ ‖v‖ := hv'
    have hxnorm : ‖x‖ ≤ 1 := l1Norm_le_one_of_dot_le_linf x hsupport
    -- Reassemble the Chapter 10 owner condition from the norm bound and the equality case.
    have hpair :
        LinearMap.toContinuousLinearMap (lpPairingDual (1 : ENNReal) (ofLp a)) x =
          ‖LinearMap.toContinuousLinearMap (lpPairingDual (1 : ENNReal) (ofLp a))‖ := by
      calc
        LinearMap.toContinuousLinearMap (lpPairingDual (1 : ENNReal) (ofLp a)) x =
            dotProduct (ofLp x) (ofLp a) := by
          simp [lpPairingDual_apply]
        _ = ‖ofLp a‖ := hxa
        _ = ‖LinearMap.toContinuousLinearMap (lpPairingDual (1 : ENNReal) (ofLp a))‖ := by
          rw [lpPairingDual_one_operatorNorm_eq_linf]
    change ‖x‖ ≤ 1 ∧
      LinearMap.toContinuousLinearMap (lpPairingDual (1 : ENNReal) (ofLp a)) x =
        ‖LinearMap.toContinuousLinearMap (lpPairingDual (1 : ENNReal) (ofLp a))‖
    exact ⟨hxnorm, hpair⟩


/-- Transporting thetransporting the Euclidean subdifferential of the `ℓ∞`
norm from the coordinate model `E₂` to the primal `ℓ₁` space identifies it with the
norming-functional set
`Λ[LinearMap.toContinuousLinearMap (lpPairingDual 1 (ofLp a))]`. -/
theorem pc_lpDual_one_eq_image_subdiff_linf
    (a : E*) :
    Λ[LinearMap.toContinuousLinearMap (lpPairingDual (1 : ENNReal) (ofLp a))] =
      coordToL1 '' euclideanSubdifferentialAt (fun y : E₂ ↦ ‖ofLp y‖) (toLp 2 (ofLp a)) := by
  ext x
  -- Rewrite the image membership through the canonical Euclidean coordinate representative.
  rw [coordToL1_mem_image_iff]
  -- The remaining step is exactly the Chapter 10/Chapter 3 membership bridge.
  exact mem_pc_lpDual_one_iff_subdiff_linf a

-- `euclidean_subdifferentialAt_linf_eq_piecewise`. Under `a ≠ 0`, the `if`-expression in that
-- theorem reduces to the upstream owner `activeCoordinateFace (fun i ↦ |a i|)`, and
-- transporting that branch along `coordToL1` yields the signed active-coordinate convex
-- combinations without introducing a second local wrapper for that image.
/-- for a nonzero `ℓ∞` coefficient vector `a`, the norming-functional set
`Λ[LinearMap.toContinuousLinearMap (lpPairingDual 1 (ofLp a))]` is exactly the set of signed
active-coordinate convex combinations `∑_{i ∈ I(a)} λ_i sign(a_i) e_i`, expressed here as the image
of
`activeCoordinateFace (fun i ↦ |a i|)`. -/
theorem pc_lpDual_one_eq_signed_activeFace
    (a : E*) (ha : a ≠ 0) :
    Λ[LinearMap.toContinuousLinearMap (lpPairingDual (1 : ENNReal) (ofLp a))] =
      (fun coeff : ι → ℝ ↦ toLp 1 (fun i ↦ coeff i * Real.sign (a i))) ''
        activeCoordinateFace (fun i ↦ |a i|) := by
  -- Route correction: rather than unfolding `Λ[·]` again, reuse the proved bridge to the
  -- Euclidean `ℓ∞` subdifferential and then specialize the Chapter 3 nonzero formula.
  rw [pc_lpDual_one_eq_image_subdiff_linf]
  have ha' : toLp 2 (ofLp a) ≠ (0 : E₂) := by
    simpa using ha
  rw [euclidean_subdifferentialAt_linf_eq_signed_activeCoordinateFace (toLp 2 (ofLp a)) ha']
  -- The only remaining bookkeeping is collapsing the outer `coordToL1` transport.
  rw [coordToL1_image_signed_map]


end
