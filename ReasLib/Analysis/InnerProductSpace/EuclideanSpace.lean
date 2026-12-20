/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.ProdL2
import ReasLib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Tactic.Ring
public import ReasLib.LinearAlgebra.Dual.Basis
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import ReasLib.Analysis.Seminorm.PiLp
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import ReasLib.Analysis.InnerProductSpace.ClosedBall

/-!
# Coordinate geometry of real Euclidean spaces

The standard Euclidean norm, distance, and inner product are expressed as finite
coordinate sums. Coordinate `ℓ¹`, finite `ℓᵖ`, and `ℓ∞` norms are available
on the same Euclidean model, with formulas for norm balls and comparisons with
the Euclidean norm. The `ℓ¹` norm is convex and tends to infinity along the
cocompact filter.

The results also transfer sets and subspaces from coordinate functions to
Euclidean space. They relate Euclidean orthogonality and duality to the dot
product, describe affine-span directions and basis pairings, and characterize
filter convergence by coordinatewise convergence.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 1, 3, and 6.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapters 1–4 and 6.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Chapters 10 and 13.
* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 13 and 15.
* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Chapters 3 and 9.
* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 7.1.
* Terence Tao, *Analysis II*, Section 6.3.
-/

open Matrix
open scoped BigOperators RealInnerProductSpace

variable {n : ℕ}

/-- The Euclidean norm on `ℝ^n` is the square root of the sum of the coordinate squares. -/
public theorem euclideanSpace_norm_eq_sqrt_sum_sq (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ = √(∑ i, x i ^ (2 : ℕ)) := by
  simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_eq x

/-- The real coordinate self-dot product is the square of the Euclidean norm. -/
public theorem EuclideanSpace.dotProduct_self_eq_norm_toLp_sq
    {n : ℕ}
    (x : Fin n → ℝ) :
    x ⬝ᵥ x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  -- Read the dot product as the real inner product and use its norm-square identity.
  calc
    x ⬝ᵥ x =
        Inner.inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 x) := by
          simp only [PiLp.inner_apply, Real.inner_apply, dotProduct]
    _ = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 :=
      real_inner_self_eq_norm_sq _

/-- The standard inner product on `EuclideanSpace ℝ (Fin n)` is the textbook dot product. -/
public theorem euclideanSpace_inner_eq_sum_mul (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫ = ∑ i, x i * y i := by
  simpa [dotProduct, mul_comm] using EuclideanSpace.inner_eq_star_dotProduct x y

@[expose] public section

noncomputable section

/-- The coordinate `ℓ∞` seminorm on a finite real Euclidean space is the pullback of the
sup norm on real-valued functions along the Euclidean coordinate linear equivalence. -/
def coordinateLinftySeminorm {ι : Type*} [Fintype ι] : Seminorm ℝ (EuclideanSpace ℝ ι) :=
  (normSeminorm ℝ (ι → ℝ)).comp (EuclideanSpace.equiv ι ℝ).toLinearEquiv.toLinearMap

/-- Evaluating the coordinate `ℓ∞` seminorm gives the sup norm of the underlying function. -/
@[simp] lemma coordinateLinftySeminorm_apply {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) : coordinateLinftySeminorm x = ‖x.ofLp‖ :=
  rfl

namespace EuclideanSpace

/-- The dimensions of a subspace of real Euclidean `n`-space and its orthogonal complement
add up to `n`. -/
theorem finrank_add_finrank_orthogonal (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Module.finrank ℝ L + Module.finrank ℝ Lᗮ = n := by
  simpa [finrank_euclideanSpace_fin] using L.finrank_add_finrank_orthogonal

/-- The real Euclidean vector whose coordinates are all equal to `c`. -/
def const {ι : Type*} (c : ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun _ : ι ↦ c)

/-- Every coordinate of the constant Euclidean vector with value `c` equals `c`. -/
theorem const_apply {ι : Type*} (c : ℝ) (j : ι) :
    const c j = c := rfl

variable {ι : Type*} [Fintype ι]

/-- The Euclidean `ℓ¹` norm on a finite product, specializing to `ℝ^n` when `ι = Fin n`. -/
abbrev l1Norm (x : EuclideanSpace ℝ ι) : ℝ :=
  ‖WithLp.toLp 1 fun i ↦ x i‖

/-- The Euclidean `ℓ¹` norm is the finite sum of the coordinate absolute values. -/
@[simp] theorem l1Norm_eq_sum_abs (x : EuclideanSpace ℝ ι) :
    l1Norm x = ∑ i, |x i| := by
  rw [l1Norm, PiLp.norm_eq_sum]
  · simp
  · norm_num

/-- The canonical coordinate `ℓ₁` seminorm on `ℝⁿ`, obtained by pulling back
`simplexL1Seminorm n` along the Euclidean coordinate equivalence. -/
abbrev l1Seminorm (n : ℕ) : Seminorm ℝ (EuclideanSpace ℝ (Fin n)) :=
  Seminorm.comp (simplexL1Seminorm n) (equiv (Fin n) ℝ).toLinearMap

/-- Applying the coordinate `ℓ₁` seminorm to a Euclidean vector sums the absolute values of its
coordinates. -/
theorem l1Seminorm_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    l1Seminorm n x = ∑ i, ‖x i‖ := by
  change l1Norm x = _
  simpa only [Real.norm_eq_abs] using l1Norm_eq_sum_abs x

/-- The Euclidean norm of any real coordinate vector is at most its coordinate `ℓ₁`
seminorm, the sum of its coordinate norms. -/
theorem norm_le_l1Seminorm (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ l1Seminorm n v := by
  rw [EuclideanSpace.norm_eq, l1Seminorm_apply]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ ↦ norm_nonneg (v i), ?_⟩
  exact Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i : Fin n ↦ ‖v i‖) (fun i _ ↦ norm_nonneg (v i))

/-- The coordinate `ℓ₁` norm tends to `+∞` along the cocompact filter on real Euclidean space. -/
theorem tendsto_l1Norm_cocompact_atTop :
    Filter.Tendsto (l1Norm : EuclideanSpace ℝ (Fin n) → ℝ)
      (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun c ↦ ?_) tendsto_norm_cocompact_atTop
  exact norm_le_l1Seminorm c

/-- The coordinate `ℓ₁` seminorm is a norm on `ℝⁿ`. -/
instance l1Seminorm_isNorm (n : ℕ) : Seminorm.IsNorm (l1Seminorm n) :=
  Seminorm.IsNorm.comp_of_injective (simplexL1Seminorm_isNorm n)
    (equiv (Fin n) ℝ).toLinearMap (equiv (Fin n) ℝ).injective

/-- The admissible exponents for finite-dimensional `ℓ_p` geometry, namely `1 ≤ p < ∞`. -/
abbrev LpExponent := {q : ENNReal // 1 ≤ q ∧ q ≠ ⊤}

namespace LpExponent

/-- The underlying extended nonnegative real of an admissible exponent is at least one. -/
instance instFactOneLE (p : LpExponent) : Fact (1 ≤ (p : ENNReal)) :=
  ⟨p.2.1⟩

/-- The real exponent attached to an admissible `ℓ_p` exponent. -/
abbrev toReal (p : LpExponent) : ℝ :=
  (p : ENNReal).toReal

/-- The real value of an admissible exponent is strictly positive. -/
theorem toReal_pos (p : LpExponent) : 0 < p.toReal :=
  ENNReal.toReal_pos_iff.mpr
    ⟨lt_of_lt_of_le zero_lt_one p.2.1, lt_of_le_of_ne le_top p.2.2⟩

/-- The distinguished admissible exponent is the extended nonnegative real one. -/
instance instOne : One LpExponent where
  one := ⟨(1 : ENNReal), by constructor <;> simp⟩

/-- The distinguished admissible exponent has real value one. -/
@[simp] theorem one_toReal : (1 : LpExponent).toReal = 1 := by
  change (1 : ENNReal).toReal = 1
  exact ENNReal.toReal_one

end LpExponent

private abbrev coordinateLpEquiv (n : ℕ) (p : LpExponent) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] WithLp (p : ENNReal) (Fin n → ℝ) :=
  (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.trans
    (WithLp.linearEquiv (p : ENNReal) ℝ (Fin n → ℝ)).symm

/-- For `1 ≤ p < ∞`, the coordinate `ℓ_p` seminorm on `ℝⁿ` pulls back the norm on
`WithLp (p : ENNReal) (Fin n → ℝ)` along the Euclidean coordinate map. It vanishes only at zero,
its value on a vector is written `‖x‖_[p]`, and its closed balls are the coordinate `ℓ_p` balls. -/
@[no_expose]
def lpSeminorm (n : ℕ) (p : LpExponent) : Seminorm ℝ (EuclideanSpace ℝ (Fin n)) :=
  Seminorm.comp
    (normSeminorm ℝ (WithLp (p : ENNReal) (Fin n → ℝ)))
    (coordinateLpEquiv n p).toLinearMap

private theorem lpSeminorm_toLp (x : EuclideanSpace ℝ (Fin n)) (p : LpExponent) :
    lpSeminorm n p x = ‖WithLp.toLp (p : ENNReal) (fun i ↦ x i)‖ := by
  change ‖coordinateLpEquiv n p x‖ = _
  rfl

/-- The coordinate `ℓ_p` seminorm is a norm because it pulls back a norm along an injective
coordinate map. -/
instance lpSeminorm_isNorm (p : LpExponent) : Seminorm.IsNorm (lpSeminorm n p) :=
  Seminorm.IsNorm.comp_of_injective Seminorm.instIsNormNormSeminorm
    (coordinateLpEquiv n p).toLinearMap (coordinateLpEquiv n p).injective

/-- The coordinate `ℓ_p` seminorm of a vector is the `1 / p` power of the sum of the `p` powers
of the absolute values of its coordinates. -/
theorem lpNorm_eq_sum (x : EuclideanSpace ℝ (Fin n)) (p : LpExponent) :
    lpSeminorm n p x = (∑ i, |x i| ^ p.toReal) ^ (1 / p.toReal : ℝ) := by
  rw [lpSeminorm_toLp x p]
  simpa [Real.norm_eq_abs] using
    PiLp.norm_eq_sum p.toReal_pos (WithLp.toLp (p : ENNReal) fun i ↦ x i)

/-- For `1 ≤ p < ∞`, a point `x` belongs to the coordinate `ℓ_p` closed ball centered at `x₀`
with radius `r` exactly when the `1 / p` power of the sum of the `p` powers of the absolute
coordinate differences between `x` and `x₀` is at most `r`. -/
theorem mem_lpClosedBall_iff_sum (n : ℕ) (p : LpExponent)
    (x₀ x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    x ∈ (lpSeminorm n p).closedBall x₀ r ↔
      (∑ i, |(x - x₀) i| ^ p.toReal) ^ (1 / p.toReal : ℝ) ≤ r := by
  rw [(lpSeminorm n p).mem_closedBall, lpNorm_eq_sum (x - x₀) p]

/-- At exponent one, the coordinate seminorm sums the absolute values of the vector's coordinates. -/
theorem lpSeminorm_one_apply (x : EuclideanSpace ℝ (Fin n)) :
    lpSeminorm n (1 : LpExponent) x = ∑ i, ‖x i‖ := by
  rw [lpNorm_eq_sum x (1 : LpExponent), LpExponent.one_toReal]
  norm_num

/-- The coordinate seminorm at exponent one equals the bundled coordinate `ℓ₁` seminorm. -/
theorem lpSeminorm_one_eq_l1Seminorm :
    lpSeminorm n (1 : LpExponent) = l1Seminorm n := by
  ext x
  rw [l1Seminorm_apply]
  exact lpSeminorm_one_apply x

/-- The coordinate ℓ∞ norm of a real Euclidean vector with finitely many coordinates. -/
def lInfNorm (x : EuclideanSpace ℝ ι) : ℝ :=
  coordinateLinftySeminorm x

/-- The closed `ℓ∞` ball of radius `r` centered at the origin in `ℝⁿ`. -/
abbrev linftyClosedBall {n : ℕ} (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  coordinateLinftySeminorm.closedBall 0 r

end EuclideanSpace

namespace EuclideanSpaceLp

scoped notation:max "‖" x "‖_[" p "]" => EuclideanSpace.lpSeminorm _ p x

end EuclideanSpaceLp

/-- The coordinate `ℓ∞` norm evaluates the coordinate seminorm at the given vector. -/
@[simp] theorem linftyNorm_eq_linftySeminorm {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) : EuclideanSpace.lInfNorm x = coordinateLinftySeminorm x :=
  rfl

/-- A vector belongs to the origin-centered closed `ℓ∞` ball exactly when its
coordinate `ℓ∞` norm is at most the radius. -/
@[simp] theorem mem_linftyClosedBall_iff {n : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ EuclideanSpace.linftyClosedBall r ↔ EuclideanSpace.lInfNorm x ≤ r :=
  coordinateLinftySeminorm.mem_closedBall_zero

/-- The coordinate `ℓ∞` norm equals the ordinary sup norm of the function obtained
by applying the Euclidean coordinate equivalence. -/
@[simp] theorem linftyNorm_eq_coordNorm {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) : EuclideanSpace.lInfNorm x = ‖EuclideanSpace.equiv ι ℝ x‖ :=
  rfl

/-- The coordinate `ℓ∞` norm equals the norm of the same coordinates in `WithLp ⊤`. -/
@[simp] theorem linftyNorm_eq_toLp {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    EuclideanSpace.lInfNorm x = ‖WithLp.toLp ⊤ (fun i ↦ x i)‖ := by
  rw [linftyNorm_eq_coordNorm]
  exact (PiLp.norm_toLp (EuclideanSpace.equiv ι ℝ x)).symm

/-- The coordinate `ℓ∞` norm is the finite supremum of the nonnegative coordinate norms. -/
theorem linftyNorm_eq_sup {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    EuclideanSpace.lInfNorm x = ↑(Finset.univ.sup fun i ↦ ‖x i‖₊) := by
  rw [linftyNorm_eq_coordNorm]
  exact Pi.norm_def (EuclideanSpace.equiv ι ℝ x)

/-- The canonical Euclidean realization of a subset of `ℝ^ι`. -/
abbrev Set.toEuclidean {ι : Type*} [Fintype ι] (S : Set (ι → ℝ)) :
    Set (EuclideanSpace ℝ ι) :=
  (EuclideanSpace.equiv ι ℝ).symm '' S

/-- The Euclidean realization of a real coordinate set is its image under `WithLp.toLp 2`. -/
theorem Set.toEuclidean_eq_toLp_image {ι : Type*} [Fintype ι] (S : Set (ι → ℝ)) :
    S.toEuclidean = WithLp.toLp 2 '' S :=
  rfl

/-- The canonical Euclidean realization of a subspace of `ℝ^ι`. -/
abbrev Submodule.toEuclidean {ι : Type*} [Fintype ι] (L : Submodule ℝ (ι → ℝ)) :
    Submodule ℝ (EuclideanSpace ℝ ι) :=
  L.map (EuclideanSpace.equiv ι ℝ).symm.toLinearMap

/-- The canonical Euclidean realization of `Fin n → ℝ` has inner product given by dot product. -/
lemma EuclideanSpace.inner_toEuclidean_eq_dotProduct
    {n : ℕ}
    (x y : Fin n → ℝ) :
    inner ℝ ((EuclideanSpace.equiv (Fin n) ℝ).symm x)
        ((EuclideanSpace.equiv (Fin n) ℝ).symm y) =
      x ⬝ᵥ y := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

namespace EuclideanSpace

/-- The square root of the self-dot product is the norm of the corresponding Euclidean vector. -/
theorem sqrt_dotProduct_self_eq_norm {n : ℕ} (x : Fin n → ℝ) :
    Real.sqrt (dotProduct x x) =
      ‖((EuclideanSpace.equiv (Fin n) ℝ).symm x : EuclideanSpace ℝ (Fin n))‖ := by
  rw [← inner_toEuclidean_eq_dotProduct x x]
  exact (norm_eq_sqrt_real_inner _).symm

/-- Cauchy–Schwarz for the dot product of finite real coordinate vectors. -/
theorem dotProduct_le_sqrt_mul_sqrt {n : ℕ} (x y : Fin n → ℝ) :
    dotProduct x y ≤ Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := by
  simpa only [dotProduct, pow_two] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y

/-- The dot product with a vector in the Euclidean unit ball is bounded above by the Euclidean
norm of the direction vector. -/
theorem dotProduct_le_sqrt_of_mem_unitBall {n : ℕ} (x y : Fin n → ℝ)
    (hy : Real.sqrt (dotProduct y y) ≤ 1) :
    dotProduct x y ≤ Real.sqrt (dotProduct x x) :=
  (dotProduct_le_sqrt_mul_sqrt x y).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hy)

/-- Over the Euclidean unit ball, the dot product in direction `x` attains the Euclidean norm of
`x` at the normalized vector, with the zero vector serving when `x = 0`. -/
theorem exists_dotProduct_eq_sqrt_on_unitBall {n : ℕ} (x : Fin n → ℝ) :
    ∃ y : Fin n → ℝ, Real.sqrt (dotProduct y y) ≤ 1 ∧
      dotProduct x y = Real.sqrt (dotProduct x x) := by
  by_cases hx : x = 0
  · subst x
    exact ⟨0, by simp, by simp⟩
  · let e := EuclideanSpace.equiv (Fin n) ℝ
    let u := e.symm x
    have hu : u ≠ 0 := by
      intro h
      apply hx
      simpa only [u, e.apply_symm_apply, map_zero] using congrArg e h
    let y := e (NormedSpace.normalize u)
    have hy : e.symm y = NormedSpace.normalize u := e.symm_apply_apply _
    refine ⟨y, ?_, ?_⟩
    · rw [sqrt_dotProduct_self_eq_norm]
      change ‖e.symm y‖ ≤ 1
      rw [hy, NormedSpace.norm_normalize hu]
    · rw [← inner_toEuclidean_eq_dotProduct x y, sqrt_dotProduct_self_eq_norm]
      change inner ℝ u (e.symm y) = ‖u‖
      rw [hy, real_inner_normalize_right]

end EuclideanSpace

/-- In the canonical Euclidean realization of `ℝ^n`, orthogonality to a subspace is equivalent to
vanishing dot product on each vector of that subspace. -/
lemma Submodule.mem_toEuclidean_orthogonal_iff_dotProduct_eq_zero
    {n : ℕ}
    (L : Submodule ℝ (Fin n → ℝ))
    (y : Fin n → ℝ) :
    (EuclideanSpace.equiv (Fin n) ℝ).symm y ∈ L.toEuclideanᗮ ↔
      ∀ z ∈ L, y ⬝ᵥ z = 0 := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv
  constructor
  · intro hy z hz
    have hz' : e z ∈ L.toEuclidean := Submodule.mem_map_of_mem hz
    have hyz : inner ℝ (e y) (e z) = 0 := (L.toEuclidean.mem_orthogonal' (e y)).1 hy _ hz'
    rw [show inner ℝ (e y) (e z) = y ⬝ᵥ z by
      simpa [e] using EuclideanSpace.inner_toEuclidean_eq_dotProduct y z] at hyz
    exact hyz
  · intro hy
    rw [Submodule.mem_orthogonal']
    intro z hz
    rcases hz with ⟨w, hw, rfl⟩
    change inner ℝ (e y) (e w) = 0
    rw [show inner ℝ (e y) (e w) = y ⬝ᵥ w by
      simpa [e] using EuclideanSpace.inner_toEuclidean_eq_dotProduct y w]
    exact hy w hw

/-- The direction of the affine span commutes with the canonical Euclidean realization of `ℝ^n`. -/
lemma Set.direction_affineSpan_toEuclidean
    {n : ℕ}
    (S : Set (Fin n → ℝ)) :
    (affineSpan ℝ S.toEuclidean).direction = (affineSpan ℝ S).direction.toEuclidean := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv
  let f : (Fin n → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) := e.toAffineEquiv.toAffineMap
  have hspan :
      affineSpan ℝ S.toEuclidean = (affineSpan ℝ S).map f := by
    change affineSpan ℝ (((EuclideanSpace.equiv (Fin n) ℝ).symm) '' S) = _
    simpa [e, f] using (AffineSubspace.map_span f S).symm
  have hdir :
      ((affineSpan ℝ S).map f).direction = (affineSpan ℝ S).direction.map f.linear :=
    AffineSubspace.map_direction f (affineSpan ℝ S)
  rw [hspan]
  exact hdir.trans rfl

/-- The affine-span direction of a subset of `ℝ^n` and of its Euclidean realization have the
same dimension. -/
lemma Set.finrank_direction_affineSpan_toEuclidean
    {n : ℕ}
    (S : Set (Fin n → ℝ)) :
    Module.finrank ℝ (affineSpan ℝ S).direction =
      Module.finrank ℝ (affineSpan ℝ S.toEuclidean).direction := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv
  rw [Set.direction_affineSpan_toEuclidean]
  simpa [Submodule.toEuclidean, e] using
    (LinearEquiv.finrank_map_eq e (affineSpan ℝ S).direction).symm

/-- A linear functional is constant on a nonempty set exactly when its
Euclidean realization is orthogonal to the direction of the affine span. -/
lemma Set.mem_orthogonal_direction_toEuclidean_iff_constant_dotProduct
    {n : ℕ}
    {S : Set (Fin n → ℝ)}
    (hS : Set.Nonempty S)
    (y : Fin n → ℝ) :
    (EuclideanSpace.equiv (Fin n) ℝ).symm y ∈ (affineSpan ℝ S).direction.toEuclideanᗮ ↔
      ∃ δ : ℝ, ∀ x ∈ S, y ⬝ᵥ x = δ := by
  rcases hS with ⟨x₀, hx₀⟩
  rw [direction_affineSpan,
    vectorSpan_eq_span_vsub_set_right ℝ hx₀,
    Submodule.mem_toEuclidean_orthogonal_iff_dotProduct_eq_zero]
  constructor
  · intro hy
    refine ⟨y ⬝ᵥ x₀, ?_⟩
    intro x hx
    -- Every displacement from the base point lies in the spanned direction space.
    have hzero : y ⬝ᵥ (x - x₀) = 0 := hy (x - x₀) (Submodule.subset_span ⟨x, hx, rfl⟩)
    exact sub_eq_zero.mp <| by simpa [dotProduct_sub] using hzero
  · rintro ⟨δ, hδ⟩
    -- The constant-value hypothesis kills every generator of the direction space.
    let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ := (dotProductEquiv ℝ (Fin n)) y
    have hspan : Submodule.span ℝ ((fun x : Fin n → ℝ ↦ x - x₀) '' S) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      intro z hz
      rcases hz with ⟨x, hx, rfl⟩
      change φ (x - x₀) = 0
      simp [φ, dotProduct_sub, hδ x hx, hδ x₀ hx₀]
    intro z hz
    exact by
      have hz' : z ∈ LinearMap.ker φ := hspan hz
      simpa [φ] using hz'

/-- The coordinate `ℓ¹` norm is convex on the whole finite-dimensional real Euclidean space. -/
lemma convexOn_univ_euclidean_l1_norm {ι : Type*} [Fintype ι] :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ ι ↦ EuclideanSpace.l1Norm y) := by
  let l1Map : EuclideanSpace ℝ ι →ₗ[ℝ] WithLp (1 : ENNReal) (ι → ℝ) :=
    ((WithLp.linearEquiv (1 : ENNReal) ℝ (ι → ℝ)).symm.toLinearMap).comp
      ((WithLp.linearEquiv (2 : ENNReal) ℝ (ι → ℝ)).toLinearMap)
  have hconv : ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ ι ↦ ‖l1Map y‖) := by
    simpa using! convexOn_univ_norm.comp_linearMap l1Map
  simpa [EuclideanSpace.l1Norm, l1Map] using hconv

/-- On the nonnegative orthant, the Euclidean norm is bounded by the sum of the coordinates. -/
lemma norm_le_sum_coords_of_nonneg
    {m : ℕ} {lam : EuclideanSpace ℝ (Fin m)} (hnonneg : ∀ i : Fin m, 0 ≤ lam i) :
    ‖lam‖ ≤ ∑ i, lam i := by
  have hsum_nonneg : 0 ≤ ∑ i, lam i := by
    exact Finset.sum_nonneg fun i hi ↦ hnonneg i
  have hcoord_le_sum : ∀ i : Fin m, lam i ≤ ∑ j, lam j := by
    intro i
    exact Finset.single_le_sum (fun j hj ↦ hnonneg j) (Finset.mem_univ i)
  have hsum_sq_le : ∑ i, lam i ^ (2 : ℕ) ≤ (∑ i, lam i) ^ (2 : ℕ) := by
    -- Each square `λ_i²` is bounded by `λ_i * ∑ j λ_j`, and summing gives `(\sum_i λ_i)^2`.
    calc
      ∑ i, lam i ^ (2 : ℕ) = ∑ i, lam i * lam i := by
        simp [pow_two]
      _ ≤ ∑ i, lam i * ∑ j, lam j := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact mul_le_mul_of_nonneg_left (hcoord_le_sum i) (hnonneg i)
      _ = (∑ i, lam i) * ∑ j, lam j := by
        rw [Finset.sum_mul]
      _ = (∑ i, lam i) ^ (2 : ℕ) := by
        ring
  -- Convert the Euclidean norm to the square-root formula and compare squares.
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_iff.mpr ?_)
  constructor
  · exact hsum_nonneg
  · simpa [Real.norm_eq_abs, abs_of_nonneg, hnonneg] using hsum_sq_le

/-- A function into a finite real Euclidean space converges to `l` along a filter exactly
when each coordinate converges to the corresponding coordinate of `l`. -/
theorem EuclideanSpace.tendsto_iff_coordinates {α ι : Type*} [Fintype ι]
    {F : Filter α} {x : α → EuclideanSpace ℝ ι} {l : EuclideanSpace ℝ ι} :
    Filter.Tendsto x F (nhds l) ↔
      ∀ k : ι, Filter.Tendsto (fun i ↦ x i k) F (nhds (l k)) := by
  let e := PiLp.homeomorph (p := (2 : ENNReal)) (β := fun _ : ι ↦ ℝ)
  constructor
  · intro hx
    have hfun : Filter.Tendsto (fun i ↦ e (x i)) F (nhds (e l)) :=
      e.continuous.continuousAt.tendsto.comp hx
    intro k
    exact (tendsto_pi_nhds.mp hfun) k
  · intro hcoord
    have hfun : Filter.Tendsto (fun i ↦ e (x i)) F (nhds (e l)) :=
      tendsto_pi_nhds.mpr hcoord
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
      e.symm.continuous.continuousAt.tendsto.comp hfun

/-- A continuous linear map out of a finite real Euclidean space sends a vector to the sum
of its coordinates times the images of the corresponding standard basis vectors. -/
theorem ContinuousLinearMap.apply_eq_sum_euclideanBasis {ι K : Type*}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (A : EuclideanSpace ℝ ι →L[ℝ] K) (v : EuclideanSpace ℝ ι) :
    A v = ∑ j : ι, v j • A (EuclideanSpace.single j 1) := by
  have hv : (∑ j : ι, v j • EuclideanSpace.single j 1) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun ι ℝ).sum_repr v
  calc
    A v = A (∑ j : ι, v j • EuclideanSpace.single j 1) := congrArg A hv.symm
    _ = ∑ j : ι, v j • A (EuclideanSpace.single j 1) := by
      simp only [map_sum, ContinuousLinearMap.map_smul]

/-- A function into finite-dimensional real Euclidean space has a limit along
a filter exactly when each coordinate function has a real limit along that filter. -/
theorem EuclideanSpace.exists_tendsto_iff_coordinates {ι : Type*} {n : ℕ}
    {F : Filter ι} (x : ι → EuclideanSpace ℝ (Fin n)) :
    (∃ l, Filter.Tendsto x F (nhds l)) ↔
      ∀ k : Fin n, ∃ r : ℝ, Filter.Tendsto (fun i => x i k) F (nhds r) := by
  classical
  let hHomeo :=
    PiLp.homeomorph (p := (2 : ENNReal)) (β := fun _ : Fin n => ℝ)
  have hlim (l : EuclideanSpace ℝ (Fin n)) :
      Filter.Tendsto x F (nhds l) ↔
        ∀ k : Fin n, Filter.Tendsto (fun i => x i k) F (nhds (l k)) := by
    constructor
    · intro hx
      have hxfun :
          Filter.Tendsto (fun i => hHomeo (x i)) F (nhds (hHomeo l)) :=
        hHomeo.continuous.continuousAt.tendsto.comp hx
      have hcoord := tendsto_pi_nhds.mp hxfun
      intro k
      simpa [hHomeo] using! hcoord k
    · intro hcoord
      have hxfun :
          Filter.Tendsto (fun i => hHomeo (x i)) F (nhds (hHomeo l)) :=
        tendsto_pi_nhds.mpr (by
          intro k
          simpa [hHomeo] using! hcoord k)
      have hx := hHomeo.symm.continuous.continuousAt.tendsto.comp hxfun
      simpa [hHomeo] using! hx
  constructor
  · rintro ⟨l, hl⟩ k
    exact ⟨l k, (hlim l).mp hl k⟩
  · intro hx
    choose r hr using hx
    let l : EuclideanSpace ℝ (Fin n) :=
      (WithLp.equiv (2 : ENNReal) (Fin n → ℝ)).symm r
    refine ⟨l, (hlim l).mpr ?_⟩
    intro k
    simpa [l] using hr k

/-- The inverse coordinate map for a real basis indexed by `Fin n` sends a Euclidean
coordinate vector to the sum of its coordinates times the corresponding basis vectors. -/
public theorem Module.Basis.equivFun_symm_apply_euclideanSpace {E : Type*} [AddCommGroup E]
    [Module ℝ E] {n : ℕ} (B : Basis (Fin n) ℝ E) (x : EuclideanSpace ℝ (Fin n)) :
    B.equivFun.symm (EuclideanSpace.equiv (Fin n) ℝ x) = ∑ i : Fin n, x i • B i := by
  simpa only [EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using
    B.equivFun_symm_apply (EuclideanSpace.equiv (Fin n) ℝ x)

/-- For a real basis indexed by `Fin n`, the `i`th Euclidean dual-basis coordinate
of a covector `s` is its evaluation on the basis vector `B i`. -/
public theorem Module.Basis.dualBasis_equivFun_apply_euclideanSpace {E : Type*} [AddCommGroup E]
    [Module ℝ E] {n : ℕ} (B : Basis (Fin n) ℝ E) (s : Dual ℝ E) (i : Fin n) :
    ((EuclideanSpace.equiv (Fin n) ℝ).symm (B.dualBasis.equivFun s)) i = s (B i) := by
  change B.dualBasis.equivFun s i = s (B i)
  exact B.dualBasis_equivFun s i

/-- For a real basis indexed by `Fin n`, the module duality pairing is the
Euclidean inner product of the dual-basis and primal-basis coordinate vectors. -/
public theorem Module.dualPairing_eq_basis_inner {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (B : Basis (Fin n) ℝ E) (s : Dual ℝ E) (x : E) :
    s x =
      inner ℝ ((EuclideanSpace.equiv (Fin n) ℝ).symm (B.dualBasis.equivFun s))
        ((EuclideanSpace.equiv (Fin n) ℝ).symm (B.equivFun x)) := by
  have hdual : (fun i : Fin n ↦ s (B i)) = B.dualBasis.equivFun s := by
    ext i
    rw [Basis.dualBasis_equivFun]
  calc
    s x = (fun i : Fin n ↦ s (B i)) ⬝ᵥ B.equivFun x :=
      Module.dualPairing_eq_basis_dotProduct B s x
    _ = B.dualBasis.equivFun s ⬝ᵥ B.equivFun x := by
      rw [hdual]
    _ = inner ℝ ((EuclideanSpace.equiv (Fin n) ℝ).symm (B.dualBasis.equivFun s))
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (B.equivFun x)) := by
      have hinner :
          ∀ u v : EuclideanSpace ℝ (Fin n), inner ℝ u v = u ⬝ᵥ v := fun u v ↦ by
            simpa [dotProduct_comm] using (EuclideanSpace.inner_eq_star_dotProduct u v)
      rw [hinner]
      simp [EuclideanSpace.equiv]

/-- The finite-dimensional real Cauchy--Schwarz inequality for coordinate vectors. -/
lemma cauchySchwarz_fin (n : ℕ) (x y : Fin n → ℝ) :
    (∑ k : Fin n, x k * y k) ^ 2 ≤
      (∑ k : Fin n, (x k) ^ 2) * (∑ k : Fin n, (y k) ^ 2) := by
  classical
  set u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  set v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  have hcs := real_inner_mul_inner_self_le (x := u) (y := v)
  have hinner :
      inner (𝕜 := ℝ) u v = ∑ k : Fin n, x k * y k := by
    simpa [u, v, dotProduct, mul_comm] using
      (EuclideanSpace.inner_toLp_toLp (𝕜 := ℝ) (ι := Fin n) x y)
  have hnormx :
      ‖u‖ ^ 2 = ∑ k : Fin n, (x k) ^ 2 := by
    simpa [u, Real.norm_eq_abs] using
      (EuclideanSpace.norm_sq_eq (𝕜 := ℝ) (n := Fin n) u)
  have hnormy :
      ‖v‖ ^ 2 = ∑ k : Fin n, (y k) ^ 2 := by
    simpa [v, Real.norm_eq_abs] using
      (EuclideanSpace.norm_sq_eq (𝕜 := ℝ) (n := Fin n) v)
  have hcs' :
      (∑ k : Fin n, x k * y k) * (∑ k : Fin n, x k * y k) ≤
        (∑ k : Fin n, (x k) ^ 2) * (∑ k : Fin n, (y k) ^ 2) := by
    simpa [hinner, hnormx, hnormy] using hcs
  simpa [pow_two] using hcs'

/-- The coordinate formula for Euclidean distance on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclideanStandardDist (n : ℕ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (∑ k : Fin n, (x k - y k) ^ 2)

/-- The coordinate Euclidean distance equals the metric distance. -/
lemma euclideanStandardDist_eq_dist (n : ℕ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    euclideanStandardDist n x y = dist x y := by
  classical
  have hnorm :
      ‖x - y‖ ^ 2 = ∑ k : Fin n, (x k - y k) ^ 2 := by
    simpa [Real.norm_eq_abs] using
      (EuclideanSpace.norm_sq_eq (𝕜 := ℝ) (n := Fin n) (x - y))
  calc
    euclideanStandardDist n x y = Real.sqrt (∑ k : Fin n, (x k - y k) ^ 2) := rfl
    _ = Real.sqrt (‖x - y‖ ^ 2) := by simpa using congrArg Real.sqrt hnorm.symm
    _ = |‖x - y‖| := by simp
    _ = ‖x - y‖ := by simp [abs_of_nonneg (norm_nonneg _)]
    _ = dist x y := by simp [dist_eq_norm]

/-- The coordinate Euclidean distance satisfies the triangle inequality. -/
lemma euclideanStandardDist_triangle (n : ℕ)
    (x y z : EuclideanSpace ℝ (Fin n)) :
    euclideanStandardDist n x z ≤
      euclideanStandardDist n x y + euclideanStandardDist n y z := by
  simpa [euclideanStandardDist_eq_dist] using (dist_triangle x y z)


open WithLp (toLp ofLp)
open InnerProductSpace (toDualMap)

/-- The linear equivalence sending a real Euclidean vector to the continuous functional
on coordinate space given by its dot product. -/
noncomputable def EuclideanSpace.coordinateDual :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] StrongDual ℝ (Fin n → ℝ) :=
  (WithLp.linearEquiv (p := (2 : ENNReal)) (K := ℝ) (V := Fin n → ℝ)).trans
    ((dotProductEquiv ℝ (Fin n)).trans LinearMap.toContinuousLinearMap)

/-- Evaluating the coordinate dual of a Euclidean vector on a coordinate vector agrees with
evaluating its Riesz functional on the corresponding Euclidean vector. -/
lemma EuclideanSpace.coordinateDual_apply
    (z : (EuclideanSpace ℝ (Fin n))) (y : Fin n → ℝ) :
    EuclideanSpace.coordinateDual z y =
      (toDualMap ℝ (EuclideanSpace ℝ (Fin n)) z) (toLp 2 y) := by
  -- Both sides are the same dot-product pairing after rewriting the Euclidean inner product.
  simpa [EuclideanSpace.coordinateDual, dotProductEquiv, InnerProductSpace.toDualMap_apply_apply, dotProduct, mul_comm] using!
    (EuclideanSpace.inner_toLp_toLp (ofLp z) y)

/-- The coordinate dual of `toLp 2 coeff` is the continuous dot-product functional of `coeff`. -/
lemma EuclideanSpace.coordinateDual_toLp
    (coeff : Fin n → ℝ) :
    EuclideanSpace.coordinateDual (toLp 2 coeff) =
      ((dotProductEquiv ℝ (Fin n)).trans LinearMap.toContinuousLinearMap) coeff := by
  -- `ofLp` is the inverse of `toLp 2` on the coordinate model.
  simp [EuclideanSpace.coordinateDual]

/-- For arbitrary real coefficients, the transpose matrix action is the Euclidean vector
of the weighted sum of the matrix rows. -/
lemma Matrix.transpose_apply_weights
    {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (coeff : Fin m → ℝ) :
    A.transpose.toEuclideanLin (toLp 2 coeff) = toLp 2 (∑ i : Fin m, coeff i • A i) := by
  -- Convert the transpose action to row-vector multiplication and then to the explicit sum.
  calc
    A.transpose.toEuclideanLin (toLp 2 coeff)
        = toLp 2 ((Matrix.toLin' A.transpose) coeff) := by
            exact Matrix.toLpLin_toLp 2 2 A.transpose coeff
    _ = toLp 2 (coeff ᵥ* A) := by
      simp [Matrix.mulVec_transpose]
    _ = toLp 2 (∑ i : Fin m, coeff i • A i) := by
      rw [Matrix.vecMul_eq_sum]

/-- The Euclidean unit ball on real coordinates is cut out by the bound on
the square root of the self-dot product. -/
@[expose] def piEuclideanUnitBall (n : ℕ) : Set (Fin n → ℝ) :=
  {x | Real.sqrt (dotProduct x x) ≤ (1 : ℝ)}

/-- Every vector can be written as its Euclidean norm times a unit-ball vector. -/
lemma exists_unitBall_smul_eq {n : ℕ} (x : Fin n → ℝ) :
    ∃ y ∈ piEuclideanUnitBall n, x = Real.sqrt (dotProduct x x) • y := by
  by_cases hx : x = 0
  · refine ⟨0, ?_, ?_⟩
    · simp [piEuclideanUnitBall]
    · simp [hx]
  · set r : ℝ := Real.sqrt (dotProduct x x)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hrne : r ≠ 0 := by
      intro hr0'
      have hzero : dotProduct x x = 0 := by
        have hsqrt : Real.sqrt (dotProduct x x) = 0 := by simpa [r] using hr0'
        have hnonneg : 0 ≤ dotProduct x x := dotProduct_self_nonneg (v := x)
        exact (Real.sqrt_eq_zero hnonneg).1 hsqrt
      exact hx ((dotProduct_self_eq_zero (v := x)).1 hzero)
    refine ⟨(r⁻¹) • x, ?_, ?_⟩
    · have hdot :
          dotProduct ((r⁻¹) • x) ((r⁻¹) • x) =
            (r⁻¹) * (r⁻¹) * dotProduct x x := by
        simp [dotProduct_smul, smul_eq_mul, mul_comm, mul_left_comm]
      have hrr : r * r = dotProduct x x := by
        have hrr := Real.mul_self_sqrt (dotProduct_self_nonneg (v := x))
        simpa [r] using hrr
      have hdot' : dotProduct ((r⁻¹) • x) ((r⁻¹) • x) ≤ (1 : ℝ) := by
        have : (r⁻¹) * (r⁻¹) * dotProduct x x = (1 : ℝ) := by
          calc
            (r⁻¹) * (r⁻¹) * dotProduct x x
                = (r⁻¹) * (r⁻¹) * (r * r) := by simp [hrr]
            _ = (1 : ℝ) := by
              field_simp [hrne]
        simp [hdot, this]
      have hsqrt :
          Real.sqrt (dotProduct ((r⁻¹) • x) ((r⁻¹) • x)) ≤ (1 : ℝ) := by
        refine (Real.sqrt_le_iff).2 ?_
        refine ⟨by norm_num, ?_⟩
        simpa using hdot'
      simpa [piEuclideanUnitBall] using hsqrt
    · simp [r, smul_smul, hrne]

/-- The Euclidean unit ball is absorbing. -/
lemma piEuclideanUnitBall_absorbing {n : ℕ} :
    ∀ x : Fin n → ℝ, ∃ r : ℝ, 0 ≤ r ∧ ∃ y ∈ piEuclideanUnitBall n, x = r • y := by
  intro x
  rcases exists_unitBall_smul_eq (n := n) x with ⟨y, hyB, hxy⟩
  refine ⟨Real.sqrt (dotProduct x x), Real.sqrt_nonneg _, y, hyB, hxy⟩

/-- The coordinate equivalence unwraps the L² product of Euclidean space and
the real line to a pair of raw coordinates and a real number. -/
@[expose] noncomputable def eH_transport_to_H2 (n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] ((Fin n → ℝ) × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).trans
    (ContinuousLinearEquiv.prodCongr (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ))
      (ContinuousLinearEquiv.refl ℝ ℝ))

/-- The coordinate equivalence unwraps the Euclidean factor and preserves the real factor. -/
theorem eH_transport_to_H2_apply {n : ℕ}
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    eH_transport_to_H2 n p = (WithLp.ofLp (WithLp.ofLp p).1, (WithLp.ofLp p).2) := rfl

/-- The inverse coordinate equivalence wraps the Euclidean coordinates and then the pair. -/
lemma eH_transport_to_H2_symm_apply {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    let eH := eH_transport_to_H2 n
    eH.symm (x, r) = WithLp.toLp 2 (WithLp.toLp 2 x, r) := by
  simp [eH_transport_to_H2, ContinuousLinearEquiv.symm_trans_apply,
    ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_apply,
    PiLp.coe_symm_continuousLinearEquiv, WithLp.prodContinuousLinearEquiv_symm_apply]

/-- After coordinate transport, reflecting the Euclidean factor negates the dot product
while leaving the product of the real coordinates unchanged. -/
lemma inner_eH_symm_signflip {n : ℕ} (x xStar : Fin n → ℝ) (r μ : ℝ) :
    inner (𝕜 := ℝ) ((eH_transport_to_H2 n).symm (x, r))
        ((fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) =>
          WithLp.toLp 2 (- (WithLp.ofLp p).1, (WithLp.ofLp p).2))
          ((eH_transport_to_H2 n).symm (xStar, μ))) =
      - dotProduct x xStar + r * μ := by
  classical
  let H₂ := WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)
  let σ₂ : H₂ → H₂ := fun p => WithLp.toLp 2 (- (WithLp.ofLp p).1, (WithLp.ofLp p).2)
  have hx : (eH_transport_to_H2 n).symm (x, r) =
      WithLp.toLp 2 (WithLp.toLp 2 x, r) := by
    simpa using (eH_transport_to_H2_symm_apply (n := n) (x := x) (r := r))
  have hxStar : (eH_transport_to_H2 n).symm (xStar, μ) =
      WithLp.toLp 2 (WithLp.toLp 2 xStar, μ) := by
    simpa using (eH_transport_to_H2_symm_apply (n := n) (x := xStar) (r := μ))
  have hdot :
      inner (𝕜 := ℝ) (WithLp.toLp 2 x) (WithLp.toLp 2 xStar) = dotProduct x xStar := by
    simpa using (EuclideanSpace.inner_toEuclidean_eq_dotProduct x xStar)
  simp [hx, hxStar, WithLp.prod_inner_apply, inner_neg_right, hdot, add_comm, mul_comm]
