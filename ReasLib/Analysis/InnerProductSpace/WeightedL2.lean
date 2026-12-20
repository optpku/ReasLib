/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import ReasLib.Analysis.InnerProductSpace.Orthogonal
import ReasLib.Analysis.Real.FiniteSum
import Mathlib.Tactic.Ring

/-!
# Weighted square-summable coordinates

A space presented by real coefficients with a strictly positive weight embeds
in ordinary ℓ² by multiplying each coefficient by the square root of its weight.
The pullback inner product is the weighted series, definitionally. An inverse
coefficient construction upgrades this embedding to a linear isometry equivalence.
-/

@[expose] public section

noncomputable section

open scoped ENNReal InnerProductSpace lp

variable {ι : Type*} {w u v : ι → ℝ}

theorem memℓp_two_sqrt_mul_iff (hw : ∀ i, 0 ≤ w i) :
    Memℓp (fun i => Real.sqrt (w i) * u i) 2 ↔ Summable (fun i => w i * u i ^ 2) := by
  have h : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  constructor
  · intro hu
    simpa only [h, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hw _)]
      using hu.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  · intro hu
    apply memℓp_gen
    simpa only [h, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hw _)] using hu

namespace Summable

theorem weighted_mul_of_sq (hw : ∀ i, 0 ≤ w i)
    (hu : Summable fun i => w i * u i ^ 2) (hv : Summable fun i => w i * v i ^ 2) :
    Summable fun i => w i * (u i * v i) := by
  let x : ℓ²(ι, ℝ) := ⟨_, (memℓp_two_sqrt_mul_iff hw).mpr hu⟩
  let y : ℓ²(ι, ℝ) := ⟨_, (memℓp_two_sqrt_mul_iff hw).mpr hv⟩
  refine (lp.summable_inner (𝕜 := ℝ) x y).congr fun i => ?_
  change inner ℝ (Real.sqrt (w i) * u i) (Real.sqrt (w i) * v i) = _
  rw [Real.inner_apply, mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw _)]

theorem weighted_add_sq (hw : ∀ i, 0 ≤ w i)
    (hu : Summable fun i => w i * u i ^ 2) (hv : Summable fun i => w i * v i ^ 2) :
    Summable fun i => w i * (u i + v i) ^ 2 := by
  refine (hu.add (((weighted_mul_of_sq hw hu hv).mul_left 2).add hv)).congr fun i => ?_
  ring

theorem weighted_sub_sq (hw : ∀ i, 0 ≤ w i)
    (hu : Summable fun i => w i * u i ^ 2) (hv : Summable fun i => w i * v i ^ 2) :
    Summable fun i => w i * (u i - v i) ^ 2 := by
  simpa only [sub_eq_add_neg] using weighted_add_sq (v := fun i => -v i) hw hu
    (by simpa only [neg_sq] using hv)

theorem weighted_const_mul_sq (c : ℝ) (hu : Summable fun i => w i * u i ^ 2) :
    Summable fun i => w i * (c * u i) ^ 2 :=
  (hu.mul_left (c ^ 2)).congr fun _ => by ring

end Summable

theorem lp.summable_weighted_inv_sqrt_mul_sq (x : ℓ²(ι, ℝ)) (hw : ∀ i, 0 < w i) :
    Summable (fun i => w i * ((Real.sqrt (w i))⁻¹ * x i) ^ 2) := by
  apply (memℓp_two_sqrt_mul_iff fun i => (hw i).le).mp
  simpa only [mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (hw _)).ne'] using lp.memℓp x

/-- A faithful linear coordinate system with finite weighted second moments. -/
structure WeightedL2Coordinates (X ι : Type*) [AddCommGroup X] [Module ℝ X] where
  weight : ι → ℝ
  pos : ∀ i, 0 < weight i
  coeff : X →ₗ[ℝ] (ι → ℝ)
  injective : Function.Injective coeff
  summable : ∀ x, Summable fun i => weight i * coeff x i ^ 2

namespace WeightedL2Coordinates

section Linear

variable {X : Type*} [AddCommGroup X] [Module ℝ X] (A : WeightedL2Coordinates X ι)

theorem nonneg (i : ι) : 0 ≤ A.weight i := (A.pos i).le

/-- Rescaling into ℓ² works before a norm is installed on the domain. -/
def rescale : X →ₗ[ℝ] ℓ²(ι, ℝ) where
  toFun x := ⟨_, (memℓp_two_sqrt_mul_iff A.nonneg).mpr (A.summable x)⟩
  map_add' x y := by
    apply lp.ext
    funext i
    change Real.sqrt _ * A.coeff (x + y) i = Real.sqrt _ * A.coeff x i + Real.sqrt _ * A.coeff y i
    rw [map_add, Pi.add_apply, mul_add]
  map_smul' c x := by
    apply lp.ext
    funext i
    change Real.sqrt _ * A.coeff (c • x) i = c * (Real.sqrt _ * A.coeff x i)
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]

@[simp] theorem rescale_apply (x : X) (i : ι) :
    A.rescale x i = Real.sqrt (A.weight i) * A.coeff x i := rfl

theorem rescale_injective : Function.Injective A.rescale := by
  intro x y h
  refine A.injective (funext fun i => mul_left_cancel₀ (Real.sqrt_pos.mpr (A.pos i)).ne' ?_)
  simpa only [rescale_apply] using congrArg (fun f : ℓ²(ι, ℝ) => f i) h

/-- The product of two square roots supplies the weight for the pairing between
two differently weighted coordinate spaces. -/
theorem hasSum_cross {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (B : WeightedL2Coordinates Y ι)
    (hw : ∀ i, w i = Real.sqrt (A.weight i) * Real.sqrt (B.weight i)) (x : X) (y : Y) :
    HasSum (fun i => w i * (A.coeff x i * B.coeff y i)) ⟪A.rescale x, B.rescale y⟫_ℝ := by
  rw [lp.inner_eq_tsum]
  refine (lp.summable_inner (𝕜 := ℝ) (A.rescale x) (B.rescale y)).hasSum.congr_fun fun i => ?_
  rw [rescale_apply, rescale_apply, Real.inner_apply, hw, mul_mul_mul_comm]

theorem inner_rescale (x y : X) :
    ⟪A.rescale x, A.rescale y⟫_ℝ = ∑' i, A.weight i * (A.coeff x i * A.coeff y i) :=
  (A.hasSum_cross A (w := A.weight)
    (fun i => (Real.mul_self_sqrt (A.nonneg i)).symm) x y).tsum_eq.symm

theorem norm_rescale_sq (x : X) :
    ‖A.rescale x‖ ^ 2 = ∑' i, A.weight i * A.coeff x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_rescale]
  simp only [sq]

/-- Use the weighted series itself for the inner product, with the axioms
inherited from ℓ². -/
abbrev innerCore : InnerProductSpace.Core ℝ X where
  inner x y := ∑' i, A.weight i * (A.coeff x i * A.coeff y i)
  conj_inner_symm x y := by simp only [← A.inner_rescale, inner_conj_symm]
  re_inner_nonneg x := by simp only [← A.inner_rescale]; exact inner_self_nonneg
  add_left x y z := by
    simp only [← A.inner_rescale]
    rw [map_add, inner_add_left]
  smul_left x y c := by
    simp only [← A.inner_rescale]
    rw [map_smul, inner_smul_left]
  definite x h := by
    rw [← A.inner_rescale, inner_self_eq_zero] at h
    exact A.rescale_injective (h.trans (map_zero A.rescale).symm)

end Linear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (A : WeightedL2Coordinates X ι)

/-- A coefficient constructor provides the inverse without any choice of preimages. -/
def rescaleEquiv (hnorm : ∀ x, ‖x‖ ^ 2 = ∑' i, A.weight i * A.coeff x i ^ 2)
    (inv : ℓ²(ι, ℝ) → X)
    (hinv : ∀ y i, A.coeff (inv y) i = (Real.sqrt (A.weight i))⁻¹ * y i) :
    X ≃ₗᵢ[ℝ] ℓ²(ι, ℝ) where
  toFun := A.rescale
  invFun := inv
  map_add' := map_add A.rescale
  map_smul' := map_smul A.rescale
  left_inv x := A.injective (funext fun i => by
    rw [hinv, rescale_apply, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (A.pos i)).ne'])
  right_inv y := lp.ext (funext fun i => by
    rw [rescale_apply, hinv, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (A.pos i)).ne'])
  norm_map' x := by
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((A.norm_rescale_sq x).trans (hnorm x).symm)

end WeightedL2Coordinates

namespace WeightedL2Coordinates

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : WeightedL2Coordinates X ι)
    (hnorm : ∀ x, ‖x‖ ^ 2 = ∑' i, A.weight i * A.coeff x i ^ 2)

include hnorm

theorem hasSum_sq (x : X) :
    HasSum (fun i => A.weight i * A.coeff x i ^ 2) (‖x‖ ^ 2) :=
  hnorm x ▸ (A.summable x).hasSum

theorem sum_sq_le (x : X) (s : Finset ι) :
    ∑ i ∈ s, A.weight i * A.coeff x i ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [hnorm]
  exact (A.summable x).sum_le_tsum s fun i _ => mul_nonneg (A.nonneg i) (sq_nonneg _)

/-- A summable second weight converts the Hilbert norm into an absolute
coefficient estimate at the geometric mean of the two weights. -/
theorem weighted_abs_summable_and_le {q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hs : Summable q)
    (hw : ∀ i, w i = Real.sqrt (A.weight i) * Real.sqrt (q i)) (x : X) :
    Summable (fun i => |A.coeff x i| * w i) ∧
      ∑' i, |A.coeff x i| * w i ≤ Real.sqrt (∑' i, q i) * ‖x‖ := by
  have hn (i : ι) : 0 ≤ |A.coeff x i| * w i :=
    mul_nonneg (abs_nonneg _) ((hw i).symm ▸ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hb (s : Finset ι) : ∑ i ∈ s, |A.coeff x i| * w i ≤ Real.sqrt (∑' i, q i) * ‖x‖ := by
    have h := Real.abs_sum_weighted_mul_le s (fun i => |A.coeff x i|) (fun _ => 1)
      (fun i _ => A.nonneg i) (fun i _ => hq i) (fun i _ => hw i)
    simp only [mul_one, sq_abs, one_pow] at h
    rw [mul_comm _ ‖x‖]
    refine le_trans ?_ ((le_abs_self _).trans (h.trans (mul_le_mul
      (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, A.sum_sq_le hnorm x s⟩)
      (Real.sqrt_le_sqrt (hs.sum_le_tsum s (fun i _ => hq i)))
      (Real.sqrt_nonneg _) (norm_nonneg _))))
    exact le_of_eq (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have H := summable_of_sum_le hn hb
  exact ⟨H, le_of_tendsto H.hasSum (Filter.Eventually.of_forall hb)⟩

theorem sum_abs_cross_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : WeightedL2Coordinates Y ι)
    (hnorm' : ∀ y, ‖y‖ ^ 2 = ∑' i, B.weight i * B.coeff y i ^ 2)
    (hw : ∀ i, w i = Real.sqrt (A.weight i) * Real.sqrt (B.weight i))
    (x : X) (y : Y) (s : Finset ι) :
    ∑ i ∈ s, |w i * (A.coeff x i * B.coeff y i)| ≤ ‖x‖ * ‖y‖ := by
  have h := Real.abs_sum_weighted_mul_le s (fun i => |A.coeff x i|) (fun i => |B.coeff y i|)
    (fun i _ => A.nonneg i) (fun i _ => B.nonneg i) (fun i _ => hw i)
  simp only [sq_abs] at h
  have hpos (i : ι) : 0 ≤ w i := hw i ▸ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  simp_rw [abs_mul, abs_of_nonneg (hpos _)]
  exact (le_abs_self _).trans (h.trans (mul_le_mul
    (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, A.sum_sq_le hnorm x s⟩)
    (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, B.sum_sq_le hnorm' y s⟩)
    (Real.sqrt_nonneg _) (norm_nonneg _)))

theorem weighted_sq_le_norm_sq (x : X) (i : ι) :
    A.weight i * A.coeff x i ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [hnorm]
  exact (A.summable x).le_tsum i fun j _ => mul_nonneg (A.nonneg j) (sq_nonneg _)

theorem abs_coeff_le (x : X) (i : ι) :
    |A.coeff x i| ≤ (Real.sqrt (A.weight i))⁻¹ * ‖x‖ := by
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr (A.pos i))]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg x)).mp
  rw [mul_pow, Real.sq_sqrt (A.nonneg i), sq_abs]
  exact A.weighted_sq_le_norm_sq hnorm x i

/-- Continuous evaluation of a single, unscaled coefficient. -/
def evalCLM (i : ι) : X →L[ℝ] ℝ :=
  ((LinearMap.proj i).comp A.coeff).mkContinuous (Real.sqrt (A.weight i))⁻¹
    (fun x => (Real.norm_eq_abs _).trans_le (A.abs_coeff_le hnorm x i))

@[simp] theorem evalCLM_apply (i : ι) (x : X) : A.evalCLM hnorm i x = A.coeff x i := rfl

theorem norm_evalCLM_le (i : ι) : ‖A.evalCLM hnorm i‖ ≤ (Real.sqrt (A.weight i))⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

end WeightedL2Coordinates

namespace WeightedL2Coordinates

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (A : WeightedL2Coordinates X ι)
    (hnorm : ∀ x, ‖x‖ ^ 2 = ∑' i, A.weight i * A.coeff x i ^ 2)

include hnorm

theorem inner_eq_tsum (x y : X) :
    ⟪x, y⟫_ℝ = ∑' i, A.weight i * (A.coeff x i * A.coeff y i) := by
  let L : X →ₗᵢ[ℝ] ℓ²(ι, ℝ) :=
    ⟨A.rescale, fun u => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((A.norm_rescale_sq u).trans (hnorm u).symm)⟩
  exact (L.inner_map_map x y).symm.trans (A.inner_rescale x y)

theorem inner_single_left [DecidableEq ι] {x : X} (i : ι) (hx : ∀ j, A.coeff x j = if j = i then 1 else 0)
    (y : X) : ⟪x, y⟫_ℝ = A.weight i * A.coeff y i := by
  rw [A.inner_eq_tsum hnorm, tsum_eq_single i, hx, ite_eq_left rfl, one_mul]
  intro j hj
  rw [hx, ite_eq_right hj, zero_mul, mul_zero]

theorem norm_single [DecidableEq ι] {x : X} (i : ι) (hx : ∀ j, A.coeff x j = if j = i then 1 else 0) :
    ‖x‖ = Real.sqrt (A.weight i) := by
  rw [← Real.sqrt_sq (norm_nonneg x), ← real_inner_self_eq_norm_sq,
    A.inner_single_left hnorm i hx, hx, ite_eq_left rfl, mul_one]

end WeightedL2Coordinates

namespace WeightedL2Coordinates

section FiniteSupport

variable {X : Type*} [AddCommGroup X] [Module ℝ X] (A : WeightedL2Coordinates X ι)

/-- Vectors with only finitely many nonzero coordinates. -/
def finiteSupport : Submodule ℝ X where
  carrier := {x | (Function.support (A.coeff x)).Finite}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (Function.support (A.coeff (x + y))).Finite
    rw [map_add]
    exact (Set.Finite.union hx hy).subset (Function.support_add _ _)
  smul_mem' c x hx := by
    change (Function.support (A.coeff (c • x))).Finite
    rw [map_smul]
    exact Set.Finite.subset hx (Function.support_const_smul_subset _ _)

variable [DecidableEq ι] {b : ι → X}
    (hb : ∀ i j, A.coeff (b i) j = if j = i then 1 else 0)

include hb

theorem rescale_smul_single (c : ℝ) (i : ι) :
    A.rescale (c • b i) = lp.single 2 i (Real.sqrt (A.weight i) * c) := by
  apply lp.ext
  funext j
  rw [rescale_apply, map_smul, Pi.smul_apply, smul_eq_mul, hb, lp.single_apply]
  split_ifs with h
  · subst j
    rw [mul_one, Pi.single_eq_same]
  · rw [mul_zero, mul_zero, Pi.single_eq_of_ne h]

theorem eq_sum_of_finiteSupport (x : X) (hx : (Function.support (A.coeff x)).Finite) :
    x = ∑ i ∈ hx.toFinset, A.coeff x i • b i := by
  apply A.injective
  funext j
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · rw [map_smul, Pi.smul_apply, hb, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro i _ hij
    rw [map_smul, Pi.smul_apply, hb, ite_eq_right (Ne.symm hij), smul_zero]
  · intro hj
    have h : A.coeff x j = 0 := not_ne_iff.mp fun h => hj (hx.mem_toFinset.mpr h)
    rw [h, zero_smul, map_zero, Pi.zero_apply]

theorem finiteSupport_eq_span :
    A.finiteSupport = Submodule.span ℝ (Set.range b) := by
  apply le_antisymm
  · intro x hx
    rw [A.eq_sum_of_finiteSupport hb x hx]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine (Set.finite_singleton i).subset ?_
    intro j hj
    exact by simpa [Function.mem_support, hb] using hj

end FiniteSupport

section Expansion

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (A : WeightedL2Coordinates X ι)
    (hnorm : ∀ x, ‖x‖ ^ 2 = ∑' i, A.weight i * A.coeff x i ^ 2)
    [DecidableEq ι] {b : ι → X}
    (hb : ∀ i j, A.coeff (b i) j = if j = i then 1 else 0)

include hnorm hb

theorem pairwise_inner_eq_zero :
    Pairwise fun i j => ⟪b i, b j⟫_ℝ = 0 := by
  intro i j hij
  rw [A.inner_single_left hnorm i (hb i), hb, ite_eq_right hij, mul_zero]

variable [CompleteSpace X]

theorem summable_smul_iff (c : ι → ℝ) :
    Summable (fun i => c i • b i) ↔ Summable (fun i => A.weight i * c i ^ 2) := by
  have ho : Pairwise fun i j => ⟪c i • b i, c j • b j⟫_ℝ = 0 := by
    intro i j hij
    rw [real_inner_smul_left, real_inner_smul_right,
      A.pairwise_inner_eq_zero hnorm hb hij, mul_zero, mul_zero]
  rw [ho.summable_iff_norm_sq]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, A.norm_single hnorm _ (hb _),
    Real.sq_sqrt (A.nonneg _), mul_comm (A.weight _)]

theorem hasSum_smul (x : X) : HasSum (fun i => A.coeff x i • b i) x := by
  have hs := (A.summable_smul_iff hnorm hb _).mpr (A.summable x)
  suffices (∑' i, A.coeff x i • b i) = x from by simpa only [this] using hs.hasSum
  refine A.injective (funext fun i => ?_)
  change A.evalCLM hnorm i (∑' j, A.coeff x j • b j) = _
  rw [ContinuousLinearMap.map_tsum _ hs, tsum_eq_single i, map_smul, evalCLM_apply,
    hb, ite_eq_left rfl, smul_eq_mul, mul_one]
  intro j hj
  rw [map_smul, evalCLM_apply, hb, ite_eq_right (Ne.symm hj), smul_zero]

theorem dense_span : Dense (Submodule.span ℝ (Set.range b) : Set X) := by
  intro x
  refine mem_closure_of_tendsto (A.hasSum_smul hnorm hb x) (Filter.Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem dense_finiteSupport : Dense (A.finiteSupport : Set X) := by
  rw [A.finiteSupport_eq_span hb]
  exact A.dense_span hnorm hb

end Expansion

end WeightedL2Coordinates
