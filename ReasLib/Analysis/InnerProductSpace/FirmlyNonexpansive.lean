/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.MetricSpace.Lipschitz
public import ReasLib.Analysis.Normed.AveragedMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Firmly nonexpansive maps and operators

Firm nonexpansiveness on a subset of a real inner product space bounds
the squared norm of each output difference by its inner product with the
input difference. It is equivalent to firm nonexpansiveness of `Id - T`,
nonexpansiveness of `2T - Id`, and one-half averagedness. The module also
gives the averagedness constant for relaxed maps and a squared-distance
decrease at fixed points.

Orthogonal projections are firmly nonexpansive. Composing a firmly
nonexpansive map on either side with a linear contraction and its adjoint
preserves firm nonexpansiveness. For a bounded linear endomorphism `T` of
a real Hilbert space, equivalent tests include firm nonexpansiveness of
`T†`, the operator norm bound `‖2T - Id‖ ≤ 1`, and positivity of
`T + T† - 2 T†T`.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapters 4 and 5.
-/

@[expose] public section

universe u v

namespace SubtypeFirmness

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A map `T : D → H` is firmly nonexpansive on `D` when its displacement satisfies the standard
Hilbert-space firm nonexpansiveness inequality for every pair of points in `D`. -/
def FirmlyNonexpansiveOn (D : Set H) (T : D → H) : Prop :=
  ∀ x y : D, ‖T x - T y‖ ^ (2 : ℕ) ≤ inner ℝ ((x : H) - y) (T x - T y)

/-- Firm nonexpansiveness on `D` is equivalent to the squared norm of each output difference
being bounded by its inner product with the corresponding input difference. -/
theorem firmlyNonexpansiveOn_iff (D : Set H) (T : D → H) :
    FirmlyNonexpansiveOn D T ↔
      ∀ x y : D, ‖T x - T y‖ ^ (2 : ℕ) ≤ inner ℝ ((x : H) - y) (T x - T y) := by
  rfl

open scoped InnerProductSpace in
/-- A firmly nonexpansive map on a subset of a real inner product space is monotone:
the inner product of the input and output differences is nonnegative. -/
theorem FirmlyNonexpansiveOn.monotone {D : Set H} {T : D → H}
    (hT : FirmlyNonexpansiveOn D T) (x y : D) :
    0 ≤ ⟪(x : H) - y, T x - T y⟫_ℝ := by
  exact le_trans (sq_nonneg ‖T x - T y‖) (hT x y)

/-- The restriction of a self-map to the universal set is firmly nonexpansive if and only if
`‖T x - T y‖² ≤ ⟪T x - T y, x - y⟫` for all ambient points `x` and `y`. -/
theorem firmlyNonexpansiveOn_univ_iff_norm_sq_le_inner {T : H → H} :
    FirmlyNonexpansiveOn (Set.univ : Set H) (fun x : Set.univ ↦ T x) ↔
      ∀ x y : H, ‖T x - T y‖ ^ (2 : ℕ) ≤ inner ℝ (T x - T y) (x - y) := by
  rw [firmlyNonexpansiveOn_iff]
  constructor
  · intro h x y
    simpa [real_inner_comm] using h ⟨x, by simp⟩ ⟨y, by simp⟩
  · intro h x y
    simpa [real_inner_comm] using h (x : H) (y : H)

/-- A self-map is firmly nonexpansive when it is firmly nonexpansive on the whole space. -/
def FirmlyNonexpansive (T : H → H) : Prop :=
  FirmlyNonexpansiveOn (Set.univ : Set H) (fun x : Set.univ ↦ T x)

/-- Unfolding `FirmlyNonexpansive` recovers the whole-space restriction formulation. -/
@[simp] theorem firmlyNonexpansive_iff_firmlyNonexpansiveOn_univ {T : H → H} :
    FirmlyNonexpansive T ↔
      FirmlyNonexpansiveOn (Set.univ : Set H) (fun x : Set.univ ↦ T x) := by
  rfl

/-- On the whole space, firm nonexpansiveness is exactly the standard Hilbert-space inequality
`‖T x - T y‖² ≤ ⟪T x - T y, x - y⟫`. -/
theorem firmlyNonexpansive_iff_norm_sq_le_inner {T : H → H} :
    FirmlyNonexpansive T ↔
      ∀ x y : H, ‖T x - T y‖ ^ (2 : ℕ) ≤ inner ℝ (T x - T y) (x - y) := by
  exact firmlyNonexpansiveOn_univ_iff_norm_sq_le_inner

/-- Firmly nonexpansive self-maps of a real inner product space are `1`-Lipschitz. -/
theorem _root_.lipschitzWith_one_of_firmlyNonexpansive {T : H → H} (hT : FirmlyNonexpansive T) :
    LipschitzWith 1 T := by
  -- Use the firm inequality and Cauchy--Schwarz, then cancel the common norm factor.
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  by_cases hxy : T x = T y
  · simp [hxy]
  · have hfirm :
        ‖T x - T y‖ ^ 2 ≤ inner ℝ (T x - T y) (x - y) :=
      (firmlyNonexpansive_iff_norm_sq_le_inner.mp hT) x y
    have hmul :
        ‖T x - T y‖ * ‖T x - T y‖ ≤ ‖T x - T y‖ * ‖x - y‖ := by
      simpa [pow_two] using le_trans hfirm (real_inner_le_norm (T x - T y) (x - y))
    have hnorm_pos : 0 < ‖T x - T y‖ := by
      refine norm_pos_iff.mpr ?_
      exact sub_ne_zero.mpr hxy
    exact le_of_mul_le_mul_left hmul hnorm_pos

/-- The two-point energy inequality characterizes firm nonexpansiveness. -/
theorem firmlyNonexpansive_iff_norm_sq_add_residual_le {T : H → H} :
    FirmlyNonexpansive T ↔ ∀ x y : H,
      ‖T x - T y‖ ^ 2 + ‖(x - y) - (T x - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  rw [firmlyNonexpansive_iff_norm_sq_le_inner]
  refine forall_congr' fun x => forall_congr' fun y => ?_
  rw [norm_sub_sq_real (x - y), real_inner_comm (x - y)]
  constructor <;> intro h <;> linarith

/-- Firm nonexpansiveness lifts from component maps through any weighted
Parseval identity. The coordinates need not be onto. -/
theorem FirmlyNonexpansive.of_hasSum {ι : Type*} {K : Type v}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (p : ι → H →L[ℝ] K)
    (hs : ∀ x, HasSum (fun i => w i * ‖p i x‖ ^ 2) (‖x‖ ^ 2))
    {F : H → H} {A : ι → K → K} (hA : ∀ i, FirmlyNonexpansive (A i))
    (hF : ∀ x i, p i (F x) = A i (p i x)) :
    FirmlyNonexpansive F := by
  refine firmlyNonexpansive_iff_norm_sq_add_residual_le.mpr fun x y => ?_
  refine hasSum_le (fun i => ?_)
    ((hs (F x - F y)).add (hs ((x - y) - (F x - F y)))) (hs (x - y))
  simp only [map_sub, hF, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (firmlyNonexpansive_iff_norm_sq_add_residual_le.mp (hA i) _ _) (hw i)

theorem FirmlyNonexpansive.norm_le {F : H → H}
    (hF : FirmlyNonexpansive F) (h0 : F 0 = 0) (x : H) : ‖F x‖ ≤ ‖x‖ := by
  simpa only [h0, sub_zero, NNReal.coe_one, one_mul] using
    (lipschitzWith_one_of_firmlyNonexpansive hF).norm_sub_le x 0

/-- For a firmly nonexpansive map, the squared distance to a fixed point decreases by at least
the squared norm of the residual in one step. -/
theorem FirmlyNonexpansive.norm_sq_add_residual_le
    {T : H → H} (hT : FirmlyNonexpansive T) {x z : H} (hz : T z = z) :
    ‖T x - z‖ ^ 2 + ‖T x - x‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
  simpa only [hz, sub_sub_sub_cancel_right, norm_sub_rev (T x) x] using
    firmlyNonexpansive_iff_norm_sq_add_residual_le.mp hT x z

/-- The orthogonal projector onto a submodule admitting orthogonal projection in a real
inner product space is firmly nonexpansive. -/
theorem firmlyNonexpansive_starProjection (K : Submodule ℝ H) [K.HasOrthogonalProjection] :
    FirmlyNonexpansive K.starProjection := by
  rw [firmlyNonexpansive_iff_norm_sq_le_inner]
  intro x y
  rw [← map_sub]
  exact (K.re_inner_starProjection_eq_normSq (x - y)).ge

end

section

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- If a self-map `T` of a real Hilbert space `K` is firmly nonexpansive and
`L : H →L[ℝ] K` has operator norm at most one, then `L.adjoint ∘ T ∘ L` is firmly
nonexpansive on the real Hilbert space `H`. -/
theorem firmlyNonexpansive_adjoint_comp (T : K → K) (hT : FirmlyNonexpansive T)
    (L : H →L[ℝ] K) (hL : ‖L‖ ≤ 1) : FirmlyNonexpansive (L.adjoint ∘ T ∘ L) := by
  apply firmlyNonexpansive_iff_norm_sq_le_inner.mpr
  intro x y
  set z : K := T (L x) - T (L y)
  have hz : ‖L.adjoint z‖ ≤ ‖z‖ := by
    calc
      ‖L.adjoint z‖ ≤ ‖L.adjoint‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖L‖ * ‖z‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  change ‖L.adjoint (T (L x)) - L.adjoint (T (L y))‖ ^ (2 : ℕ) ≤
    inner ℝ (L.adjoint (T (L x)) - L.adjoint (T (L y))) (x - y)
  rw [← map_sub]
  change ‖L.adjoint z‖ ^ (2 : ℕ) ≤ inner ℝ (L.adjoint z) (x - y)
  calc
    ‖L.adjoint z‖ ^ (2 : ℕ) ≤ ‖z‖ ^ (2 : ℕ) := pow_le_pow_left₀ (norm_nonneg _) hz 2
    _ ≤ inner ℝ z (L x - L y) := firmlyNonexpansive_iff_norm_sq_le_inner.mp hT (L x) (L y)
    _ = inner ℝ (L.adjoint z) (x - y) := by
      rw [ContinuousLinearMap.adjoint_inner_left, map_sub]

end

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If a self-map `T` of a real Hilbert space is firmly nonexpansive, then composing it on
both sides with the orthogonal projection onto a closed subspace `V` gives a firmly
nonexpansive map on the whole space. -/
theorem firmlyNonexpansive_starProjection_comp (V : ClosedSubmodule ℝ H) {T : H → H}
    (hT : FirmlyNonexpansive T) :
    FirmlyNonexpansive (V.starProjection ∘ T ∘ V.starProjection) := by
  have hV : IsSelfAdjoint V.starProjection := isSelfAdjoint_starProjection (V : Submodule ℝ H)
  simpa only [hV.adjoint_eq] using
    firmlyNonexpansive_adjoint_comp T hT V.starProjection V.starProjection_norm_le

end

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The residual map `Id - T` associated to a partially defined operator. -/
def _root_.residualMap (D : Set H) (T : D → H) : D → H :=
  fun x ↦ (x : H) - T x

/-- The reflected map `2T - Id` associated to a partially defined operator. -/
def _root_.reflectedMap (D : Set H) (T : D → H) : D → H :=
  fun x ↦ (2 : ℝ) • T x - x

/-- A convex combination of `a` and `b` can be rewritten as
`b - α • (b - a)`. -/
private lemma segment_combination_eq_sub_smul (a b : H) (α : ℝ) :
    α • a + (1 - α) • b = b - α • (b - a) := by
  -- Rewrite the coefficient `(1 - α)` and then collect the additive terms.
  calc
    α • a + (1 - α) • b = α • a + (b - α • b) := by
      rw [sub_smul, one_smul]
    _ = b + (α • a - α • b) := by
      abel_nf
    _ = b - α • (b - a) := by
      rw [smul_sub]
      abel_nf

/-- The reflected norm gap equals four times the firm
inner-product defect. -/
private lemma reflection_norm_gap_eq_four_mul (a b : H) :
    ‖a‖ ^ 2 - ‖(2 : ℝ) • b - a‖ ^ 2 = 4 * (inner ℝ a b - ‖b‖ ^ 2) := by
  have htwo : (2 : ℝ) • b = b + b := by
    simpa using (two_smul ℝ b)
  rw [htwo]
  have hsub : ‖a‖ ^ 2 - ‖(b + b) - a‖ ^ 2 = 2 * inner ℝ (b + b) a - ‖b + b‖ ^ 2 := by
    -- First isolate the reflected norm term using the standard `‖u - v‖²` identity.
    nlinarith [norm_sub_sq_real (b + b) a]
  have hnorm : ‖b + b‖ ^ 2 = 4 * ‖b‖ ^ 2 := by
    -- Then expand the doubled point `b + b`.
    rw [norm_add_sq_real, real_inner_self_eq_norm_sq]
    ring
  -- Assemble the two expansions and commute the inner product once.
  rw [hsub, hnorm, inner_add_left, real_inner_comm b a]
  ring

/-- The difference of squares `‖x - α • y‖² - ‖x‖²` factors by `α`. -/
private lemma norm_sub_smul_defect_eq_factorized (x y : H) (α : ℝ) :
    ‖x - α • y‖ * ‖x - α • y‖ - ‖x‖ * ‖x‖ =
      α * (α * (‖y‖ * ‖y‖) - 2 * inner ℝ x y) := by
  -- Rewrite the norm defect using the standard real inner-product expansion.
  calc
    ‖x - α • y‖ * ‖x - α • y‖ - ‖x‖ * ‖x‖
        = (‖x‖ * ‖x‖ - 2 * inner ℝ x (α • y) + ‖α • y‖ * ‖α • y‖) - ‖x‖ * ‖x‖ := by
            rw [norm_sub_mul_self_real]
    _ = -2 * inner ℝ x (α • y) + ‖α • y‖ * ‖α • y‖ := by ring
    _ = -2 * (α * inner ℝ x y) + ‖α • y‖ * ‖α • y‖ := by
          rw [real_inner_smul_right]
    _ = -2 * (α * inner ℝ x y) + (|α| * ‖y‖) * (|α| * ‖y‖) := by
          rw [norm_smul, Real.norm_eq_abs]
    _ = -2 * (α * inner ℝ x y) + (α * α) * (‖y‖ * ‖y‖) := by
          rw [show (|α| * ‖y‖) * (|α| * ‖y‖) = (|α| * |α|) * (‖y‖ * ‖y‖) by ring,
            abs_mul_abs_self]
    _ = α * (α * (‖y‖ * ‖y‖) - 2 * inner ℝ x y) := by ring

/-- If `‖x‖ ≤ ‖x - α • y‖` for every `α ∈ [0,1]`, then `inner ℝ x y ≤ 0`. -/
private lemma inner_nonpos_of_unit_interval_sub_smul_norm_lower_bound (x y : H)
    (h : ∀ α : Set.Icc (0 : ℝ) 1, ‖x‖ ≤ ‖x - (α : ℝ) • y‖) :
    inner ℝ x y ≤ 0 := by
  by_contra hxy
  have hxy_pos : 0 < inner ℝ x y := lt_of_not_ge hxy
  let β : ℝ := inner ℝ x y / (‖y‖ * ‖y‖ + 1)
  let α : ℝ := min 1 β
  have hden : 0 < ‖y‖ * ‖y‖ + 1 := by
    positivity
  have hβ_pos : 0 < β := by
    exact div_pos hxy_pos hden
  have hα_pos : 0 < α := by
    dsimp [α]
    exact (lt_min_iff.mpr ⟨zero_lt_one, hβ_pos⟩)
  have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨le_of_lt hα_pos, ?_⟩
    dsimp [α]
    exact min_le_left _ _
  -- Evaluate the interval hypothesis at a small positive scalar.
  have hα_norm : ‖x‖ ≤ ‖x - α • y‖ := h ⟨α, hα_mem⟩
  have hα_sq : ‖x‖ * ‖x‖ ≤ ‖x - α • y‖ * ‖x - α • y‖ := by
    nlinarith [hα_norm, norm_nonneg x, norm_nonneg (x - α • y)]
  have hdef_nonneg : 0 ≤ ‖x - α • y‖ * ‖x - α • y‖ - ‖x‖ * ‖x‖ := by
    nlinarith
  -- The special choice of `α` makes the quadratic defect strictly negative.
  have hβ_eq : β * (‖y‖ * ‖y‖ + 1) = inner ℝ x y := by
    simp [β, hden.ne']
  have hnorm_sq_nonneg : 0 ≤ ‖y‖ * ‖y‖ := by
    positivity
  have hβ_lt : β * (‖y‖ * ‖y‖) < inner ℝ x y := by
    nlinarith [hβ_eq, hβ_pos]
  have hα_le_β : α ≤ β := by
    dsimp [α]
    exact min_le_right _ _
  have hα_lt : α * (‖y‖ * ‖y‖) < inner ℝ x y := by
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hα_le_β hnorm_sq_nonneg) hβ_lt
  have hfactor_neg : α * (α * (‖y‖ * ‖y‖) - 2 * inner ℝ x y) < 0 := by
    have : α * (‖y‖ * ‖y‖) - 2 * inner ℝ x y < 0 := by
      nlinarith [hα_lt, hxy_pos]
    exact mul_neg_of_pos_of_neg hα_pos this
  rw [norm_sub_smul_defect_eq_factorized] at hdef_nonneg
  linarith

/-- Firm nonexpansiveness of the residual map `Id - T` is equivalent to the
firm nonexpansiveness of `T` itself. -/
theorem _root_.firmlyNonexpansiveOn_residualMap_iff (D : Set H) (T : D → H) :
    FirmlyNonexpansiveOn D (residualMap D T) ↔ FirmlyNonexpansiveOn D T := by
  rw [firmlyNonexpansiveOn_iff D (residualMap D T), firmlyNonexpansiveOn_iff D T]
  constructor
  · intro h x y
    let a : H := (x : H) - y
    let b : H := T x - T y
    have hxy : ‖residualMap D T x - residualMap D T y‖ ^ 2 ≤
        inner ℝ ((x : H) - y) (residualMap D T x - residualMap D T y) := h x y
    have hres : residualMap D T x - residualMap D T y = a - b := by
      change (((x : H) - T x) - (y - T y)) = a - b
      dsimp [a, b]
      abel_nf
    have hinner : inner ℝ a (a - b) = ‖a‖ ^ 2 - inner ℝ a b := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    -- Expanding the residual inequality leaves exactly the firm inequality for `T`.
    rw [hres] at hxy
    nlinarith [norm_sub_sq_real a b, hinner]
  · intro h x y
    let a : H := (x : H) - y
    let b : H := T x - T y
    have hxy : ‖b‖ ^ 2 ≤ inner ℝ a b := h x y
    have hres : residualMap D T x - residualMap D T y = a - b := by
      change (((x : H) - T x) - (y - T y)) = a - b
      dsimp [a, b]
      abel_nf
    have hinner : inner ℝ a (a - b) = ‖a‖ ^ 2 - inner ℝ a b := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    -- The same quadratic identity runs backwards to recover firm nonexpansiveness of `Id - T`.
    rw [hres]
    nlinarith [norm_sub_sq_real a b, hinner]

/-- Nonexpansiveness of the reflected map `2T - Id` is equivalent to firm
nonexpansiveness of `T`. -/
theorem _root_.reflectedMap_nonexpansive_iff_firmlyNonexpansiveOn (D : Set H) (T : D → H) :
    (∀ x y : D, ‖reflectedMap D T x - reflectedMap D T y‖ ≤ ‖(x : H) - y‖) ↔
      FirmlyNonexpansiveOn D T := by
  rw [firmlyNonexpansiveOn_iff]
  constructor
  · intro h x y
    let a : H := (x : H) - y
    let b : H := T x - T y
    have hxy : ‖reflectedMap D T x - reflectedMap D T y‖ ≤ ‖(x : H) - y‖ := h x y
    have hreflect : reflectedMap D T x - reflectedMap D T y = (2 : ℝ) • b - a := by
      calc
        reflectedMap D T x - reflectedMap D T y
            = ((2 : ℝ) • T x - (2 : ℝ) • T y) - ((x : H) - y) := by
                simp [reflectedMap]
                abel_nf
        _ = (2 : ℝ) • (T x - T y) - ((x : H) - y) := by rw [smul_sub]
        _ = (2 : ℝ) • b - a := by dsimp [a, b]
    have hsq : ‖(2 : ℝ) • b - a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
      rw [← hreflect]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hxy
    -- The quadratic identity turns the reflected norm gap into the firm inner-product inequality.
    nlinarith [reflection_norm_gap_eq_four_mul a b, hsq]
  · intro h x y
    let a : H := (x : H) - y
    let b : H := T x - T y
    have hxy : ‖b‖ ^ 2 ≤ inner ℝ a b := h x y
    have hreflect : reflectedMap D T x - reflectedMap D T y = (2 : ℝ) • b - a := by
      calc
        reflectedMap D T x - reflectedMap D T y
            = ((2 : ℝ) • T x - (2 : ℝ) • T y) - ((x : H) - y) := by
                simp [reflectedMap]
                abel_nf
        _ = (2 : ℝ) • (T x - T y) - ((x : H) - y) := by rw [smul_sub]
        _ = (2 : ℝ) • b - a := by dsimp [a, b]
    have hsq : ‖(2 : ℝ) • b - a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
      nlinarith [reflection_norm_gap_eq_four_mul a b, hxy]
    -- Squared norm control gives the original nonexpansive estimate because norms are nonnegative.
    rw [hreflect]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- The reflection `2T - Id` is 1-Lipschitz on the subtype `D` if and only if
`T` is firmly nonexpansive on `D`. -/
theorem lipschitzWith_reflectedMap_iff (D : Set H) (T : D → H) :
    LipschitzWith 1 (reflectedMap D T) ↔ FirmlyNonexpansiveOn D T := by
  rw [lipschitzWith_iff_dist_le_mul]
  simpa only [Subtype.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] using
    reflectedMap_nonexpansive_iff_firmlyNonexpansiveOn D T

/-- A map is `1 / 2`-averaged exactly when its reflector `2T - Id` satisfies the pairwise
nonexpansive norm inequality on the domain. -/
private lemma averagedWith_half_iff_reflectedMap_pairwise_nonexpansive {D : Set H} (T : D → H) :
    AveragedWith (1 / 2 : ℝ) T ↔
      ∀ x y : D, ‖reflectedMap D T x - reflectedMap D T y‖ ≤ ‖(x : H) - y‖ := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [Set.mem_Ioo]
  have hreflect :
      (fun x : D ↦ (1 - 1 / (1 / 2 : ℝ)) • (x : H) + (1 / (1 / 2 : ℝ)) • T x) =
        reflectedMap D T := by
    funext x
    change (1 - 1 / (1 / 2 : ℝ)) • (x : H) + (1 / (1 / 2 : ℝ)) • T x =
      (2 : ℝ) • T x - (x : H)
    rw [show (1 / (1 / 2 : ℝ)) = 2 by norm_num, show (1 - 2 : ℝ) = -1 by norm_num,
      neg_one_smul, sub_eq_add_neg, add_comm]
  rw [averagedWith_iff_lipschitz_transform hhalf, hreflect, lipschitzWith_iff_dist_le_mul]
  simp only [Subtype.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]

/-- A map on a subset of a real inner product space is firmly nonexpansive if and only if it
is `1 / 2`-averaged. -/
theorem firmlyNonexpansiveOn_iff_averagedWith_half {D : Set H} (T : D → H) :
    FirmlyNonexpansiveOn D T ↔ AveragedWith (1 / 2 : ℝ) T :=
  (reflectedMap_nonexpansive_iff_firmlyNonexpansiveOn D T).symm.trans
    (averagedWith_half_iff_reflectedMap_pairwise_nonexpansive T).symm

/-- For `λ ∈ (0, 2)`, a map `T` on a subset of a real inner product space is firmly
nonexpansive if and only if its relaxation `x ↦ (1 - λ) • x + λ • T x` is
`(λ / 2)`-averaged. -/
theorem firmlyNonexpansiveOn_iff_averagedWith_relaxation {D : Set H} (T : D → H)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 2) :
    FirmlyNonexpansiveOn D T ↔
      AveragedWith (lam / 2) (fun x : D ↦ (1 - lam) • (x : H) + lam • T x) := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    norm_num [Set.mem_Ioo]
  have hlam' : lam ∈ Set.Ioo (0 : ℝ) (1 / (1 / 2 : ℝ)) := by
    rwa [show (1 / (1 / 2 : ℝ)) = 2 by norm_num]
  calc
    FirmlyNonexpansiveOn D T ↔ AveragedWith (1 / 2 : ℝ) T :=
      firmlyNonexpansiveOn_iff_averagedWith_half T
    _ ↔ AveragedWith (lam * (1 / 2 : ℝ)) (fun x : D ↦ (1 - lam) • (x : H) + lam • T x) :=
      _root_.averagedWith_iff_relaxation hhalf hlam'
    _ ↔ AveragedWith (lam / 2) (fun x : D ↦ (1 - lam) • (x : H) + lam • T x) := by
      simp [div_eq_mul_inv]

/-- A self-map of a real inner product space is firmly nonexpansive if and only if it is
`1 / 2`-averaged. -/
theorem _root_.firmlyNonexpansive_iff_averaged_half {T : H → H} :
    FirmlyNonexpansive T ↔ Averaged (1 / 2 : ℝ) T := by
  rw [firmlyNonexpansive_iff_firmlyNonexpansiveOn_univ, averaged_iff_averagedWith_univ]
  exact firmlyNonexpansiveOn_iff_averagedWith_half (fun x : (Set.univ : Set H) ↦ T x)

/-- A self-map of a real inner product space is firmly nonexpansive if and only if its
reflector `x ↦ 2 • T x - x` is 1-Lipschitz on the whole space. -/
theorem firmlyNonexpansive_iff_lipschitzWith_reflection {T : H → H} :
    FirmlyNonexpansive T ↔ LipschitzWith 1 (fun x ↦ (2 : ℝ) • T x - x) := by
  rw [firmlyNonexpansive_iff_firmlyNonexpansiveOn_univ,
    ← lipschitzWith_reflectedMap_iff (Set.univ : Set H) (fun x : Set.univ ↦ T x)]
  constructor
  · intro h
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    simpa only [reflectedMap, Subtype.dist_eq] using
      h.dist_le_mul (⟨x, Set.mem_univ x⟩ : Set.univ) (⟨y, Set.mem_univ y⟩ : Set.univ)
  · intro h
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    simpa only [reflectedMap, Subtype.dist_eq] using h.dist_le_mul (x : H) (y : H)

/-- The residual cross-term condition is equivalent to firm
nonexpansiveness of `T`. -/
private lemma residual_cross_nonneg_iff_firmlyNonexpansiveOn (D : Set H) (T : D → H) :
    (∀ x y : D, 0 ≤ inner ℝ (T x - T y) (residualMap D T x - residualMap D T y)) ↔
      FirmlyNonexpansiveOn D T := by
  rw [firmlyNonexpansiveOn_iff]
  constructor
  · intro h x y
    let a : H := (x : H) - y
    let b : H := T x - T y
    have hxy : 0 ≤ inner ℝ (T x - T y) (residualMap D T x - residualMap D T y) := h x y
    have hres : residualMap D T x - residualMap D T y = a - b := by
      change (((x : H) - T x) - (y - T y)) = a - b
      dsimp [a, b]
      abel_nf
    have hinner : inner ℝ b (a - b) = inner ℝ a b - ‖b‖ ^ 2 := by
      rw [inner_sub_right, real_inner_comm b a, real_inner_self_eq_norm_sq]
    -- Expanding the residual inner product recovers the squared-norm firmness inequality.
    rw [hres] at hxy
    nlinarith [hinner]
  · intro h x y
    let a : H := (x : H) - y
    let b : H := T x - T y
    have hxy : ‖b‖ ^ 2 ≤ inner ℝ a b := h x y
    have hres : residualMap D T x - residualMap D T y = a - b := by
      change (((x : H) - T x) - (y - T y)) = a - b
      dsimp [a, b]
      abel_nf
    have hinner : inner ℝ b (a - b) = inner ℝ a b - ‖b‖ ^ 2 := by
      rw [inner_sub_right, real_inner_comm b a, real_inner_self_eq_norm_sq]
    -- The same identity turns the firm inequality back into the residual cross-term condition.
    rw [hres]
    nlinarith [hinner, hxy]

/-- The residual cross-term sign condition is equivalent to the norm
lower bound along every segment joining `T x - T y` to `(x - y)`. -/
private lemma segment_norm_lower_bound_iff_residual_cross_nonneg (D : Set H) (T : D → H) :
    (∀ x y : D, 0 ≤ inner ℝ (T x - T y) (residualMap D T x - residualMap D T y)) ↔
      ∀ (x y : D) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        ‖T x - T y‖ ≤ ‖α • ((x : H) - y) + (1 - α) • (T x - T y)‖ := by
  constructor
  · intro h x y α hα
    let a : H := (x : H) - y
    let b : H := T x - T y
    have hxy : 0 ≤ inner ℝ b (residualMap D T x - residualMap D T y) := by
      simpa [b] using h x y
    have hres : residualMap D T x - residualMap D T y = a - b := by
      change (((x : H) - T x) - (y - T y)) = a - b
      dsimp [a, b]
      abel_nf
    have hnonpos : inner ℝ b (b - a) ≤ 0 := by
      rw [hres] at hxy
      have hsum : inner ℝ b (a - b) + inner ℝ b (b - a) = 0 := by
        rw [← inner_add_right]
        abel_nf
        simp
      nlinarith
    have hβ : ‖b‖ ≤ ‖b - α • (b - a)‖ := by
      have hα_nonneg : 0 ≤ α := hα.1
      have hterm_nonneg : 0 ≤ α * (‖b - a‖ * ‖b - a‖) - 2 * inner ℝ b (b - a) := by
        have hnorm_nonneg : 0 ≤ ‖b - a‖ * ‖b - a‖ := by positivity
        nlinarith [hnonpos, hα_nonneg, hnorm_nonneg]
      have hfactor_nonneg : 0 ≤ α * (α * (‖b - a‖ * ‖b - a‖) - 2 * inner ℝ b (b - a)) := by
        exact mul_nonneg hα_nonneg hterm_nonneg
      have hsq : ‖b‖ * ‖b‖ ≤ ‖b - α • (b - a)‖ * ‖b - α • (b - a)‖ := by
        nlinarith [norm_sub_smul_defect_eq_factorized b (b - a) α, hfactor_nonneg]
      have hsq' : ‖b‖ ^ 2 ≤ ‖b - α • (b - a)‖ ^ 2 := by
        simpa [sq] using hsq
      exact le_of_sq_le_sq hsq' (norm_nonneg _)
    -- Rewrite the convex combination into `b - α • (b - a)`.
    simpa [a, b, segment_combination_eq_sub_smul] using hβ
  · intro h x y
    let a : H := (x : H) - y
    let b : H := T x - T y
    have hsegment :
        ∀ β : Set.Icc (0 : ℝ) 1, ‖b‖ ≤ ‖b - (β : ℝ) • (b - a)‖ := by
      intro β
      have hβ := h x y (β : ℝ) β.2
      simpa [a, b, segment_combination_eq_sub_smul] using hβ
    have hnonpos : inner ℝ b (b - a) ≤ 0 :=
      inner_nonpos_of_unit_interval_sub_smul_norm_lower_bound b (b - a) hsegment
    have hres : residualMap D T x - residualMap D T y = a - b := by
      change (((x : H) - T x) - (y - T y)) = a - b
      dsimp [a, b]
      abel_nf
    -- Rewriting `b - a = -(a - b)` recovers the residual cross-term formulation.
    rw [hres]
    have hsum : inner ℝ b (a - b) + inner ℝ b (b - a) = 0 := by
      rw [← inner_add_right]
      abel_nf
      simp
    nlinarith

-- Proof sketch: Rewrite each clause using the differences `x - y` and `T x - T y`, expand the
-- norms and inner products, and compare the resulting quadratic identities.
/-- For a map `T : D → H` on a subset of a real inner product space, the following are
equivalent: firm nonexpansiveness of `T`, firm nonexpansiveness of `Id - T`, nonexpansiveness
of `2T - Id`, the squared-norm inner-product bound, the nonnegative residual cross term,
and the norm lower bound along the segment from each output difference to its input difference. -/
theorem firmlyNonexpansiveOn_tfae (D : Set H) (T : D → H) :
    List.TFAE
      [ FirmlyNonexpansiveOn D T,
        FirmlyNonexpansiveOn D (residualMap D T),
        ∀ x y : D, ‖reflectedMap D T x - reflectedMap D T y‖ ≤ ‖(x : H) - y‖,
        ∀ x y : D, ‖T x - T y‖ ^ 2 ≤ inner ℝ ((x : H) - y) (T x - T y),
        ∀ x y : D, 0 ≤ inner ℝ (T x - T y) (residualMap D T x - residualMap D T y),
        ∀ (x y : D) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
          ‖T x - T y‖ ≤ ‖α • ((x : H) - y) + (1 - α) • (T x - T y)‖ ] := by
  -- Clause (iv) is the common scalar inequality, so we connect each clause to it.
  tfae_have 1 ↔ 4 := firmlyNonexpansiveOn_iff D T
  tfae_have 1 ↔ 2 := (firmlyNonexpansiveOn_residualMap_iff D T).symm
  tfae_have 1 ↔ 3 := (reflectedMap_nonexpansive_iff_firmlyNonexpansiveOn D T).symm
  tfae_have 1 ↔ 5 := (residual_cross_nonneg_iff_firmlyNonexpansiveOn D T).symm
  -- The residual cross term controls the norm along the segment.
  tfae_have 5 ↔ 6 := segment_norm_lower_bound_iff_residual_cross_nonneg D T
  tfae_finish

end

section

open scoped InnerProductSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A bounded linear endomorphism of a real inner product space is firmly nonexpansive
if and only if `‖T x‖² ≤ ⟪x, T x⟫` for every vector `x`. -/
theorem firmlyNonexpansive_iff_norm_sq_le_inner_apply (T : H →L[ℝ] H) :
    FirmlyNonexpansive T ↔
      ∀ x : H, ‖T x‖ ^ (2 : ℕ) ≤ ⟪x, T x⟫_ℝ := by
  rw [firmlyNonexpansive_iff_norm_sq_le_inner]
  constructor
  · intro hT x
    -- Specializing the defining inequality at `y = 0` produces the quadratic bound.
    simpa [real_inner_comm] using hT x 0
  · intro hT x y
    -- Applying the quadratic bound to `x - y` recovers the difference inequality.
    simpa [map_sub, real_inner_comm] using hT (x - y)

/-- The spectrum on real eigenvectors of a firmly nonexpansive linear map
lies in the closed unit interval. No completeness or symmetry is required. -/
theorem FirmlyNonexpansive.eigenvalue_mem_Icc {T : H →L[ℝ] H}
    (h : FirmlyNonexpansive T) {x : H} {μ : ℝ} (hx : T x = μ • x) (hne : x ≠ 0) :
    μ ∈ Set.Icc (0 : ℝ) 1 := by
  have hq := (firmlyNonexpansive_iff_norm_sq_le_inner_apply T).mp h x
  rw [hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hq
  have hμ := (mul_le_mul_iff_of_pos_right (pow_pos (norm_pos_iff.mpr hne) 2)).mp hq
  exact ⟨(sq_nonneg μ).trans hμ, by nlinarith [sq_nonneg (μ - 1)]⟩

/-- The Gram operator of a contraction is firmly nonexpansive.
It suffices to check the contraction estimate on the adjoint. -/
theorem firmlyNonexpansive_adjoint_comp_self {K : Type v}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace H] [CompleteSpace K]
    (A : H →L[ℝ] K) (hA : ∀ y, ‖A.adjoint y‖ ≤ ‖y‖) :
    FirmlyNonexpansive (A.adjoint.comp A) := by
  refine (firmlyNonexpansive_iff_norm_sq_le_inner_apply _).mpr fun x => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hA (A x)) 2

/-- The operator norm of `2T - Id` is at most one if and only if
`‖T x‖² ≤ ⟪x, T x⟫` for every vector `x`. -/
private lemma reflector_norm_le_iff_quadratic (T : H →L[ℝ] H) :
    ‖(2 : ℝ) • T - 1‖ ≤ 1 ↔ ∀ x : H, ‖T x‖ ^ (2 : ℕ) ≤ ⟪x, T x⟫_ℝ := by
  constructor
  · intro hnorm x
    -- Convert the operator norm bound to the pointwise reflector contraction.
    have hpointwise :
        ‖((2 : ℝ) • T - 1) x‖ ≤ ‖x‖ := by
      simpa using (ContinuousLinearMap.opNorm_le_iff (show 0 ≤ (1 : ℝ) by positivity)).mp hnorm x
    have hsq :
        ‖((2 : ℝ) • T - 1) x‖ ^ (2 : ℕ) ≤ ‖x‖ ^ (2 : ℕ) :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hpointwise
    have hreflect :
        ‖x‖ ^ (2 : ℕ) - ‖((2 : ℝ) • T - 1) x‖ ^ (2 : ℕ) =
          4 * (⟪x, T x⟫_ℝ - ‖T x‖ ^ (2 : ℕ)) := by
      exact reflection_norm_gap_eq_four_mul x (T x)
    nlinarith
  · intro hquad
    -- Conversely, turn the quadratic inequality back into a pointwise reflector contraction.
    rw [ContinuousLinearMap.opNorm_le_iff (show 0 ≤ (1 : ℝ) by positivity)]
    intro x
    have hreflect :
        ‖x‖ ^ (2 : ℕ) - ‖((2 : ℝ) • T - 1) x‖ ^ (2 : ℕ) =
          4 * (⟪x, T x⟫_ℝ - ‖T x‖ ^ (2 : ℕ)) := by
      exact reflection_norm_gap_eq_four_mul x (T x)
    have hsq :
        ‖((2 : ℝ) • T - 1) x‖ ^ (2 : ℕ) ≤ ‖x‖ ^ (2 : ℕ) := by
      nlinarith [hquad x, hreflect]
    simpa only [one_mul] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

variable [CompleteSpace H]

/-- A bounded operator on a real Hilbert space and its adjoint satisfy the same
reflector norm bound `‖2T - Id‖ ≤ 1`. -/
private lemma adjoint_reflector_norm_le_iff (T : H →L[ℝ] H) :
    ‖(2 : ℝ) • T - 1‖ ≤ 1 ↔ ‖(2 : ℝ) • T.adjoint - 1‖ ≤ 1 := by
  have hadj : ((2 : ℝ) • T - 1).adjoint = (2 : ℝ) • T.adjoint - 1 := by
    simp [map_sub, ContinuousLinearMap.adjoint_one]
  have hnorm :
      ‖(2 : ℝ) • T.adjoint - 1‖ = ‖(2 : ℝ) • T - 1‖ := by
    calc
      ‖(2 : ℝ) • T.adjoint - 1‖ = ‖((2 : ℝ) • T - 1).adjoint‖ := by rw [hadj]
      _ = ‖(2 : ℝ) • T - 1‖ := ContinuousLinearMap.adjoint.norm_map _
  rw [hnorm]

/-- For a bounded operator on a real Hilbert space, `T + T† - 2 T†T` is positive
if and only if `‖T x‖² ≤ ⟪x, T x⟫` for every vector `x`. -/
private lemma positive_operator_iff_quadratic (T : H →L[ℝ] H) :
    (T + T.adjoint - (2 : ℝ) • (T.adjoint.comp T)).IsPositive ↔
      ∀ x : H, ‖T x‖ ^ (2 : ℕ) ≤ ⟪x, T x⟫_ℝ := by
  let A : H →L[ℝ] H := T + T.adjoint - (2 : ℝ) • (T.adjoint.comp T)
  have hcomp_symm :
      ∀ x y : H, ⟪(T.adjoint.comp T) x, y⟫_ℝ = ⟪x, (T.adjoint.comp T) y⟫_ℝ := by
    intro x y
    calc
      ⟪(T.adjoint.comp T) x, y⟫_ℝ = ⟪T x, T y⟫_ℝ := by
        simpa [ContinuousLinearMap.comp_apply] using
          (ContinuousLinearMap.adjoint_inner_left T y (T x))
      _ = ⟪x, (T.adjoint.comp T) y⟫_ℝ := by
        simpa [ContinuousLinearMap.comp_apply] using
          (ContinuousLinearMap.adjoint_inner_right T x (T y)).symm
  have hA_symm : A.IsSymmetric := by
    intro x y
    -- Expanding both sides shows that the adjoint terms pair up symmetrically.
    calc
      ⟪A x, y⟫_ℝ
          = ⟪T x, y⟫_ℝ + ⟪T.adjoint x, y⟫_ℝ - 2 * ⟪(T.adjoint.comp T) x, y⟫_ℝ := by
              simp [A, inner_add_left, inner_sub_left, real_inner_smul_left]
      _ = ⟪x, T.adjoint y⟫_ℝ + ⟪x, T y⟫_ℝ - 2 * ⟪x, (T.adjoint.comp T) y⟫_ℝ := by
            rw [← ContinuousLinearMap.adjoint_inner_right T x y,
              ContinuousLinearMap.adjoint_inner_left T y x, hcomp_symm x y]
      _ = ⟪x, A y⟫_ℝ := by
            simp [A, inner_add_right, inner_sub_right, real_inner_smul_right, add_comm]
  have hA_apply :
      ∀ x : H, ⟪A x, x⟫_ℝ = 2 * (⟪x, T x⟫_ℝ - ‖T x‖ ^ (2 : ℕ)) := by
    intro x
    have hcomp :
        ⟪(T.adjoint.comp T) x, x⟫_ℝ = ‖T x‖ ^ (2 : ℕ) := by
      calc
        ⟪(T.adjoint.comp T) x, x⟫_ℝ = ⟪T x, T x⟫_ℝ := by
          simpa [ContinuousLinearMap.comp_apply] using
            (ContinuousLinearMap.adjoint_inner_left T x (T x))
        _ = ‖T x‖ ^ (2 : ℕ) := real_inner_self_eq_norm_sq _
    -- Compute the quadratic form of the symmetric operator.
    calc
      ⟪A x, x⟫_ℝ
          = ⟪T x, x⟫_ℝ + ⟪T.adjoint x, x⟫_ℝ - 2 * ⟪(T.adjoint.comp T) x, x⟫_ℝ := by
              simp [A, inner_add_left, inner_sub_left, real_inner_smul_left]
      _ = ⟪x, T x⟫_ℝ + ⟪x, T x⟫_ℝ - 2 * ‖T x‖ ^ (2 : ℕ) := by
            rw [real_inner_comm x (T x), ContinuousLinearMap.adjoint_inner_left T x x, hcomp]
      _ = 2 * (⟪x, T x⟫_ℝ - ‖T x‖ ^ (2 : ℕ)) := by ring
  constructor
  · intro hpos x
    rcases (ContinuousLinearMap.isPositive_iff A).mp hpos with ⟨_, hnonneg⟩
    -- Positivity of `A` is exactly nonnegativity of the same quadratic form.
    have hnonnegx : 0 ≤ ⟪A x, x⟫_ℝ := hnonneg x
    rw [hA_apply x] at hnonnegx
    nlinarith
  · intro hquad
    -- The quadratic inequality supplies the nonnegativity half of positivity.
    refine (ContinuousLinearMap.isPositive_iff A).mpr ?_
    refine ⟨hA_symm, ?_⟩
    intro x
    rw [hA_apply x]
    nlinarith [hquad x]

/-- For a bounded linear operator on a real Hilbert space, firm nonexpansiveness, the norm
bound `‖2T - Id‖ ≤ 1`, the pointwise inequality `‖T x‖² ≤ ⟪x, T x⟫`, firm nonexpansiveness of
the adjoint, and positivity of `T + T† - 2 T†T` are equivalent. -/
theorem firmlyNonexpansive_tfae (T : H →L[ℝ] H) :
    List.TFAE
      [ FirmlyNonexpansive T,
        ‖(2 : ℝ) • T - 1‖ ≤ 1,
        ∀ x : H, ‖T x‖ ^ (2 : ℕ) ≤ ⟪x, T x⟫_ℝ,
        FirmlyNonexpansive T.adjoint,
        (T + T.adjoint - (2 : ℝ) • (T.adjoint.comp T)).IsPositive ] := by
  -- The reflector norm identity links firm nonexpansiveness to the single-vector inequality.
  -- Adjoint isometry transfers the reflector bound, and positivity is tested by the same
  -- quadratic form.
  tfae_have 1 ↔ 3 := firmlyNonexpansive_iff_norm_sq_le_inner_apply T
  tfae_have 2 ↔ 3 := reflector_norm_le_iff_quadratic T
  tfae_have 2 ↔ 4 := by
    -- Transfer the reflector characterization across adjoints, then reuse the previous bridges.
    calc
      ‖(2 : ℝ) • T - 1‖ ≤ 1 ↔ ‖(2 : ℝ) • T.adjoint - 1‖ ≤ 1 :=
        adjoint_reflector_norm_le_iff T
      _ ↔ FirmlyNonexpansive T.adjoint :=
        (reflector_norm_le_iff_quadratic T.adjoint).trans
          (firmlyNonexpansive_iff_norm_sq_le_inner_apply T.adjoint).symm
  tfae_have 3 ↔ 5 := (positive_operator_iff_quadratic T).symm
  tfae_finish

end

end SubtypeFirmness
