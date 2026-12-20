/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xuran Sun, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReasLib.Analysis.Calculus.ContDiff.CoordinateProduct
public import ReasLib.Analysis.Order.PositiveOrthant
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Calculus.Deriv.Rpow
import ReasLib.Algebra.BigOperators.CauchySchwarz

/-!
# Geometric means and their curvature

The weighted geometric mean of two nonnegative numbers is concave for weights
in `[0, 1]` summing to one. A finite Hölder inequality bounds the sum of
weighted geometric means by the weighted geometric mean of the two sums. For
positive values, including values along an iterate sequence, the geometric mean
is the exponential of the average logarithm. The module also proves continuity
of the negative coordinate geometric mean on the nonnegative orthant and
computes its nonnegative directional curvature on the positive orthant.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 4.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Chapters 6 and 7.
-/

open scoped BigOperators

namespace Real

/-- Scaling both nonnegative coordinates by the same nonnegative factor pulls that factor out of
the weighted geometric mean when `α ∈ [0, 1]`. -/
private lemma weightedGeometricMean_scale {α c x y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (c * x).rpow α * (c * y).rpow (1 - α) = c * (x.rpow α * y.rpow (1 - α)) := by
  have h1α0 : 0 ≤ 1 - α := sub_nonneg.2 hα1
  have hmulx : (c * x).rpow α = c.rpow α * x.rpow α := by
    simpa using (Real.mul_rpow hc hx (z := α))
  have hmuly : (c * y).rpow (1 - α) = c.rpow (1 - α) * y.rpow (1 - α) := by
    simpa using (Real.mul_rpow hc hy (z := 1 - α))
  have hmulc : c.rpow α * c.rpow (1 - α) = c := by
    calc
      c.rpow α * c.rpow (1 - α) = c.rpow (α + (1 - α)) := by
        simpa [Real.rpow_eq_pow] using (Real.rpow_add_of_nonneg hc hα0 h1α0).symm
      _ = c.rpow (1 : ℝ) := by rw [add_sub_cancel]
      _ = c := by simp [Real.rpow_eq_pow]
  -- Rewrite the common factor `c` through each `rpow`, then recombine the exponents on `c`.
  calc
    (c * x).rpow α * (c * y).rpow (1 - α)
        = (c.rpow α * x.rpow α) * (c.rpow (1 - α) * y.rpow (1 - α)) := by
            rw [hmulx, hmuly]
    _ = (c.rpow α * c.rpow (1 - α)) * (x.rpow α * y.rpow (1 - α)) := by ring
    _ = c * (x.rpow α * y.rpow (1 - α)) := by rw [hmulc]

/-- For `0 < α < 1`, two-point Hölder bounds a nonnegative linear combination of weighted
geometric means by the weighted geometric mean of the corresponding coordinate sums. -/
private lemma sum_weightedGeometricMean_le_weightedGeometricMean_sum {α a b x₁ x₂ y₁ y₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx₁ : 0 ≤ x₁)
    (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    a * x₁.rpow α * x₂.rpow (1 - α) + b * y₁.rpow α * y₂.rpow (1 - α) ≤
      (a * x₁ + b * y₁).rpow α * (a * x₂ + b * y₂).rpow (1 - α) := by
  have hα0' : 0 ≤ α := hα0.le
  have h1α0 : 0 < 1 - α := sub_pos.2 hα1
  have h1α0' : 0 ≤ 1 - α := h1α0.le
  have hpq : (1 / α).HolderConjugate (1 / (1 - α)) := by
    exact Real.holderConjugate_one_div hα0 h1α0 (by linarith)
  have hα_ne : α ≠ 0 := hα0.ne'
  have h1α_ne : 1 - α ≠ 0 := h1α0.ne'
  let f : Fin 2 → ℝ
    | 0 => (a * x₁).rpow α
    | 1 => (b * y₁).rpow α
  let g : Fin 2 → ℝ
    | 0 => (a * x₂).rpow (1 - α)
    | 1 => (b * y₂).rpow (1 - α)
  have hf_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ f i := by
    intro i hi
    fin_cases i
    · simpa [f] using Real.rpow_nonneg (mul_nonneg ha hx₁) α
    · simpa [f] using Real.rpow_nonneg (mul_nonneg hb hy₁) α
  have hg_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ g i := by
    intro i hi
    fin_cases i
    · simpa [g] using Real.rpow_nonneg (mul_nonneg ha hx₂) (1 - α)
    · simpa [g] using Real.rpow_nonneg (mul_nonneg hb hy₂) (1 - α)
  have hf0 :
      ((a * x₁).rpow α).rpow (1 / α) = a * x₁ := by
    have hm :
        ((a * x₁).rpow α).rpow (1 / α) = (a * x₁).rpow (α * (1 / α)) := by
      simpa using (Real.rpow_mul (mul_nonneg ha hx₁) α (1 / α)).symm
    rw [hm]
    have : α * (1 / α) = 1 := by field_simp [hα_ne]
    rw [this]
    simp [Real.rpow_eq_pow]
  have hf1 :
      ((b * y₁).rpow α).rpow (1 / α) = b * y₁ := by
    have hm :
        ((b * y₁).rpow α).rpow (1 / α) = (b * y₁).rpow (α * (1 / α)) := by
      simpa using (Real.rpow_mul (mul_nonneg hb hy₁) α (1 / α)).symm
    rw [hm]
    have : α * (1 / α) = 1 := by field_simp [hα_ne]
    rw [this]
    simp [Real.rpow_eq_pow]
  have hg0 :
      ((a * x₂).rpow (1 - α)).rpow (1 / (1 - α)) = a * x₂ := by
    have hm :
        ((a * x₂).rpow (1 - α)).rpow (1 / (1 - α)) =
          (a * x₂).rpow ((1 - α) * (1 / (1 - α))) := by
      simpa using (Real.rpow_mul (mul_nonneg ha hx₂) (1 - α) (1 / (1 - α))).symm
    rw [hm]
    have : (1 - α) * (1 / (1 - α)) = 1 := by field_simp [h1α_ne]
    rw [this]
    simp [Real.rpow_eq_pow]
  have hg1 :
      ((b * y₂).rpow (1 - α)).rpow (1 / (1 - α)) = b * y₂ := by
    have hm :
        ((b * y₂).rpow (1 - α)).rpow (1 / (1 - α)) =
          (b * y₂).rpow ((1 - α) * (1 / (1 - α))) := by
      simpa using (Real.rpow_mul (mul_nonneg hb hy₂) (1 - α) (1 / (1 - α))).symm
    rw [hm]
    have : (1 - α) * (1 / (1 - α)) = 1 := by field_simp [h1α_ne]
    rw [this]
    simp [Real.rpow_eq_pow]
  have hsum_f :
      ∑ i ∈ (Finset.univ : Finset (Fin 2)), (f i).rpow (1 / α) = a * x₁ + b * y₁ := by
    calc
      ∑ i ∈ (Finset.univ : Finset (Fin 2)), (f i).rpow (1 / α)
          = ((a * x₁).rpow α).rpow (1 / α) + ((b * y₁).rpow α).rpow (1 / α) := by
              simp [f]
      _ = a * x₁ + b * y₁ := by rw [hf0, hf1]
  have hsum_g :
      ∑ i ∈ (Finset.univ : Finset (Fin 2)), (g i).rpow (1 / (1 - α)) = a * x₂ + b * y₂ := by
    calc
      ∑ i ∈ (Finset.univ : Finset (Fin 2)), (g i).rpow (1 / (1 - α))
          = ((a * x₂).rpow (1 - α)).rpow (1 / (1 - α)) +
              ((b * y₂).rpow (1 - α)).rpow (1 / (1 - α)) := by
                simp [g]
      _ = a * x₂ + b * y₂ := by rw [hg0, hg1]
  have hleft :
      ∑ i ∈ (Finset.univ : Finset (Fin 2)), f i * g i
        = a * x₁.rpow α * x₂.rpow (1 - α) + b * y₁.rpow α * y₂.rpow (1 - α) := by
    calc
      ∑ i ∈ (Finset.univ : Finset (Fin 2)), f i * g i
          = (a * x₁).rpow α * (a * x₂).rpow (1 - α) +
              (b * y₁).rpow α * (b * y₂).rpow (1 - α) := by
                simp [f, g]
      _ = a * (x₁.rpow α * x₂.rpow (1 - α)) +
            b * (y₁.rpow α * y₂.rpow (1 - α)) := by
              rw [weightedGeometricMean_scale ha hx₁ hx₂ hα0' hα1.le,
                weightedGeometricMean_scale hb hy₁ hy₂ hα0' hα1.le]
      _ = a * x₁.rpow α * x₂.rpow (1 - α) + b * y₁.rpow α * y₂.rpow (1 - α) := by ring
  have hHolder :=
    Real.inner_le_Lp_mul_Lq_of_nonneg (s := (Finset.univ : Finset (Fin 2))) hpq hf_nonneg hg_nonneg
  -- Rewrite Hölder's inequality into the exact two-point concavity inequality.
  have hpinv : 1 / (1 / α) = α := by field_simp [hα_ne]
  have hqinv : 1 / (1 / (1 - α)) = 1 - α := by field_simp [h1α_ne]
  calc
    a * x₁.rpow α * x₂.rpow (1 - α) + b * y₁.rpow α * y₂.rpow (1 - α)
        = ∑ i ∈ (Finset.univ : Finset (Fin 2)), f i * g i := by rw [← hleft]
    _ ≤ (∑ i ∈ (Finset.univ : Finset (Fin 2)), (f i).rpow (1 / α)) ^ (1 / (1 / α)) *
          (∑ i ∈ (Finset.univ : Finset (Fin 2)), (g i).rpow (1 / (1 - α))) ^
            (1 / (1 / (1 - α))) := hHolder
    _ = (a * x₁ + b * y₁).rpow α * (a * x₂ + b * y₂).rpow (1 - α) := by
          rw [hsum_f, hsum_g, hpinv, hqinv]
          simp [Real.rpow_eq_pow]

/-- The weighted geometric mean `(x, y) ↦ x^α y^(1-α)` is concave on the nonnegative quadrant for
weights `α ∈ [0, 1]`. -/
public theorem concaveOn_weightedGeometricMean {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
      (fun z : ℝ × ℝ ↦ z.1.rpow α * z.2.rpow (1 - α)) := by
  rcases eq_or_lt_of_le hα0 with rfl | hα0'
  · -- When `α = 0`, the weighted geometric mean is just the second coordinate projection.
    refine ⟨(convex_Ici (0 : ℝ)).prod (convex_Ici (0 : ℝ)), ?_⟩
    intro x hx y hy a b ha hb hab
    simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_add]
  rcases eq_or_lt_of_le hα1 with rfl | hα1'
  · -- When `α = 1`, the weighted geometric mean is just the first coordinate projection.
    refine ⟨(convex_Ici (0 : ℝ)).prod (convex_Ici (0 : ℝ)), ?_⟩
    intro x hx y hy a b ha hb hab
    simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨(convex_Ici (0 : ℝ)).prod (convex_Ici (0 : ℝ)), ?_⟩
  intro x hx y hy a b ha hb hab
  -- The two-point Hölder estimate gives the defining concavity inequality.
  simpa [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
    (sum_weightedGeometricMean_le_weightedGeometricMean_sum hα0' hα1' ha hb
      hx.1 hx.2 hy.1 hy.2)

/-- For two nonnegative families on a finite set and positive weights `a` and `b` summing to one,
finite Hölder bounds the sum of their pointwise weighted geometric means by the weighted geometric
mean of their sums. -/
public theorem sum_rpow_mul_rpow_le
    {ι : Type*} (t : Finset ι) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (u v : ι → ℝ) (hu : ∀ i ∈ t, 0 ≤ u i) (hv : ∀ i ∈ t, 0 ≤ v i) :
    ∑ i ∈ t, (u i) ^ a * (v i) ^ b ≤ (∑ i ∈ t, u i) ^ a * (∑ i ∈ t, v i) ^ b := by
  -- Apply finite Hölder to the sequences `u^a` and `v^b`, then cancel the reciprocal exponents.
  have hHolder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := t)
    (f := fun i ↦ (u i) ^ a) (g := fun i ↦ (v i) ^ b)
    (Real.holderConjugate_one_div ha hb hab)
    (fun i hi ↦ Real.rpow_nonneg (hu i hi) a)
    (fun i hi ↦ Real.rpow_nonneg (hv i hi) b)
  have ha_mul : a * (1 / a) = 1 := by field_simp [ha.ne']
  have hb_mul : b * (1 / b) = 1 := by field_simp [hb.ne']
  have hsum_u : ∑ i ∈ t, ((u i) ^ a) ^ (1 / a) = ∑ i ∈ t, u i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [← Real.rpow_mul (hu i hi), ha_mul, Real.rpow_one]
  have hsum_v : ∑ i ∈ t, ((v i) ^ b) ^ (1 / b) = ∑ i ∈ t, v i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [← Real.rpow_mul (hv i hi), hb_mul, Real.rpow_one]
  have ha_inv : 1 / (1 / a) = a := by field_simp [ha.ne']
  have hb_inv : 1 / (1 / b) = b := by field_simp [hb.ne']
  change (∑ i ∈ t, (u i) ^ a * (v i) ^ b) ≤
    (∑ i ∈ t, ((u i) ^ a) ^ (1 / a)) ^ (1 / (1 / a)) *
      (∑ i ∈ t, ((v i) ^ b) ^ (1 / b)) ^ (1 / (1 / b)) at hHolder
  rwa [hsum_u, hsum_v, ha_inv, hb_inv] at hHolder

/-- The geometric mean of a finite family of positive real values is the exponential
of the sum of their logarithms divided by the cardinality of the indexing set. -/
public theorem prod_rpow_one_div_card_eq_exp_average_log {ι : Type*}
    (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    Real.rpow (s.prod f) (1 / (s.card : ℝ)) =
      Real.exp ((s.sum fun i ↦ Real.log (f i)) / (s.card : ℝ)) := by
  change (s.prod f) ^ (1 / (s.card : ℝ)) = _
  rw [Real.rpow_def_of_pos (Finset.prod_pos hf), Real.log_prod (fun i hi ↦ (hf i hi).ne')]
  simp only [div_eq_mul_inv, one_mul]

end Real

universe u

/-- The geometric mean of the positive values `ψ(x₀), …, ψ(x_k)`. -/
@[expose] public noncomputable def positiveIterateGeometricMean
    {X : Type u} (ψ : X → {r : ℝ // 0 < r}) (x : ℕ → X) (k : ℕ) : ℝ :=
  Real.rpow
    (Finset.prod (Finset.range (k + 1)) fun i ↦ (ψ (x i) : ℝ))
    (1 / ((k : ℝ) + 1))

/-- Expanding `positiveIterateGeometricMean ψ x k` gives the geometric mean of the first `k + 1`
positive values along the iterate sequence. -/
@[simp] public theorem positiveIterateGeometricMean_def
    {X : Type u} (ψ : X → {r : ℝ // 0 < r}) (x : ℕ → X) (k : ℕ) :
    positiveIterateGeometricMean ψ x k =
      Real.rpow
        (Finset.prod (Finset.range (k + 1)) fun i ↦ (ψ (x i) : ℝ))
        (1 / ((k : ℝ) + 1)) :=
  rfl

/-- The geometric mean of the first `k + 1` positive iterate values is the exponential
of their averaged logarithms. -/
public theorem positiveIterateGeometricMean_eq_exp_average_log
    {X : Type u} (ψ : X → {r : ℝ // 0 < r}) (x : ℕ → X) (k : ℕ) :
    positiveIterateGeometricMean ψ x k =
      Real.exp
        ((Finset.sum (Finset.range (k + 1)) fun i ↦ Real.log (ψ (x i) : ℝ)) /
          ((k : ℝ) + 1)) := by
  simpa only [positiveIterateGeometricMean_def, Finset.card_range, Nat.cast_add, Nat.cast_one] using
    Real.prod_rpow_one_div_card_eq_exp_average_log (Finset.range (k + 1))
      (fun i ↦ (ψ (x i) : ℝ)) (fun i _ ↦ (ψ (x i)).property)

/-- The negative geometric mean is `C^2` on the positive orthant. -/
public lemma contDiffOn_negGeomMean_pos {n : Nat} :
    ContDiffOn ℝ 2 (fun x : Fin n → Real =>
      -(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real))))
      {x | ∀ i, 0 < x i} := by
  exact (contDiffOn_prod_coord.rpow_const_of_ne (fun _ hx => prod_ne_zero_of_pos hx)).neg

open scoped Topology

namespace Real

/-- The negative geometric mean is continuous on the nonnegative orthant. -/
public lemma continuousOn_negGeometricMean_nonneg {n : Nat} :
    ContinuousOn (fun x : Fin n → Real =>
      -(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real))))
      {x | ∀ i, 0 ≤ x i} := by
  classical
  have hprod :
      ContinuousOn (fun x : Fin n → Real => Finset.univ.prod (fun i => x i))
        {x | ∀ i, 0 ≤ x i} :=
    (contDiffOn_prod_coord (C := {x | ∀ i, 0 ≤ x i})).continuousOn
  have hpow_nonneg : 0 ≤ (1 / (n : Real)) := by
    have hn : 0 ≤ (n : Real) := by exact_mod_cast (Nat.zero_le n)
    exact div_nonneg (by norm_num) hn
  have hpow :
      ContinuousOn (fun x : Fin n → Real =>
        (Finset.univ.prod (fun i => x i)) ^ (1 / (n : Real)))
        {x | ∀ i, 0 ≤ x i} :=
    ContinuousOn.rpow_const (p := (1 / (n : Real))) hprod (by
      intro x hx
      exact Or.inr hpow_nonneg)
  exact hpow.neg

/-- At a point of the positive orthant in nonzero dimension, the second derivative of the negative
geometric mean along a line is given by the coordinate ratios of its direction and base point. -/
public lemma deriv_deriv_negGeometricMean_line_zero {n : Nat} (hn : n ≠ 0) {x z : Fin n → Real}
    (hx : ∀ i, 0 < x i) :
    let g : (Fin n → Real) → Real :=
      fun x => -(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real)))
    deriv (deriv (fun t : ℝ => g (x + t • z))) 0 =
      (1 / (n : Real)) ^ 2 * g x *
        ((∑ i, z i / x i) ^ 2 - (n : Real) * ∑ i, (z i / x i) ^ 2) := by
  classical
  let g : (Fin n → Real) → Real :=
    fun x => -(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real)))
  let P : ℝ → ℝ := fun t => Finset.univ.prod (fun i => x i + t * z i)
  have hx_ne : ∀ i, x i ≠ 0 := fun i => ne_of_gt (hx i)
  have hP0 : P 0 ≠ 0 := by
    simpa [P] using (prod_ne_zero_of_pos (x := x) hx)
  have hP_diff : Differentiable ℝ P := by
    intro t
    exact DifferentiableAt.fun_finsetProd (u := Finset.univ)
      (f := fun i s => x i + s * z i) (fun i _ => by simp)
  have hP_near : ∀ᶠ t in 𝓝 0, P t ≠ 0 :=
    Real.eventually_coordProd_line_ne_zero (z := z) hx
  have hP' : DifferentiableAt ℝ (deriv P) 0 := by
    simpa [P] using (Real.differentiableAt_deriv_coordProd_line_zero (x := x) (z := z))
  have hline_rpow :
      deriv (deriv (fun t => (P t) ^ (1 / (n : Real)))) 0 =
        (1 / (n : Real)) * ((1 / (n : Real)) - 1) *
              (P 0) ^ ((1 / (n : Real)) - 1 - 1) *
              (deriv P 0) ^ 2 +
          (1 / (n : Real)) * (P 0) ^ ((1 / (n : Real)) - 1) * deriv (deriv P) 0 := by
    exact Real.deriv_deriv_rpow_const_comp_zero hP0 (Filter.Eventually.of_forall hP_diff)
      hP_near (hP_diff 0) hP'
  have hneg :
      deriv (deriv (fun t => -(P t) ^ (1 / (n : Real)))) 0 =
        - deriv (deriv (fun t => (P t) ^ (1 / (n : Real)))) 0 := by
    calc
      deriv (deriv (fun t => -(P t) ^ (1 / (n : Real)))) 0 =
          deriv (fun t => - deriv (fun s => (P s) ^ (1 / (n : Real))) t) 0 := by
            simp [deriv.fun_neg']
      _ = - deriv (deriv (fun t => (P t) ^ (1 / (n : Real)))) 0 := by
            simp
  have hderiv_P :
      deriv P 0 =
        (Finset.univ.prod (fun i => x i)) * Finset.univ.sum (fun i => z i / x i) := by
    simpa [P] using (Real.deriv_coordProd_line_zero (x := x) (z := z) hx_ne)
  have hderiv2_P :
      deriv (deriv P) 0 =
        (Finset.univ.prod (fun i => x i)) *
          ((Finset.univ.sum (fun i => z i / x i)) ^ 2 -
            Finset.univ.sum (fun i => (z i / x i) ^ 2)) := by
    simpa [P] using (Real.deriv_deriv_coordProd_line_zero (x := x) (z := z) hx_ne)
  have hP0_eq : P 0 = Finset.univ.prod (fun i => x i) := by
    simp [P]
  have hn' : (n : Real) ≠ 0 := by exact_mod_cast hn
  have hcalc :
      deriv (deriv (fun t : ℝ => g (x + t • z))) 0 =
        (1 / (n : Real)) ^ 2 * g x *
          ((∑ i, z i / x i) ^ 2 - (n : Real) * ∑ i, (z i / x i) ^ 2) := by
    calc
      deriv (deriv (fun t : ℝ => g (x + t • z))) 0
          = deriv (deriv (fun t => -(P t) ^ (1 / (n : Real)))) 0 := by
              simp [g, P, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      _ = - deriv (deriv (fun t => (P t) ^ (1 / (n : Real)))) 0 := hneg
      _ =
          - ((1 / (n : Real)) * ((1 / (n : Real)) - 1) *
                (P 0) ^ ((1 / (n : Real)) - 1 - 1) * (deriv P 0) ^ 2 +
              (1 / (n : Real)) * (P 0) ^ ((1 / (n : Real)) - 1) * deriv (deriv P) 0) := by
          rw [hline_rpow]
      _ =
          (1 / (n : Real)) ^ 2 * g x *
            ((∑ i, z i / x i) ^ 2 - (n : Real) * ∑ i, (z i / x i) ^ 2) := by
          let a : ℝ := 1 / (n : ℝ)
          let A : ℝ := ∏ i, x i
          let S : ℝ := ∑ i, z i / x i
          let Q : ℝ := ∑ i, (z i / x i) ^ 2
          have hA : A ≠ 0 := prod_ne_zero_of_pos hx
          have hpow₂ : A ^ (a - 1 - 1) * A ^ (2 : ℕ) = A ^ a := by
            have hexp : a - 1 - 1 + (↑(2 : ℕ) : ℝ) = a := by push_cast; ring
            rw [← Real.rpow_add_natCast hA, hexp]
          have hpow₁ : A ^ (a - 1) * A = A ^ a := by
            simpa using (Real.rpow_add_natCast hA (a - 1) 1).symm
          rw [hP0_eq, hderiv_P, hderiv2_P]
          change -(a * (a - 1) * A ^ (a - 1 - 1) * (A * S) ^ 2 +
            a * A ^ (a - 1) * (A * (S ^ 2 - Q))) = a ^ 2 * -(A ^ a) * (S ^ 2 - (n : ℝ) * Q)
          rw [mul_pow, mul_assoc (a * (a - 1)), ← mul_assoc (A ^ (a - 1 - 1)), hpow₂,
            mul_assoc a (A ^ (a - 1)), ← mul_assoc (A ^ (a - 1)), hpow₁]
          dsimp [a]
          field_simp [hn']
          ring
  simpa [g] using hcalc

/-- Nonnegativity of the quadratic form for the negative geometric mean. -/
public lemma negGeometricMean_line_curvature_nonneg {n : Nat} {x z : Fin n → Real}
    (hx : ∀ i, 0 < x i) :
    0 ≤ (1 / (n : Real)) ^ 2 *
        (-(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real)))) *
        ((∑ i, z i / x i) ^ 2 - (n : Real) * ∑ i, (z i / x i) ^ 2) := by
  classical
  set u : Fin n → Real := fun i => z i / x i
  have hsum_le :
      (Finset.univ.sum u) ^ 2 ≤ (n : Real) * Finset.univ.sum (fun i => (u i) ^ 2) :=
    sum_sq_le_n_mul_sum_sq u
  have hbracket :
      (Finset.univ.sum u) ^ 2 - (n : Real) * Finset.univ.sum (fun i => (u i) ^ 2) ≤ 0 := by
    linarith
  have hprod_pos : 0 < Finset.univ.prod (fun i => x i) := by
    refine Finset.prod_pos ?_
    intro i hi
    exact hx i
  have hpos : 0 ≤ (Finset.univ.prod (fun i => x i)) ^ (1 / (n : Real)) := by
    exact le_of_lt (Real.rpow_pos_of_pos hprod_pos (1 / (n : Real)))
  have hg : (-(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real)))) ≤ 0 := by
    simpa using (neg_nonpos.mpr hpos)
  have hnonneg : 0 ≤ (1 / (n : Real)) ^ 2 := by
    simp
  have hmul : 0 ≤
      (-(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real)))) *
        ((Finset.univ.sum u) ^ 2 - (n : Real) * Finset.univ.sum (fun i => (u i) ^ 2)) := by
    exact mul_nonneg_of_nonpos_of_nonpos hg hbracket
  have hmul' :
      0 ≤ (1 / (n : Real)) ^ 2 *
        ((-(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real)))) *
          ((Finset.univ.sum u) ^ 2 - (n : Real) * Finset.univ.sum (fun i => (u i) ^ 2))) := by
    exact mul_nonneg hnonneg hmul
  simpa [u, mul_assoc] using hmul'

end Real
