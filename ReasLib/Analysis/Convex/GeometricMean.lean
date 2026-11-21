module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

end Real
