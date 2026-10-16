import Lean
import Mathlib
import Analysis2_Tao_2022.Chap04.section04
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a2cd65b88d46f9e529e77be2




section Chap04
section Section04

/-  The Cauchy-product coefficient sequence attached to `c, d : ℕ → ℝ`. -/

def recovered_0 (c d : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), c m * d (n - m)

/-  Helper for Theorem 4.4.1: at any point of `(a-r, a+r)`, the corresponding
power-series terms are absolutely summable. -/

example : @recovered_0 = @_root_.cauchyProductCoeff := rfl
#print axioms recovered_0

lemma recovered_1
    {a r x : ℝ} (c : ℕ → ℝ)
    (hc :
      ∀ y (hy : y ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (y - a) ^ n))
    (hx : x ∈ Set.Ioo (a - r) (a + r)) :
    Summable (fun n : ℕ => |c n * (x - a) ^ n|) := by
  first
  | exact _root_.helperForTheorem_4_4_1_absSummable_seriesTerm_at_point
  | solve | apply _root_.helperForTheorem_4_4_1_absSummable_seriesTerm_at_point <;> assumption

#print axioms recovered_1

lemma recovered_2
    (c d : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (c k * t ^ k) * (d (n - k) * t ^ (n - k))) =
      cauchyProductCoeff c d n * t ^ n := by
  first
  | exact _root_.helperForTheorem_4_4_1_cauchyInnerSum_rewrite
  | solve | apply _root_.helperForTheorem_4_4_1_cauchyInnerSum_rewrite <;> assumption

#print axioms recovered_2

lemma recovered_3
    {a r x : ℝ} (hr : 0 < r)
    (f g : Set.Ioo (a - r) (a + r) → ℝ)
    (c d : ℕ → ℝ)
    (hf_series :
      ∀ y (hy : y ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (y - a) ^ n) ∧
          f ⟨y, hy⟩ = ∑' n : ℕ, c n * (y - a) ^ n)
    (hg_series :
      ∀ y (hy : y ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => d n * (y - a) ^ n) ∧
          g ⟨y, hy⟩ = ∑' n : ℕ, d n * (y - a) ^ n)
    (hx : x ∈ Set.Ioo (a - r) (a + r)) :
    f ⟨x, hx⟩ * g ⟨x, hx⟩ =
      ∑' n : ℕ, cauchyProductCoeff c d n * (x - a) ^ n := by
  first
  | exact _root_.helperForTheorem_4_4_1_pointwise_product_eq_tsum
  | solve | apply _root_.helperForTheorem_4_4_1_pointwise_product_eq_tsum <;> assumption

#print axioms recovered_3

theorem recovered_4
    {a r : ℝ} (hr : 0 < r)
    (f g : Set.Ioo (a - r) (a + r) → ℝ)
    (hf_analytic : IsRealAnalyticOn (Set.Ioo (a - r) (a + r)) f)
    (hg_analytic : IsRealAnalyticOn (Set.Ioo (a - r) (a + r)) g)
    (c d : ℕ → ℝ)
    (hf_series :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n)
    (hg_series :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => d n * (x - a) ^ n) ∧
          g ⟨x, hx⟩ = ∑' n : ℕ, d n * (x - a) ^ n) :
    IsRealAnalyticOn (Set.Ioo (a - r) (a + r)) (fun x => f x * g x) ∧
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        f ⟨x, hx⟩ * g ⟨x, hx⟩ =
          ∑' n : ℕ, cauchyProductCoeff c d n * (x - a) ^ n := by
  first
  | exact _root_.realAnalyticOnInterval_mul_eq_cauchyProduct
  | solve | apply _root_.realAnalyticOnInterval_mul_eq_cauchyProduct <;> assumption

#print axioms recovered_4
end Section04
end Chap04



end Recovery_F_a2cd65b88d46f9e529e77be2
