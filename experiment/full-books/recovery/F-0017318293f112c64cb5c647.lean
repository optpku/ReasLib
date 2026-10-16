import Lean
import Mathlib
import Analysis2_Tao_2022.Chap04.section02_part4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0017318293f112c64cb5c647




open Classical

section Chap04
section Section02

/-  Proposition 4.2.13: assume the hypotheses and notation of the shifted
power-series setup centered at `a`, and let
`d m = ∑' n, ((n+m)!/(m!n!)) * (b-a)^n * c (n+m)`, with this defining series
convergent for each `m`.
Then for every `ε` with `0 < ε < s`, there exists `C > 0` such that
`|d m| ≤ C * (s - ε)^{-m}` for all integers `m ≥ 0` (encoded as `m : ℕ`). -/

theorem recovered_0
    {E : Set ℝ} (a : E) (f : E → ℝ)
    (hanalytic : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    {b s : ℝ} (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r))
    (d : ℕ → ℝ)
    (hdSummable :
      ∀ m : ℕ,
        Summable
          (fun n : ℕ =>
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m)))
    (hd :
      ∀ m : ℕ,
        d m =
          ∑' n : ℕ,
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m))
    (ε : ℝ) (hε0 : 0 < ε) (hεs : ε < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, |d m| ≤ C * ((s - ε)⁻¹) ^ m := by
  exact _root_.shifted_coefficients_norm_le_of_subradius a f hanalytic hr c hI hsummable hpowerSeries (b := b) (s := s) hs hsub d hdSummable hd ε hε0 hεs

#print axioms recovered_0

lemma recovered_1
    {b s x : ℝ} (hs : 0 < s)
    (hx : x ∈ Set.Ioo (b - s) (b + s)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < s ∧ |x - b| < s - ε := by
  first
  | exact _root_.helperForProposition_4_2_14_exists_subradius_gap_at_point
  | solve | apply _root_.helperForProposition_4_2_14_exists_subradius_gap_at_point <;> assumption

#print axioms recovered_1

lemma recovered_2
    {E : Set ℝ} (a : E) (f : E → ℝ)
    (hanalytic : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    {b s : ℝ} (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r))
    (d : ℕ → ℝ)
    (hdSummable :
      ∀ m : ℕ,
        Summable
          (fun n : ℕ =>
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m)))
    (hd :
      ∀ m : ℕ,
        d m =
          ∑' n : ℕ,
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m)) :
    ∀ x (hx : x ∈ Set.Ioo (b - s) (b + s)),
      Summable (fun m : ℕ => |d m * (x - b) ^ m|) := by
  exact _root_.helperForProposition_4_2_14_absSummable_shifted_series_at_point a f hanalytic hr c hI hsummable hpowerSeries (b := b) (s := s) hs hsub d hdSummable hd

#print axioms recovered_2

lemma recovered_3
    {E : Set ℝ} (a : E) (f : E → ℝ)
    (hanalytic : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    {b s : ℝ} (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r))
    (x : ℝ) (hx : x ∈ Set.Ioo (b - s) (b + s)) :
    f ⟨x, hI (hsub hx)⟩ =
      ∑' n : ℕ,
        Finset.sum (Finset.range (n + 1)) (fun m =>
          ((Nat.factorial n : ℝ) /
                ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ))) *
              (b - (a : ℝ)) ^ (n - m) * c n * (x - b) ^ m) := by
  first
  | exact _root_.helperForProposition_4_2_14_expand_original_series_termwise
  | solve | apply _root_.helperForProposition_4_2_14_expand_original_series_termwise <;> assumption

#print axioms recovered_3

lemma recovered_4
    {E : Set ℝ} (a : E) (f : E → ℝ)
    (hanalytic : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    {b s : ℝ} (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r))
    (d : ℕ → ℝ)
    (hdSummable :
      ∀ m : ℕ,
        Summable
          (fun n : ℕ =>
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m)))
    (hd :
      ∀ m : ℕ,
        d m =
          ∑' n : ℕ,
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m))
    (x : ℝ) (m : ℕ) :
    (∑' n : ℕ,
        (((Nat.factorial (n + m) : ℝ) /
              ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
            (b - (a : ℝ)) ^ n * c (n + m)) *
          (x - b) ^ m) =
      d m * (x - b) ^ m := by
  exact _root_.helperForProposition_4_2_14_row_tsum_eq_d_times_shiftedPower a f hanalytic hr c hI hsummable hpowerSeries (b := b) (s := s) hs hsub d hdSummable hd x m

#print axioms recovered_4

lemma recovered_5
    (K : ℕ → ℕ → ℝ)
    (hK : Summable (fun p : ℕ × ℕ => K p.1 p.2)) :
    (∑' n : ℕ, Finset.sum (Finset.range (n + 1)) (fun m => K m (n - m))) =
      ∑' p : ℕ × ℕ, K p.1 p.2 := by
  first
  | exact _root_.helperForProposition_4_2_14_triangular_reindex_tsum_via_prod
  | solve | apply _root_.helperForProposition_4_2_14_triangular_reindex_tsum_via_prod <;> assumption

#print axioms recovered_5

lemma recovered_6
    (K : ℕ → ℕ → ℝ) (d : ℕ → ℝ) (x b : ℝ)
    (hK : Summable (fun p : ℕ × ℕ => K p.1 p.2))
    (hRows : ∀ m : ℕ, (∑' n : ℕ, K m n) = d m * (x - b) ^ m) :
    (∑' p : ℕ × ℕ, K p.1 p.2) = ∑' m : ℕ, d m * (x - b) ^ m := by
  first
  | exact _root_.helperForProposition_4_2_14_prod_rows_to_shifted_coeff_tsum
  | solve | apply _root_.helperForProposition_4_2_14_prod_rows_to_shifted_coeff_tsum <;> assumption

#print axioms recovered_6

lemma recovered_7
    {E : Set ℝ} (a : E) (f : E → ℝ)
    (hanalytic : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    {b s : ℝ} (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r))
    (x : ℝ) (hx : x ∈ Set.Ioo (b - s) (b + s)) :
    Summable
      (fun p : ℕ × ℕ =>
        ((Nat.factorial (p.1 + p.2) : ℝ) /
              ((Nat.factorial p.1 : ℝ) * (Nat.factorial p.2 : ℝ))) *
            (b - (a : ℝ)) ^ p.2 * c (p.1 + p.2) * (x - b) ^ p.1) := by
  exact _root_.helperForProposition_4_2_14_summable_prod_shifted_kernel_at_point a f hanalytic hr c hI hsummable hpowerSeries (b := b) (s := s) hs hsub x hx

#print axioms recovered_7

lemma recovered_8
    {E : Set ℝ} (a : E) (f : E → ℝ)
    (hanalytic : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    {b s : ℝ} (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r))
    (d : ℕ → ℝ)
    (hdSummable :
      ∀ m : ℕ,
        Summable
          (fun n : ℕ =>
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m)))
    (hd :
      ∀ m : ℕ,
        d m =
          ∑' n : ℕ,
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m))
    (x : ℝ) (hx : x ∈ Set.Ioo (b - s) (b + s)) :
    (∑' n : ℕ,
        Finset.sum (Finset.range (n + 1)) (fun m =>
          ((Nat.factorial n : ℝ) /
                ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ))) *
              (b - (a : ℝ)) ^ (n - m) * c n * (x - b) ^ m)) =
      ∑' m : ℕ, d m * (x - b) ^ m := by
  exact _root_.helperForProposition_4_2_14_triangular_tsum_to_shifted_coeff_tsum a f hanalytic hr c hI hsummable hpowerSeries (b := b) (s := s) hs hsub d hdSummable hd x hx

#print axioms recovered_8

theorem recovered_9
    {E : Set ℝ} (a : E) (f : E → ℝ)
    (hanalytic : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    {b s : ℝ} (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r))
    (d : ℕ → ℝ)
    (hdSummable :
      ∀ m : ℕ,
        Summable
          (fun n : ℕ =>
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m)))
    (hd :
      ∀ m : ℕ,
        d m =
          ∑' n : ℕ,
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m)) :
    ∀ x (hx : x ∈ Set.Ioo (b - s) (b + s)),
      Summable (fun m : ℕ => |d m * (x - b) ^ m|) ∧
        f ⟨x, hI (hsub hx)⟩ =
          ∑' m : ℕ, d m * (x - b) ^ m := by
  first
  | exact _root_.shifted_powerSeries_absConvergent_and_eq_on_interval
  | solve | apply _root_.shifted_powerSeries_absConvergent_and_eq_on_interval <;> assumption

#print axioms recovered_9

theorem recovered_10
    {E : Set ℝ} (a : E) (f : E → ℝ)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n) :
    ∀ b (hb : b ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
      IsRealAnalyticAt E f ⟨b, hI hb⟩ := by
  first
  | exact _root_.realAnalyticAt_every_point_of_localPowerSeriesInterval
  | solve | apply _root_.realAnalyticAt_every_point_of_localPowerSeriesInterval <;> assumption

#print axioms recovered_10
end Section02
end Chap04



end Recovery_F_0017318293f112c64cb5c647
