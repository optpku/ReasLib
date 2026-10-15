import Lean
import Mathlib
import Analysis2_Tao_2022.Chap04.section02_part1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2217c4ce74c84b3f4946ece9



open Classical

section Chap04
section Section02

/-  Definition 4.2.1 (Real analytic at a point): let `E ⊆ ℝ`, `f : E → ℝ`, and `a ∈ E` be an interior point of `E`. The function `f` is real analytic at `a` if there exist `r > 0` and coefficients `c : ℕ → ℝ` such that `(a-r, a+r) ⊆ E`, the power series `∑ c n (x-a)^n` converges for every `x ∈ (a-r, a+r)` (encoding radius of convergence at least `r`), and `f x` equals that series on `(a-r, a+r)`. -/

def recovered_0 (E : Set ℝ) (f : E → ℝ) (a : E) : Prop :=
  (a : ℝ) ∈ interior E ∧
    ∃ r : ℝ, 0 < r ∧
        ∃ hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E,
        ∃ c : ℕ → ℝ,
          (∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
            Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n)) ∧
          ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
            f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n

/-  A function on `E` is real analytic on `E` when `E` is open and the function is real analytic at each point of `E`. -/

example : @recovered_0 = @_root_.IsRealAnalyticAt := rfl
#print axioms recovered_0

def recovered_1 (E : Set ℝ) (f : E → ℝ) : Prop :=
  IsOpen E ∧ ∀ a : E, IsRealAnalyticAt E f a

/-  A set of real numbers has no isolated points if every `x ∈ E` is a limit point of `E`. -/

example : @recovered_1 = @_root_.IsRealAnalyticOn := rfl
#print axioms recovered_1

def recovered_2 (E : Set ℝ) : Prop :=
  ∀ x ∈ E, x ∈ closure (E \ {x})

/-  Canonical extension of `f : E → ℝ` to `ℝ`, taking value `0` off `E`. -/

example : @recovered_2 = @_root_.HasNoIsolatedPoints := rfl
#print axioms recovered_2

noncomputable def recovered_3 (E : Set ℝ) (f : E → ℝ) : ℝ → ℝ :=
  fun x => if hx : x ∈ E then f ⟨x, hx⟩ else 0

/-  The first derivative `f' : E → ℝ`, defined by the within-set derivative on `E`. -/

example : @recovered_3 = @_root_.SubtypeExtension := rfl
#print axioms recovered_3

noncomputable def recovered_4 (E : Set ℝ) (f : E → ℝ) : E → ℝ :=
  fun x => derivWithin (SubtypeExtension E f) E x

/-  Iterated derivatives on `E`: `f^(0)=f` and `f^(n+1)` is the first derivative of `f^(n)`. -/

example : @recovered_4 = @_root_.FirstDerivativeSub := rfl
#print axioms recovered_4

noncomputable def recovered_5 (E : Set ℝ) (f : E → ℝ) : ℕ → E → ℝ
  | 0 => f
  | n + 1 => FirstDerivativeSub E (IteratedDerivativeSub E f n)

/-  A function `f : E → ℝ` is once differentiable on `E` when it is differentiable within `E` at every point of `E`. -/

example : @recovered_5 = @_root_.IteratedDerivativeSub := by
  funext E f n
  cases n <;> rfl
#print axioms recovered_5

def recovered_6 (E : Set ℝ) (f : E → ℝ) : Prop :=
  ∀ x : E, DifferentiableWithinAt ℝ (SubtypeExtension E f) E (x : ℝ)

/-  Definition 4.2.2 (`k`-times differentiability on a set).

(i) once differentiable means differentiable at every point of `E`;
(ii) for `k ≥ 2`, `k`-times differentiable is defined recursively via the derivative;
(iii) iterated derivatives are `f^(0)=f`, `f^(1)=f'`, `f^(k)=((f^(k-1))')`;
(iv) infinitely differentiable (smooth) means `k`-times differentiable for every `k ≥ 0`.

The standing hypothesis that every point of `E` is a limit point of `E` is recorded by
`HasNoIsolatedPoints E` as part of the definition.
-/

example : @recovered_6 = @_root_.IsOnceDifferentiableSub := rfl
#print axioms recovered_6

def recovered_7 (E : Set ℝ) (f : E → ℝ) : ℕ → Prop :=
  fun k =>
    HasNoIsolatedPoints E ∧
      Nat.rec (motive := fun _ => Prop) True
        (fun n ih => IsOnceDifferentiableSub E (IteratedDerivativeSub E f n) ∧ ih) k

/-  A function on `E` is smooth when it is `k`-times differentiable for every `k : ℕ`. -/

example : @recovered_7 = @_root_.IsKTimesDifferentiableSub := rfl
#print axioms recovered_7

def recovered_8 (E : Set ℝ) (f : E → ℝ) : Prop :=
  ∀ k : ℕ, IsKTimesDifferentiableSub E f k

/-  The function `x ↦ |x|^3` on `ℝ`. -/

example : @recovered_8 = @_root_.IsSmoothSub := rfl
#print axioms recovered_8

def recovered_9 : ℝ → ℝ :=
  fun x => |x| ^ (3 : ℕ)

/-  Helper for Proposition 4.2.1: rewrite `absCube` using real powers. -/

example : @recovered_9 = @_root_.absCube := rfl
#print axioms recovered_9

lemma recovered_10 :
    absCube = fun x : ℝ => |x| ^ (3 : ℝ) := by
  first
  | exact _root_.helperForProposition_4_2_1_absCube_eq_absRpowThree
  | solve | apply _root_.helperForProposition_4_2_1_absCube_eq_absRpowThree <;> assumption

#print axioms recovered_10

lemma recovered_11 (x : ℝ) :
    HasDerivAt absCube (3 * x * |x|) x := by
  first
  | exact _root_.helperForProposition_4_2_1_hasDerivAt_absCube
  | solve | apply _root_.helperForProposition_4_2_1_hasDerivAt_absCube <;> assumption

#print axioms recovered_11

lemma recovered_12 (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * |y|) (2 * |x|) x := by
  first
  | exact _root_.helperForProposition_4_2_1_hasDerivAt_xMulAbs
  | solve | apply _root_.helperForProposition_4_2_1_hasDerivAt_xMulAbs <;> assumption

#print axioms recovered_12

lemma recovered_13 (x : ℝ) :
    HasDerivAt (deriv absCube) (6 * |x|) x := by
  first
  | exact _root_.helperForProposition_4_2_1_hasDerivAt_derivAbsCube
  | solve | apply _root_.helperForProposition_4_2_1_hasDerivAt_derivAbsCube <;> assumption

#print axioms recovered_13

lemma recovered_14 :
    ¬DifferentiableAt ℝ (fun x : ℝ => 6 * |x|) 0 := by
  first
  | exact _root_.helperForProposition_4_2_1_notDifferentiableAt_zero_secondDeriv
  | solve | apply _root_.helperForProposition_4_2_1_notDifferentiableAt_zero_secondDeriv <;> assumption

#print axioms recovered_14

theorem recovered_15 :
    Differentiable ℝ absCube ∧
      Differentiable ℝ (deriv absCube) ∧
        (∀ x : ℝ, deriv absCube x = 3 * x * |x|) ∧
          (∀ x : ℝ, deriv (deriv absCube) x = 6 * |x|) ∧
            ¬DifferentiableAt ℝ (deriv (deriv absCube)) 0 := by
  first
  | exact _root_.absCube_twiceDifferentiable_and_not_threeTimesDifferentiableAt_zero
  | solve | apply _root_.absCube_twiceDifferentiable_and_not_threeTimesDifferentiableAt_zero <;> assumption

#print axioms recovered_15

lemma recovered_16 (a r : ℝ) :
    HasNoIsolatedPoints (Set.Ioo (a - r) (a + r)) := by
  first
  | exact _root_.helperForProposition_4_2_2_interval_hasNoIsolatedPoints
  | solve | apply _root_.helperForProposition_4_2_2_interval_hasNoIsolatedPoints <;> assumption

#print axioms recovered_16

lemma recovered_17
    (c : ℕ → ℝ) (a x : ℝ) :
    (fun n : ℕ =>
      c (n + 0) *
        ((Nat.factorial (n + 0) : ℝ) / (Nat.factorial n : ℝ)) *
          (x - a) ^ n) =
      (fun n : ℕ => c n * (x - a) ^ n) := by
  first
  | exact _root_.helperForProposition_4_2_2_kZero_seriesTerm_eq
  | solve | apply _root_.helperForProposition_4_2_2_kZero_seriesTerm_eq <;> assumption

#print axioms recovered_17

lemma recovered_18
    {a r : ℝ} (f : Set.Ioo (a - r) (a + r) → ℝ) (c : ℕ → ℝ)
    (hc :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) :
    ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
      Summable
          (fun n : ℕ =>
            c (n + 0) *
              ((Nat.factorial (n + 0) : ℝ) / (Nat.factorial n : ℝ)) *
                (x - a) ^ n) ∧
        IteratedDerivativeSub (Set.Ioo (a - r) (a + r)) f 0 ⟨x, hx⟩ =
          ∑' n : ℕ,
            c (n + 0) *
              ((Nat.factorial (n + 0) : ℝ) / (Nat.factorial n : ℝ)) *
                (x - a) ^ n := by
  first
  | exact _root_.helperForProposition_4_2_2_seriesFormula_kZero
  | solve | apply _root_.helperForProposition_4_2_2_seriesFormula_kZero <;> assumption

#print axioms recovered_18

lemma recovered_19
    (E : Set ℝ) (f : E → ℝ) :
    ∀ k x (hx : x ∈ E),
      IteratedDerivativeSub E f k ⟨x, hx⟩ =
        iteratedDerivWithin k (SubtypeExtension E f) E x := by
  first
  | exact _root_.helperForProposition_4_2_2_iteratedDerivativeSub_eq_iteratedDerivWithin
  | solve | apply _root_.helperForProposition_4_2_2_iteratedDerivativeSub_eq_iteratedDerivWithin <;> assumption

#print axioms recovered_19

lemma recovered_20
    {E : Set ℝ} (f : E → ℝ)
    (hcont : ContDiffOn ℝ ⊤ (SubtypeExtension E f) E)
    (hunique : UniqueDiffOn ℝ E) :
    ∀ n : ℕ, IsOnceDifferentiableSub E (IteratedDerivativeSub E f n) := by
  first
  | exact _root_.helperForProposition_4_2_2_isOnceDifferentiableSub_of_contDiffOn
  | solve | apply _root_.helperForProposition_4_2_2_isOnceDifferentiableSub_of_contDiffOn <;> assumption

#print axioms recovered_20

lemma recovered_21
    {E : Set ℝ} (f : E → ℝ) (hNoIso : HasNoIsolatedPoints E)
    (hOnce : ∀ n : ℕ, IsOnceDifferentiableSub E (IteratedDerivativeSub E f n)) :
    ∀ k : ℕ, IsKTimesDifferentiableSub E f k := by
  first
  | exact _root_.isKTimesDifferentiableSub_of_allOnceDifferentiable
  | solve | apply _root_.isKTimesDifferentiableSub_of_allOnceDifferentiable <;> assumption

#print axioms recovered_21

lemma recovered_22
    {a r : ℝ} (hr : 0 < r) (f : Set.Ioo (a - r) (a + r) → ℝ) (c : ℕ → ℝ)
    (hc :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) :
    HasFPowerSeriesWithinOnBall
      (SubtypeExtension (Set.Ioo (a - r) (a + r)) f)
      (FormalMultilinearSeries.ofScalars ℝ c)
      (Set.Ioo (a - r) (a + r)) a (ENNReal.ofReal r) := by
  first
  | exact _root_.helperForProposition_4_2_2_hasFPowerSeriesWithinOnBall_of_seriesData
  | solve | apply _root_.helperForProposition_4_2_2_hasFPowerSeriesWithinOnBall_of_seriesData <;> assumption

#print axioms recovered_22

lemma recovered_23
    (c : ℕ → ℝ) (k n : ℕ) :
    (((FormalMultilinearSeries.ofScalars ℝ c).iteratedFDerivSeries (k + 1)).coeff n)
      (fun _ : Fin (k + 1) => (1 : ℝ))
      =
    (n + 1 : ℝ) *
      (((FormalMultilinearSeries.ofScalars ℝ c).iteratedFDerivSeries k).coeff (n + 1))
        (fun _ : Fin k => (1 : ℝ)) := by
  first
  | exact _root_.helperForProposition_4_2_2_iteratedFDerivSeriesCoeffOnes_step
  | solve | apply _root_.helperForProposition_4_2_2_iteratedFDerivSeriesCoeffOnes_step <;> assumption

#print axioms recovered_23

lemma recovered_24
    (c : ℕ → ℝ) (k n : ℕ) :
    (((FormalMultilinearSeries.ofScalars ℝ c).iteratedFDerivSeries k).coeff n)
      (fun _ : Fin k => (1 : ℝ))
      =
    c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) := by
  first
  | exact _root_.helperForProposition_4_2_2_iteratedFDerivSeriesCoeffOnes_closedForm
  | solve | apply _root_.helperForProposition_4_2_2_iteratedFDerivSeriesCoeffOnes_closedForm <;> assumption

#print axioms recovered_24

lemma recovered_25
    (c : ℕ → ℝ) (k n : ℕ) (y : ℝ) :
    (((FormalMultilinearSeries.ofScalars ℝ c).iteratedFDerivSeries k n)
      (fun _ : Fin n => y))
      (fun _ : Fin k => (1 : ℝ))
      = c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) * y ^ n := by
  first
  | exact _root_.helperForProposition_4_2_2_iteratedFDerivSeries_term_formula
  | solve | apply _root_.helperForProposition_4_2_2_iteratedFDerivSeries_term_formula <;> assumption

#print axioms recovered_25

lemma recovered_26
    {a r : ℝ} (hr : 0 < r) (f : Set.Ioo (a - r) (a + r) → ℝ) (c : ℕ → ℝ)
    (hc :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) :
    ∀ k x (hx : x ∈ Set.Ioo (a - r) (a + r)),
      Summable
          (fun n : ℕ =>
            c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) * (x - a) ^ n) ∧
        iteratedDerivWithin k (SubtypeExtension (Set.Ioo (a - r) (a + r)) f)
          (Set.Ioo (a - r) (a + r)) x =
          ∑' n : ℕ,
            c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) * (x - a) ^ n := by
  first
  | exact _root_.helperForProposition_4_2_2_iteratedDerivWithin_series_formula
  | solve | apply _root_.helperForProposition_4_2_2_iteratedDerivWithin_series_formula <;> assumption

#print axioms recovered_26

lemma recovered_27
    {a r : ℝ} (hr : 0 < r) (f : Set.Ioo (a - r) (a + r) → ℝ) (c : ℕ → ℝ)
    (hc :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) :
    ∀ n : ℕ,
      IsOnceDifferentiableSub (Set.Ioo (a - r) (a + r))
        (IteratedDerivativeSub (Set.Ioo (a - r) (a + r)) f n) := by
  first
  | exact _root_.helperForProposition_4_2_2_onceDifferentiable_all_orders_of_analytic
  | solve | apply _root_.helperForProposition_4_2_2_onceDifferentiable_all_orders_of_analytic <;> assumption

#print axioms recovered_27

theorem recovered_28
    {a r : ℝ} (hr : 0 < r) (f : Set.Ioo (a - r) (a + r) → ℝ)
    (hseries :
      ∃ c : ℕ → ℝ,
        ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
          Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
            f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) :
    ∃ c : ℕ → ℝ,
      (∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) ∧
      ∀ k : ℕ,
        IsKTimesDifferentiableSub (Set.Ioo (a - r) (a + r)) f k ∧
          ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
            Summable
              (fun n : ℕ =>
                c (n + k) *
                  ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) *
                    (x - a) ^ n) ∧
              IteratedDerivativeSub (Set.Ioo (a - r) (a + r)) f k ⟨x, hx⟩ =
                ∑' n : ℕ,
                  c (n + k) *
                    ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) *
                      (x - a) ^ n := by
  first
  | exact _root_.realAnalyticOnInterval_iteratedDerivative_eq_powerSeries
  | solve | apply _root_.realAnalyticOnInterval_iteratedDerivative_eq_powerSeries <;> assumption

#print axioms recovered_28
end Section02
end Chap04



end Recovery_F_2217c4ce74c84b3f4946ece9
