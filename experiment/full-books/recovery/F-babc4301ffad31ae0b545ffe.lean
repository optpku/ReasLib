import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap06.section01
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_babc4301ffad31ae0b545ffe



section Chap06
section Section01

universe u

open Filter
open scoped Topology
open scoped BigOperators

/-  Definition 6.1.1: A sequence of functions `fₙ : S → ℝ` converges pointwise
to `f : S → ℝ` if for every `x ∈ S`, the real sequence `fₙ x` converges to
`f x` (this is the default meaning of "converges" for sequences of functions
unless specified otherwise). -/

def recovered_0 {S : Type u} (f : ℕ → S → ℝ) (g : S → ℝ) : Prop :=
  ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))

/-  Proposition 6.1.5: A sequence of functions `fₙ : S → ℝ` converges
pointwise to `f : S → ℝ` if and only if for every `x ∈ S` and every `ε > 0`
there exists `N` such that `|fₙ x - f x| < ε` for all `n ≥ N`. -/

example : @recovered_0 = @_root_.pointwiseConverges := rfl
#print axioms recovered_0

theorem recovered_1 {S : Type u} (f : ℕ → S → ℝ)
    (g : S → ℝ) :
    pointwiseConverges f g ↔
      ∀ x : S, ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, |f n x - g x| < ε := by
  first
  | exact _root_.pointwiseConverges_iff_abs_sub_lt
  | solve | apply _root_.pointwiseConverges_iff_abs_sub_lt <;> assumption

#print axioms recovered_1

lemma recovered_2 :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      Tendsto (fun n : ℕ => x ^ (2 * n)) atTop
        (𝓝 (if x = 1 ∨ x = -1 then (1 : ℝ) else 0)) := by
  first
  | exact _root_.pointwiseConverges_pow_even
  | solve | apply _root_.pointwiseConverges_pow_even <;> assumption

#print axioms recovered_2

lemma recovered_3 :
    ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      Tendsto (fun n : ℕ =>
        Finset.sum (Finset.range (n + 1)) (fun k => x ^ k)) atTop
        (𝓝 (1 / (1 - x))) := by
  first
  | exact _root_.tendsto_partialSums_geometric_of_abs_lt_one
  | solve | apply _root_.tendsto_partialSums_geometric_of_abs_lt_one <;> assumption

#print axioms recovered_3

lemma recovered_4 :
    Tendsto (fun n : ℕ => Real.sin ((n : ℝ) * 0)) atTop (𝓝 0) := by
  first
  | exact _root_.tendsto_sin_nat_mul_zero
  | solve | apply _root_.tendsto_sin_nat_mul_zero <;> assumption

#print axioms recovered_4

lemma recovered_5 :
    Tendsto (fun n : ℕ => Real.sin ((n : ℝ) * Real.pi)) atTop (𝓝 0) := by
  first
  | exact _root_.tendsto_sin_nat_mul_pi
  | solve | apply _root_.tendsto_sin_nat_mul_pi <;> assumption

#print axioms recovered_5

lemma recovered_6 {a b : ℝ} (h : a < b) :
    ∃ x ∈ Set.Icc a b, Irrational (x / (2 * Real.pi)) := by
  first
  | exact _root_.exists_irrational_div_two_pi_in_Icc
  | solve | apply _root_.exists_irrational_div_two_pi_in_Icc <;> assumption

#print axioms recovered_6

lemma recovered_7 {x : ℝ}
    (hx : Irrational (x / (2 * Real.pi))) :
    ¬ ∃ l : ℝ, Tendsto (fun n : ℕ => Real.sin ((n : ℝ) * x)) atTop (𝓝 l) := by
  first
  | exact _root_.not_tendsto_sin_nat_mul_of_irrational
  | solve | apply _root_.not_tendsto_sin_nat_mul_of_irrational <;> assumption

#print axioms recovered_7

theorem recovered_8 (a b : ℝ) (h : a < b) :
    ∃ x ∈ Set.Icc a b,
      ¬ ∃ l : ℝ, Tendsto (fun n : ℕ => Real.sin ((n : ℝ) * x)) atTop (𝓝 l) := by
  first
  | exact _root_.exists_nonconvergent_sin_nat_mul
  | solve | apply _root_.exists_nonconvergent_sin_nat_mul <;> assumption

#print axioms recovered_8

def recovered_9 {S : Type u} (f : ℕ → S → ℝ) (g : S → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ x : S, |f n x - g x| < ε

/-  Proposition 6.1.7: If a sequence of functions `fₙ : S → ℝ` converges
uniformly to `f : S → ℝ`, then it converges pointwise to `f`. -/

example : @recovered_9 = @_root_.uniformConverges := rfl
#print axioms recovered_9

theorem uniformConverges.recovered_10 {S : Type u} (f : ℕ → S → ℝ)
    (g : S → ℝ) (h : uniformConverges f g) : pointwiseConverges f g := by
  first
  | exact _root_.uniformConverges.pointwiseConverges
  | solve | apply _root_.uniformConverges.pointwiseConverges <;> assumption

#print axioms uniformConverges.recovered_10

lemma recovered_11 (N : ℕ) :
    ∃ x ∈ Set.Ioo (-1 : ℝ) 1, x ^ (2 * N) > (1 / 2 : ℝ) := by
  first
  | exact _root_.exists_x_pow_even_ge_half
  | solve | apply _root_.exists_x_pow_even_ge_half <;> assumption

#print axioms recovered_11

lemma recovered_12 :
    ¬ uniformConverges
      (fun n : ℕ => fun x : {x // x ∈ Set.Icc (-1 : ℝ) 1} => (x : ℝ) ^ (2 * n))
      (fun x : {x // x ∈ Set.Icc (-1 : ℝ) 1} =>
        if (x : ℝ) = 1 ∨ (x : ℝ) = -1 then (1 : ℝ) else 0) := by
  first
  | exact _root_.not_uniformConverges_pow_even_on_unit_interval
  | solve | apply _root_.not_uniformConverges_pow_even_on_unit_interval <;> assumption

#print axioms recovered_12

lemma recovered_13 {a : ℝ} (ha_pos : 0 < a)
    (ha_lt_one : a < 1) :
    uniformConverges
      (fun n : ℕ => fun x : {x // x ∈ Set.Icc (-a : ℝ) a} => (x : ℝ) ^ (2 * n))
      (fun _ => 0) := by
  first
  | exact _root_.uniformConverges_pow_even_on_subinterval
  | solve | apply _root_.uniformConverges_pow_even_on_subinterval <;> assumption

#print axioms recovered_13

noncomputable def recovered_14 {S : Type u} (A : Set S) (f : S → ℝ) : ℝ :=
  sSup ((fun x => |f x|) '' A)

/-  Proposition 6.1.10: A sequence of bounded functions `fₙ : S → ℝ`
converges uniformly to `f : S → ℝ` if and only if the uniform norms of the
difference `fₙ - f` converge to `0`. -/

example : @recovered_14 = @_root_.uniformNormOn := rfl
#print axioms recovered_14

theorem recovered_15 {S : Type u}
    (f : ℕ → S → ℝ) (g : S → ℝ)
    (hbounded : ∀ n, BddAbove ((fun x => |f n x - g x|) '' (Set.univ : Set S))) :
    uniformConverges f g ↔
      Tendsto (fun n => uniformNormOn (Set.univ : Set S) (fun x => f n x - g x))
        atTop (𝓝 0) := by
  first
  | exact _root_.uniformConverges_iff_uniformNormOn_tendsto_zero
  | solve | apply _root_.uniformConverges_iff_uniformNormOn_tendsto_zero <;> assumption

#print axioms recovered_15

theorem recovered_16 :
    uniformConverges
      (fun n : ℕ => fun x : {x // x ∈ Set.Icc (0 : ℝ) 1} =>
        (((Nat.succ n : ℝ) * (x : ℝ) +
            Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))) /
          (Nat.succ n : ℝ)))
      (fun x : {x // x ∈ Set.Icc (0 : ℝ) 1} => (x : ℝ)) := by
  first
  | exact _root_.uniformConverges_nat_mul_add_sin_div_nat
  | solve | apply _root_.uniformConverges_nat_mul_add_sin_div_nat <;> assumption

#print axioms recovered_16

def recovered_17 {S : Type u} (f : ℕ → S → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N,
    uniformNormOn (Set.univ : Set S) (fun x => f m x - f k x) < ε

/-  Proposition 6.1.13: For bounded functions `fₙ : S → ℝ`, the sequence is
uniformly Cauchy (Cauchy in the uniform norm) if and only if there exists a
function `f : S → ℝ` such that `fₙ` converges uniformly to `f`. -/

example : @recovered_17 = @_root_.uniformlyCauchy := rfl
#print axioms recovered_17

theorem recovered_18 {S : Type u} (f : ℕ → S → ℝ)
    (hbounded : ∀ n, BddAbove ((fun x => |f n x|) '' (Set.univ : Set S))) :
    uniformlyCauchy f ↔ ∃ g : S → ℝ, uniformConverges f g := by
  first
  | exact _root_.uniformlyCauchy_iff_exists_uniformLimit
  | solve | apply _root_.uniformlyCauchy_iff_exists_uniformLimit <;> assumption

#print axioms recovered_18
end Section01
end Chap06



end Recovery_F_babc4301ffad31ae0b545ffe
