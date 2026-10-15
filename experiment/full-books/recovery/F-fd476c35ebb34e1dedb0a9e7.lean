import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap03.section05
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_fd476c35ebb34e1dedb0a9e7



open Filter

section Chap03
section Section05

/-  Definition 3.5.1. `∞` is a cluster point of `S ⊆ ℝ` if for every real `M` there exists
`x ∈ S` with `x ≥ M`; similarly `-∞` is a cluster point if for every `M` there is `x ∈ S` with
`x ≤ M`. For a function `f : S → ℝ` with `∞` (resp. `-∞`) a cluster point of `S`, the limit
`lim_{x → ∞} f = L` (resp. `lim_{x → -∞} f = L`) means that for every `ε > 0` there exists
`M ∈ ℝ` such that for all `x ∈ S` with `x ≥ M` (resp. `x ≤ M`) one has `|f x - L| < ε`. -/

def recovered_0 (S : Set ℝ) : Prop :=
  ∀ M : ℝ, ∃ x ∈ S, M ≤ x

/-  Definition 3.5.1. `-∞` is a cluster point of `S ⊆ ℝ` if every real bound is exceeded below
by some `x ∈ S`. -/

example : @recovered_0 = @_root_.book_clusterPoint_atTop := rfl
#print axioms recovered_0

def recovered_1 (S : Set ℝ) : Prop :=
  ∀ M : ℝ, ∃ x ∈ S, x ≤ M

/-  The book notion that `∞` is a cluster point of a subset of `ℝ` is equivalent to the set being
unbounded above. -/

example : @recovered_1 = @_root_.book_clusterPoint_atBot := rfl
#print axioms recovered_1

lemma recovered_2 {S : Set ℝ} :
    book_clusterPoint_atTop S ↔ ¬ BddAbove S := by
  first
  | exact _root_.book_clusterPoint_atTop_iff_not_bddAbove
  | solve | apply _root_.book_clusterPoint_atTop_iff_not_bddAbove <;> assumption

#print axioms recovered_2

lemma recovered_3 {S : Set ℝ} :
    book_clusterPoint_atBot S ↔ ¬ BddBelow S := by
  first
  | exact _root_.book_clusterPoint_atBot_iff_not_bddBelow
  | solve | apply _root_.book_clusterPoint_atBot_iff_not_bddBelow <;> assumption

#print axioms recovered_3

def recovered_4 (S : Set ℝ) (f : S → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ M : ℝ, ∀ x : S, M ≤ (x : ℝ) → |f x - L| < ε

/-  Definition 3.5.1. A function `f : S → ℝ` converges to `L` as `x → -∞` if for every `ε > 0`
there exists `M ∈ ℝ` such that whenever `x ∈ S` satisfies `x ≤ M`, then `|f x - L| < ε`. -/

example : @recovered_4 = @_root_.book_tendsto_atTop := rfl
#print axioms recovered_4

def recovered_5 (S : Set ℝ) (f : S → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ M : ℝ, ∀ x : S, (x : ℝ) ≤ M → |f x - L| < ε

/-  Assuming `∞` is a cluster point of `S`, the book limit at `∞` coincides with the standard
`Tendsto` formulation along `Filter.atTop` for functions on the subtype domain. -/

example : @recovered_5 = @_root_.book_tendsto_atBot := rfl
#print axioms recovered_5

lemma recovered_6 {S : Set ℝ} {f : S → ℝ} {L : ℝ}
    (hS : book_clusterPoint_atTop S) :
    book_tendsto_atTop S f L ↔ Tendsto f atTop (nhds L) := by
  first
  | exact _root_.book_tendsto_atTop_iff_tendsto
  | solve | apply _root_.book_tendsto_atTop_iff_tendsto <;> assumption

#print axioms recovered_6

lemma recovered_7 {S : Set ℝ} {f : S → ℝ} {L : ℝ}
    (hS : book_clusterPoint_atBot S) :
    book_tendsto_atBot S f L ↔ Tendsto f atBot (nhds L) := by
  first
  | exact _root_.book_tendsto_atBot_iff_tendsto
  | solve | apply _root_.book_tendsto_atBot_iff_tendsto <;> assumption

#print axioms recovered_7

lemma recovered_8 {S : Set ℝ} {f : S → ℝ} {L₁ L₂ : ℝ}
    (hS : book_clusterPoint_atTop S)
    (h₁ : book_tendsto_atTop S f L₁) (h₂ : book_tendsto_atTop S f L₂) : L₁ = L₂ := by
  first
  | exact _root_.limit_atTop_unique
  | solve | apply _root_.limit_atTop_unique <;> assumption

#print axioms recovered_8

lemma recovered_9 {S : Set ℝ} {f : S → ℝ} {L₁ L₂ : ℝ}
    (hS : book_clusterPoint_atBot S)
    (h₁ : book_tendsto_atBot S f L₁) (h₂ : book_tendsto_atBot S f L₂) : L₁ = L₂ := by
  first
  | exact _root_.limit_atBot_unique
  | solve | apply _root_.limit_atBot_unique <;> assumption

#print axioms recovered_9

lemma recovered_10 :
    Tendsto (fun x : ℝ => (1 : ℝ) / (|x| + 1)) atTop (nhds 0) ∧
      Tendsto (fun x : ℝ => (1 : ℝ) / (|x| + 1)) atBot (nhds 0) := by
  first
  | exact _root_.example_3_5_3
  | solve | apply _root_.example_3_5_3 <;> assumption

#print axioms recovered_10

lemma recovered_11 (c : ℝ) :
    Tendsto (fun n : ℕ => (2 : ℝ) * (n : ℝ) + c) atTop atTop := by
  first
  | exact _root_.tendsto_linear_shift_atTop
  | solve | apply _root_.tendsto_linear_shift_atTop <;> assumption

#print axioms recovered_11

lemma recovered_12 (n : ℕ) :
    Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 1 / 2)) = 1 := by
  first
  | exact _root_.sin_pi_two_n_add_half
  | solve | apply _root_.sin_pi_two_n_add_half <;> assumption

#print axioms recovered_12

lemma recovered_13 (n : ℕ) :
    Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 3 / 2)) = -1 := by
  first
  | exact _root_.sin_pi_two_n_add_three_halves
  | solve | apply _root_.sin_pi_two_n_add_three_halves <;> assumption

#print axioms recovered_13

lemma recovered_14 :
    ¬ ∃ L : ℝ, Tendsto (fun x : ℝ => Real.sin (Real.pi * x)) atTop (nhds L) := by
  first
  | exact _root_.example_3_5_4_limit_does_not_exist
  | solve | apply _root_.example_3_5_4_limit_does_not_exist <;> assumption

#print axioms recovered_14

lemma recovered_15 :
    Tendsto (fun n : ℕ => Real.sin (Real.pi * n)) atTop (nhds 0) := by
  first
  | exact _root_.example_3_5_4_sequence_limit
  | solve | apply _root_.example_3_5_4_sequence_limit <;> assumption

#print axioms recovered_15

lemma recovered_16 {S : Set ℝ} {f : S → ℝ} {L : ℝ}
    (_hS : book_clusterPoint_atTop S) :
    book_tendsto_atTop S f L ↔
      ∀ x : ℕ → S, Tendsto (fun n => (x n : ℝ)) atTop atTop →
        Tendsto (fun n => f (x n)) atTop (nhds L) := by
  first
  | exact _root_.lemma_3_5_5
  | solve | apply _root_.lemma_3_5_5 <;> assumption

#print axioms recovered_16

def recovered_17 (S : Set ℝ) (f : S → ℝ) : Prop :=
  ∀ N : ℝ, ∃ M : ℝ, ∀ x : S, M ≤ (x : ℝ) → N < f x

/-  The book notion that a function diverges to `∞` agrees with the standard `Tendsto` formulation
to the filter `atTop` on `ℝ`. -/

example : @recovered_17 = @_root_.book_tendsto_atTop_top := rfl
#print axioms recovered_17

lemma recovered_18 {S : Set ℝ} {f : S → ℝ}
    (hS : book_clusterPoint_atTop S) :
    book_tendsto_atTop_top S f ↔ Tendsto f atTop (atTop : Filter ℝ) := by
  first
  | exact _root_.book_tendsto_atTop_top_iff_tendsto
  | solve | apply _root_.book_tendsto_atTop_top_iff_tendsto <;> assumption

#print axioms recovered_18

lemma recovered_19 {x : ℝ} (hx : 1 ≤ x) :
    (1 + x ^ 2) / (1 + x) ≥ x / 2 := by
  first
  | exact _root_.example_3_5_7_lower_bound
  | solve | apply _root_.example_3_5_7_lower_bound <;> assumption

#print axioms recovered_19

lemma recovered_20 (N : ℝ) :
    (∀ᶠ x : ℝ in atTop, N < x / 2) := by
  first
  | exact _root_.example_3_5_7_half_eventually
  | solve | apply _root_.example_3_5_7_half_eventually <;> assumption

#print axioms recovered_20

lemma recovered_21 :
    Tendsto (fun x : ℝ => (1 + x ^ 2) / (1 + x)) atTop (atTop : Filter ℝ) := by
  first
  | exact _root_.example_3_5_7
  | solve | apply _root_.example_3_5_7 <;> assumption

#print axioms recovered_21

lemma recovered_22 {A B : Set ℝ} {f : ℝ → ℝ} {g : ℝ → EReal}
    {a b : ℝ} {c : EReal}
    (_ha : ClusterPt a (Filter.principal A)) (_hb : ClusterPt b (Filter.principal B))
    (hf_map : Set.MapsTo f A B)
    (hf : Tendsto f (nhdsWithin a A) (nhds b))
    (hg : Tendsto g (nhdsWithin b B) (nhds c))
    (_hbmem : b ∈ B → g b = c) :
    Tendsto (fun x => g (f x)) (nhdsWithin a A) (nhds c) := by
  first
  | exact _root_.proposition_3_5_8
  | solve | apply _root_.proposition_3_5_8 <;> assumption

#print axioms recovered_22

lemma recovered_23 (M : ℝ) :
    (∀ᶠ x : ℝ in atTop, -x ^ 2 + x ≤ M) := by
  first
  | exact _root_.neg_quad_eventually_le
  | solve | apply _root_.neg_quad_eventually_le <;> assumption

#print axioms recovered_23

lemma recovered_24 :
    Tendsto (fun x : ℝ => -x ^ 2 + x) atTop atBot := by
  first
  | exact _root_.tendsto_neg_quad_atTop_atBot
  | solve | apply _root_.tendsto_neg_quad_atTop_atBot <;> assumption

#print axioms recovered_24

lemma recovered_25 :
    Tendsto (fun x : ℝ => Real.exp (-x ^ 2 + x)) atTop (nhds 0) := by
  first
  | exact _root_.example_3_5_9
  | solve | apply _root_.example_3_5_9 <;> assumption

#print axioms recovered_25
end Section05
end Chap03



end Recovery_F_fd476c35ebb34e1dedb0a9e7
