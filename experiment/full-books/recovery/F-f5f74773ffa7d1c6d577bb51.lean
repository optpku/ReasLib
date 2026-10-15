import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap05.section01
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f5f74773ffa7d1c6d577bb51



section Chap05
section Section01

open scoped BigOperators

/-  Definition 5.1.1: A partition `P` of `[a, b]` is a finite increasing list
`x₀, x₁, …, xₙ` with `x₀ = a` and `xₙ = b`. Write `Δxᵢ = xᵢ - xᵢ₋₁`. For a
bounded function `f : [a, b] → ℝ`, set `mᵢ = inf {f x | x_{i-1} ≤ x ≤ xᵢ}` and
`Mᵢ = sup {f x | x_{i-1} ≤ x ≤ xᵢ}`, and define the lower Darboux sum
`L(P, f) = ∑ mᵢ Δxᵢ` and the upper Darboux sum `U(P, f) = ∑ Mᵢ Δxᵢ`. -/

variable {a b : ℝ}

/-  The mesh length `Δxᵢ = xᵢ - xᵢ₋₁` for the `i`-th subinterval. -/

def IntervalPartition.recovered_1 (P : IntervalPartition a b) (i : Fin P.n) : ℝ :=
  P.points i.succ - P.points (Fin.castSucc i)

/-  The infimum of `f` on the `i`-th closed subinterval. -/

example : @IntervalPartition.recovered_1 = @_root_.IntervalPartition.delta := rfl
#print axioms IntervalPartition.recovered_1

noncomputable def recovered_2 (f : ℝ → ℝ) (P : IntervalPartition a b) (i : Fin P.n) :
    ℝ :=
  sInf (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ))

/-  The supremum of `f` on the `i`-th closed subinterval. -/

example : @recovered_2 = @_root_.lowerTag := rfl
#print axioms recovered_2

noncomputable def recovered_3 (f : ℝ → ℝ) (P : IntervalPartition a b) (i : Fin P.n) :
    ℝ :=
  sSup (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ))

/-  Lower Darboux sum `L(P, f) = ∑ mᵢ Δxᵢ`. -/

example : @recovered_3 = @_root_.upperTag := rfl
#print axioms recovered_3

noncomputable def recovered_4 (f : ℝ → ℝ) (P : IntervalPartition a b) : ℝ :=
  ∑ i : Fin P.n, lowerTag f P i * P.delta i

/-  Upper Darboux sum `U(P, f) = ∑ Mᵢ Δxᵢ`. -/

example : @recovered_4 = @_root_.lowerDarbouxSum := rfl
#print axioms recovered_4

noncomputable def recovered_5 (f : ℝ → ℝ) (P : IntervalPartition a b) : ℝ :=
  ∑ i : Fin P.n, upperTag f P i * P.delta i

/-  Proposition 5.1.2: If `f : [a, b] → ℝ` is bounded with `m ≤ f x ≤ M` on
`[a, b]`, then for every partition `P` of `[a, b]` we have
`m * (b - a) ≤ L(P, f) ≤ U(P, f) ≤ M * (b - a)`. -/

example : @recovered_5 = @_root_.upperDarbouxSum := rfl
#print axioms recovered_5

lemma recovered_6 {f : ℝ → ℝ} {a b m M : ℝ}
    (hmin : ∀ x ∈ Set.Icc a b, m ≤ f x) (hmax : ∀ x ∈ Set.Icc a b, f x ≤ M)
    (P : IntervalPartition a b) :
    m * (b - a) ≤ lowerDarbouxSum f P ∧
      lowerDarbouxSum f P ≤ upperDarbouxSum f P ∧
      upperDarbouxSum f P ≤ M * (b - a) := by
  first
  | exact _root_.lower_upper_sum_bounds
  | solve | apply _root_.lower_upper_sum_bounds <;> assumption

#print axioms recovered_6

noncomputable def recovered_7 (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P))

/-  See `lowerDarbouxIntegral` for the description of the lower and upper
Darboux integrals. -/

example : @recovered_7 = @_root_.lowerDarbouxIntegral := rfl
#print axioms recovered_7

noncomputable def recovered_8 (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P))

/-  The subset of real numbers consisting of rational points. -/

example : @recovered_8 = @_root_.upperDarbouxIntegral := rfl
#print axioms recovered_8

def recovered_9 : Set ℝ :=
  Set.range fun q : ℚ => (q : ℝ)

/-  Example 5.1.4: The Dirichlet function `f : [0, 1] → ℝ` with `f x = 1` on
the rationals and `f x = 0` otherwise satisfies `∫̲₀¹ f = 0` and `∫̅₀¹ f = 1`. -/

example : @recovered_9 = @_root_.realRationals := rfl
#print axioms recovered_9

noncomputable def recovered_10 (x : ℝ) : ℝ := by
  classical
  exact if x ∈ realRationals then 1 else 0

/-  The Dirichlet function only takes values in `[0, 1]`. -/

example : @recovered_10 = @_root_.dirichletFunction := rfl
#print axioms recovered_10

lemma recovered_11 (x : ℝ) :
    0 ≤ dirichletFunction x ∧ dirichletFunction x ≤ 1 := by
  first
  | exact _root_.dirichletFunction_bounds
  | solve | apply _root_.dirichletFunction_bounds <;> assumption

#print axioms recovered_11

lemma recovered_12 (P : IntervalPartition 0 1) (i : Fin P.n) :
    (∃ x ∈ Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ),
        x ∈ realRationals) ∧
      (∃ x ∈ Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ),
        x ∉ realRationals) := by
  first
  | exact _root_.dirichlet_subinterval_has_rat_irr
  | solve | apply _root_.dirichlet_subinterval_has_rat_irr <;> assumption

#print axioms recovered_12

lemma recovered_13 (P : IntervalPartition 0 1) (i : Fin P.n) :
    lowerTag dirichletFunction P i = 0 ∧
      upperTag dirichletFunction P i = 1 := by
  first
  | exact _root_.dirichlet_tags_eq
  | solve | apply _root_.dirichlet_tags_eq <;> assumption

#print axioms recovered_13

lemma recovered_14 (P : IntervalPartition 0 1) :
    (∑ i : Fin P.n, P.delta i) = 1 := by
  first
  | exact _root_.intervalPartition_sum_delta
  | solve | apply _root_.intervalPartition_sum_delta <;> assumption

#print axioms recovered_14

lemma recovered_15 (P : IntervalPartition 0 1) :
    lowerDarbouxSum dirichletFunction P = 0 ∧
      upperDarbouxSum dirichletFunction P = 1 := by
  first
  | exact _root_.dirichlet_darboux_sums
  | solve | apply _root_.dirichlet_darboux_sums <;> assumption

#print axioms recovered_15

def recovered_16 : IntervalPartition 0 1 :=
  { n := 1
    points := fun i => (i : ℝ)
    mono := by
      intro i j hij
      exact (Nat.cast_lt.mpr hij)
    left_eq := by
      simp
    right_eq := by
      simp }

/-  See `dirichletFunction`. The lower Darboux integral over `[0, 1]` is zero. -/

example : @recovered_16 = @_root_.unitIntervalPartition := rfl
#print axioms recovered_16

lemma recovered_17 :
    lowerDarbouxIntegral dirichletFunction 0 1 = 0 := by
  first
  | exact _root_.dirichletFunction_lower_integral
  | solve | apply _root_.dirichletFunction_lower_integral <;> assumption

#print axioms recovered_17

lemma recovered_18 :
    upperDarbouxIntegral dirichletFunction 0 1 = 1 := by
  first
  | exact _root_.dirichletFunction_upper_integral
  | solve | apply _root_.dirichletFunction_upper_integral <;> assumption

#print axioms recovered_18

def IntervalPartition.recovered_19 (P Q : IntervalPartition a b) : Prop :=
  Set.range P.points ⊆ Set.range Q.points

/-  Proposition 5.1.7: For a bounded function `f : [a, b] → ℝ`, if `P̃` is a
refinement of a partition `P` of `[a, b]`, then `L(P, f) ≤ L(P̃, f)` and
`U(P̃, f) ≤ U(P, f)`. -/

example : @IntervalPartition.recovered_19 = @_root_.IntervalPartition.IsRefinement := rfl
#print axioms IntervalPartition.recovered_19

lemma recovered_20 {f : ℝ → ℝ} {a b : ℝ}
    (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    {P Q : IntervalPartition a b} (hPQ : IntervalPartition.IsRefinement P Q) :
    lowerDarbouxSum f P ≤ lowerDarbouxSum f Q ∧
      upperDarbouxSum f Q ≤ upperDarbouxSum f P := by
  first
  | exact _root_.lower_upper_sum_refinement
  | solve | apply _root_.lower_upper_sum_refinement <;> assumption

#print axioms recovered_20

lemma recovered_21 {a b : ℝ} (hab : a ≤ b) :
    Nonempty (IntervalPartition a b) := by
  first
  | exact _root_.intervalPartition_nonempty
  | solve | apply _root_.intervalPartition_nonempty <;> assumption

#print axioms recovered_21

lemma recovered_22 {a b : ℝ} (P1 P2 : IntervalPartition a b) :
    ∃ Q : IntervalPartition a b,
      IntervalPartition.IsRefinement P1 Q ∧ IntervalPartition.IsRefinement P2 Q := by
  first
  | exact _root_.intervalPartition_common_refinement
  | solve | apply _root_.intervalPartition_common_refinement <;> assumption

#print axioms recovered_22

lemma recovered_23 {f : ℝ → ℝ} {a b m M : ℝ}
    (hmin : ∀ x ∈ Set.Icc a b, m ≤ f x) (hmax : ∀ x ∈ Set.Icc a b, f x ≤ M) :
    ∃ B : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ B := by
  first
  | exact _root_.bounded_of_between
  | solve | apply _root_.bounded_of_between <;> assumption

#print axioms recovered_23

lemma recovered_24 {f : ℝ → ℝ} {a b m M : ℝ}
    (hmin : ∀ x ∈ Set.Icc a b, m ≤ f x) (hmax : ∀ x ∈ Set.Icc a b, f x ≤ M)
    (P1 P2 : IntervalPartition a b) :
    lowerDarbouxSum f P1 ≤ upperDarbouxSum f P2 := by
  first
  | exact _root_.lower_sum_le_upper_sum_any
  | solve | apply _root_.lower_sum_le_upper_sum_any <;> assumption

#print axioms recovered_24

lemma recovered_25 {f : ℝ → ℝ} {a b m M : ℝ}
    (hab : a ≤ b) (hmin : ∀ x ∈ Set.Icc a b, m ≤ f x)
    (hmax : ∀ x ∈ Set.Icc a b, f x ≤ M) :
    m * (b - a) ≤ lowerDarbouxIntegral f a b ∧
      lowerDarbouxIntegral f a b ≤ upperDarbouxIntegral f a b ∧
      upperDarbouxIntegral f a b ≤ M * (b - a) := by
  first
  | exact _root_.lower_upper_integral_bounds
  | solve | apply _root_.lower_upper_integral_bounds <;> assumption

#print axioms recovered_25

def recovered_26 (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M) ∧
    lowerDarbouxIntegral f a b = upperDarbouxIntegral f a b

/-  The set `ℛ([a, b])` of Riemann integrable functions on `[a, b]`. -/

example : @recovered_26 = @_root_.RiemannIntegrableOn := rfl
#print axioms recovered_26

def recovered_27 (a b : ℝ) : Set (ℝ → ℝ) :=
  {f | RiemannIntegrableOn f a b}

/-  The Riemann integral of an integrable function is the common value of the
lower and upper Darboux integrals. -/

example : @recovered_27 = @_root_.riemannIntegrableFunctions := rfl
#print axioms recovered_27

noncomputable def recovered_28 (f : ℝ → ℝ) (a b : ℝ)
    (hf : RiemannIntegrableOn f a b) : ℝ :=
  by
    classical
    -- The witness `hf` certifies integrability but the value is given by the
    -- lower Darboux integral.
    let _ := hf
    exact lowerDarbouxIntegral f a b

/-  Proposition 5.1.10: If `f : [a, b] → ℝ` is Riemann integrable and
bounded between `m` and `M` on `[a, b]`, then the integral is bounded by
`m * (b - a)` and `M * (b - a)`. -/

example : @recovered_28 = @_root_.riemannIntegral := rfl
#print axioms recovered_28

lemma recovered_29 {f : ℝ → ℝ} {a b m M : ℝ}
    (hab : a ≤ b) (hf : RiemannIntegrableOn f a b)
    (hmin : ∀ x ∈ Set.Icc a b, m ≤ f x) (hmax : ∀ x ∈ Set.Icc a b, f x ≤ M) :
    m * (b - a) ≤ riemannIntegral f a b hf ∧
      riemannIntegral f a b hf ≤ M * (b - a) := by
  first
  | exact _root_.riemannIntegral_bounds
  | solve | apply _root_.riemannIntegral_bounds <;> assumption

#print axioms recovered_29

lemma recovered_30 (c a b : ℝ) (hab : a ≤ b) :
    ∃ hf : RiemannIntegrableOn (fun _ : ℝ => c) a b,
      riemannIntegral (fun _ : ℝ => c) a b hf = c * (b - a) := by
  first
  | exact _root_.constant_function_riemannIntegral
  | solve | apply _root_.constant_function_riemannIntegral <;> assumption

#print axioms recovered_30

noncomputable def recovered_31 (x : ℝ) : ℝ :=
  if x < 1 then 1 else if x = 1 then (1 : ℝ) / 2 else 0

/-  The step function only takes values in `[0, 1]`. -/

example : @recovered_31 = @_root_.stepFunctionExample := rfl
#print axioms recovered_31

lemma recovered_32 (x : ℝ) :
    0 ≤ stepFunctionExample x ∧ stepFunctionExample x ≤ 1 := by
  first
  | exact _root_.stepFunctionExample_bounds
  | solve | apply _root_.stepFunctionExample_bounds <;> assumption

#print axioms recovered_32

noncomputable def recovered_33 (ε : ℝ) (hε : 0 < ε ∧ ε < 1) : IntervalPartition 0 2 :=
  { n := 3
    points := ![0, 1 - ε, 1 + ε, 2]
    mono := by
      refine Fin.strictMono_iff_lt_succ.2 ?_
      intro i
      fin_cases i
      · have h : (0 : ℝ) < 1 - ε := by linarith [hε.2]
        change (0 : ℝ) < 1 - ε
        exact h
      · have h : (1 - ε : ℝ) < 1 + ε := by linarith [hε.1]
        change (1 - ε : ℝ) < 1 + ε
        exact h
      · have h : (1 + ε : ℝ) < 2 := by linarith [hε.2]
        change (1 + ε : ℝ) < 2
        exact h
    left_eq := by
      rfl
    right_eq := by
      rfl }


example : @recovered_33 = @_root_.stepPartition := rfl
#print axioms recovered_33

lemma recovered_34 {ε : ℝ} (hε : 0 < ε ∧ ε < 1) :
    lowerDarbouxSum stepFunctionExample (stepPartition ε hε) = 1 - ε ∧
      upperDarbouxSum stepFunctionExample (stepPartition ε hε) = 1 + ε := by
  first
  | exact _root_.stepPartition_sums
  | solve | apply _root_.stepPartition_sums <;> assumption

#print axioms recovered_34

lemma recovered_35 :
    ∃ hf : RiemannIntegrableOn stepFunctionExample 0 2,
      riemannIntegral stepFunctionExample 0 2 hf = 1 := by
  first
  | exact _root_.stepFunctionExample_riemannIntegral
  | solve | apply _root_.stepFunctionExample_riemannIntegral <;> assumption

#print axioms recovered_35

lemma recovered_36 {f : ℝ → ℝ} {a b : ℝ}
    (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (hgap : ∀ ε > 0, ∃ P : IntervalPartition a b,
      upperDarbouxSum f P - lowerDarbouxSum f P < ε) :
    RiemannIntegrableOn f a b := by
  first
  | exact _root_.riemannIntegrable_of_upper_lower_gap
  | solve | apply _root_.riemannIntegrable_of_upper_lower_gap <;> assumption

#print axioms recovered_36

lemma recovered_37 {b : ℝ} (hb : 0 < b) :
    RiemannIntegrableOn (fun x : ℝ => 1 / (1 + x)) 0 b := by
  first
  | exact _root_.reciprocal_integrable_on_interval
  | solve | apply _root_.reciprocal_integrable_on_interval <;> assumption

#print axioms recovered_37
end Section01
end Chap05



end Recovery_F_f5f74773ffa7d1c6d577bb51
