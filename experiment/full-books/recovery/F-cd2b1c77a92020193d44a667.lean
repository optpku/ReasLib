import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap04.section02
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_cd2b1c77a92020193d44a667



open Set Filter
open scoped Topology

section Chap04
section Section02

/-  Definition 4.2.1: A function `f : S → ℝ` has a relative maximum at `c ∈ S`
if some `δ > 0` satisfies `f x ≤ f c` whenever `x ∈ S` and `|x - c| < δ`.
The notion of relative minimum reverses the inequality. -/

def recovered_0 (S : Set ℝ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ δ > 0, ∀ {x}, x ∈ S → |x - c| < δ → f x ≤ f c


example : @recovered_0 = @_root_.RelativeMaxOn := rfl
#print axioms recovered_0

def recovered_1 (S : Set ℝ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ δ > 0, ∀ {x}, x ∈ S → |x - c| < δ → f c ≤ f x

/-  The relative maximum defined via punctured-`δ` neighborhoods matches
`IsLocalMaxOn` from mathlib. -/

example : @recovered_1 = @_root_.RelativeMinOn := rfl
#print axioms recovered_1

lemma recovered_2 {S : Set ℝ} {f : ℝ → ℝ} {c : ℝ} :
    RelativeMaxOn S f c ↔ IsLocalMaxOn f S c := by
  first
  | exact _root_.relativeMaxOn_iff_isLocalMaxOn
  | solve | apply _root_.relativeMaxOn_iff_isLocalMaxOn <;> assumption

#print axioms recovered_2

lemma recovered_3 {S : Set ℝ} {f : ℝ → ℝ} {c : ℝ} :
    RelativeMinOn S f c ↔ IsLocalMinOn f S c := by
  first
  | exact _root_.relativeMinOn_iff_isLocalMinOn
  | solve | apply _root_.relativeMinOn_iff_isLocalMinOn <;> assumption

#print axioms recovered_3

lemma recovered_4
    {f : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Set.Ioo a b)
    (hf : DifferentiableAt ℝ f c)
    (hExt : RelativeMaxOn (Set.Ioo a b) f c ∨ RelativeMinOn (Set.Ioo a b) f c) :
    deriv f c = 0 := by
  first
  | exact _root_.deriv_eq_zero_of_relative_extremum
  | solve | apply _root_.deriv_eq_zero_of_relative_extremum <;> assumption

#print axioms recovered_4

theorem recovered_5
    {f : ℝ → ℝ} {a b : ℝ} (h₁ : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hend : f a = f b) :
    ∃ c ∈ Set.Ioo a b, deriv f c = 0 := by
  first
  | exact _root_.rolle
  | solve | apply _root_.rolle <;> assumption

#print axioms recovered_5

theorem recovered_6
    {f : ℝ → ℝ} {a b : ℝ} (h₁ : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b, f b - f a = deriv f c * (b - a) := by
  first
  | exact _root_.mean_value_theorem
  | solve | apply _root_.mean_value_theorem <;> assumption

#print axioms recovered_6

theorem recovered_7
    {f φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont_f : ContinuousOn f (Set.Icc a b))
    (hcont_φ : ContinuousOn φ (Set.Icc a b))
    (hdiff_f : DifferentiableOn ℝ f (Set.Ioo a b))
    (hdiff_φ : DifferentiableOn ℝ φ (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b,
      (f b - f a) * deriv φ c = deriv f c * (φ b - φ a) := by
  first
  | exact _root_.cauchy_mean_value_theorem
  | solve | apply _root_.cauchy_mean_value_theorem <;> assumption

#print axioms recovered_7

lemma recovered_8 {I : Set ℝ} (hI : Set.OrdConnected I) {f : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ f I) (hderiv : ∀ x ∈ I, deriv f x = 0) :
    ∀ {x y}, x ∈ I → y ∈ I → f x = f y := by
  first
  | exact _root_.deriv_zero_on_interval_const
  | solve | apply _root_.deriv_zero_on_interval_const <;> assumption

#print axioms recovered_8

lemma recovered_9 {I : Set ℝ} (hI : Set.OrdConnected I)
    (hInt : (interior I).Nonempty) {f : ℝ → ℝ} (hdiff : DifferentiableOn ℝ f I) :
    (MonotoneOn f I ↔ ∀ x ∈ I, 0 ≤ deriv f x) := by
  first
  | exact _root_.increasingOn_iff_deriv_nonneg
  | solve | apply _root_.increasingOn_iff_deriv_nonneg <;> assumption

#print axioms recovered_9

lemma recovered_10 {I : Set ℝ} (hI : Set.OrdConnected I)
    (hInt : (interior I).Nonempty) {f : ℝ → ℝ} (hdiff : DifferentiableOn ℝ f I) :
    (AntitoneOn f I ↔ ∀ x ∈ I, deriv f x ≤ 0) := by
  first
  | exact _root_.decreasingOn_iff_deriv_nonpos
  | solve | apply _root_.decreasingOn_iff_deriv_nonpos <;> assumption

#print axioms recovered_10

lemma recovered_11 {I : Set ℝ} (hI : Set.OrdConnected I)
    {f : ℝ → ℝ} (hdiff : DifferentiableOn ℝ f I)
    (hpos : ∀ x ∈ I, 0 < deriv f x) :
    StrictMonoOn f I := by
  first
  | exact _root_.strictMonoOn_of_deriv_pos'
  | solve | apply _root_.strictMonoOn_of_deriv_pos' <;> assumption

#print axioms recovered_11

lemma recovered_12 {I : Set ℝ} (hI : Set.OrdConnected I)
    {f : ℝ → ℝ} (hdiff : DifferentiableOn ℝ f I)
    (hneg : ∀ x ∈ I, deriv f x < 0) :
    StrictAntiOn f I := by
  first
  | exact _root_.strictAntiOn_of_deriv_neg'
  | solve | apply _root_.strictAntiOn_of_deriv_neg' <;> assumption

#print axioms recovered_12

lemma recovered_13 {f : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hcont : ContinuousOn f (Set.Icc x y))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo x y))
    (hderiv : ∀ z ∈ Set.Ioo x y, deriv f z ≤ 0) :
    f y ≤ f x := by
  first
  | exact _root_.mvt_le_of_deriv_nonpos
  | solve | apply _root_.mvt_le_of_deriv_nonpos <;> assumption

#print axioms recovered_13

lemma recovered_14 {f : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hcont : ContinuousOn f (Set.Icc x y))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo x y))
    (hderiv : ∀ z ∈ Set.Ioo x y, 0 ≤ deriv f z) :
    f x ≤ f y := by
  first
  | exact _root_.mvt_ge_of_deriv_nonneg
  | solve | apply _root_.mvt_ge_of_deriv_nonneg <;> assumption

#print axioms recovered_14

theorem recovered_15
    {f : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Set.Ioo a b)
    (hcont : ContinuousOn f (Set.Ioo a b))
    (hdiff₁ : DifferentiableOn ℝ f (Set.Ioo a c))
    (hdiff₂ : DifferentiableOn ℝ f (Set.Ioo c b))
    (hle : ∀ x ∈ Set.Ioo a c, deriv f x ≤ 0)
    (hge : ∀ x ∈ Set.Ioo c b, 0 ≤ deriv f x) :
    IsMinOn f (Set.Ioo a b) c := by
  first
  | exact _root_.absMinOf_deriv_nonpos_left_nonneg_right
  | solve | apply _root_.absMinOf_deriv_nonpos_left_nonneg_right <;> assumption

#print axioms recovered_15

theorem recovered_16
    {f : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Set.Ioo a b)
    (hcont : ContinuousOn f (Set.Ioo a b))
    (hdiff₁ : DifferentiableOn ℝ f (Set.Ioo a c))
    (hdiff₂ : DifferentiableOn ℝ f (Set.Ioo c b))
    (hge : ∀ x ∈ Set.Ioo a c, 0 ≤ deriv f x)
    (hle : ∀ x ∈ Set.Ioo c b, deriv f x ≤ 0) :
    IsMaxOn f (Set.Ioo a b) c := by
  first
  | exact _root_.absMaxOf_deriv_nonneg_left_nonpos_right
  | solve | apply _root_.absMaxOf_deriv_nonneg_left_nonpos_right <;> assumption

#print axioms recovered_16

theorem recovered_17 {f : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hlim : Tendsto (fun x => deriv f x) (𝓝[>] a) (𝓝 L)) :
    DifferentiableWithinAt ℝ f (Set.Icc a b) a ∧
      derivWithin f (Set.Icc a b) a = L := by
  first
  | exact _root_.deriv_at_left_endpoint_of_tendsto
  | solve | apply _root_.deriv_at_left_endpoint_of_tendsto <;> assumption

#print axioms recovered_17

theorem recovered_18 {f : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hlim : Tendsto (fun x => deriv f x) (𝓝[<] b) (𝓝 L)) :
    DifferentiableWithinAt ℝ f (Set.Icc a b) b ∧
      derivWithin f (Set.Icc a b) b = L := by
  first
  | exact _root_.deriv_at_right_endpoint_of_tendsto
  | solve | apply _root_.deriv_at_right_endpoint_of_tendsto <;> assumption

#print axioms recovered_18

lemma recovered_19 {f : ℝ → ℝ} {a b : ℝ}
    (hfa : DifferentiableAt ℝ f a) (h₁ : a < b) :
    derivWithin f (Set.Icc a b) a = deriv f a := by
  first
  | exact _root_.derivWithin_left_eq_deriv
  | solve | apply _root_.derivWithin_left_eq_deriv <;> assumption

#print axioms recovered_19

lemma recovered_20 {f : ℝ → ℝ} {a b : ℝ}
    (hfb : DifferentiableAt ℝ f b) (h₁ : a < b) :
    derivWithin f (Set.Icc a b) b = deriv f b := by
  first
  | exact _root_.derivWithin_right_eq_deriv
  | solve | apply _root_.derivWithin_right_eq_deriv <;> assumption

#print axioms recovered_20

theorem recovered_21
    {f : ℝ → ℝ} {a b y : ℝ} (h₁ : a < b)
    (hdiff : DifferentiableOn ℝ f (Set.Icc a b))
    (ha : DifferentiableAt ℝ f a) (hb : DifferentiableAt ℝ f b)
    (hy : (deriv f a < y ∧ y < deriv f b) ∨ (deriv f a > y ∧ y > deriv f b)) :
    ∃ c ∈ Set.Ioo a b, deriv f c = y := by
  first
  | exact _root_.darboux_deriv
  | solve | apply _root_.darboux_deriv <;> assumption

#print axioms recovered_21

noncomputable def recovered_22 (x : ℝ) : ℝ :=
  (x * Real.sin x⁻¹) ^ 2


example : @recovered_22 = @_root_.oscillatorySquared := rfl
#print axioms recovered_22

lemma recovered_23 (x : ℝ) :
    |oscillatorySquared x| ≤ x ^ 2 := by
  first
  | exact _root_.oscillatorySquared_abs_le_square
  | solve | apply _root_.oscillatorySquared_abs_le_square <;> assumption

#print axioms recovered_23

lemma recovered_24 :
    HasDerivAt oscillatorySquared 0 0 := by
  first
  | exact _root_.hasDerivAt_oscillatorySquared_zero
  | solve | apply _root_.hasDerivAt_oscillatorySquared_zero <;> assumption

#print axioms recovered_24

lemma recovered_25 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt oscillatorySquared
      (2 * Real.sin x⁻¹ *
        (x * Real.sin x⁻¹ - Real.cos x⁻¹)) x := by
  first
  | exact _root_.hasDerivAt_oscillatorySquared_of_ne_zero
  | solve | apply _root_.hasDerivAt_oscillatorySquared_of_ne_zero <;> assumption

#print axioms recovered_25

lemma recovered_26 : Differentiable ℝ oscillatorySquared := by
  first
  | exact _root_.differentiable_oscillatorySquared
  | solve | apply _root_.differentiable_oscillatorySquared <;> assumption

#print axioms recovered_26

lemma recovered_27 {x : ℝ} (hx : x ≠ 0) :
    deriv oscillatorySquared x =
      2 * Real.sin x⁻¹ * (x * Real.sin x⁻¹ - Real.cos x⁻¹) := by
  first
  | exact _root_.deriv_oscillatorySquared_of_ne_zero
  | solve | apply _root_.deriv_oscillatorySquared_of_ne_zero <;> assumption

#print axioms recovered_27

lemma recovered_28 : deriv oscillatorySquared 0 = 0 := by
  first
  | exact _root_.deriv_oscillatorySquared_at_zero
  | solve | apply _root_.deriv_oscillatorySquared_at_zero <;> assumption

#print axioms recovered_28

lemma recovered_29 : IsMinOn oscillatorySquared Set.univ 0 := by
  first
  | exact _root_.oscillatorySquared_isGlobalMin
  | solve | apply _root_.oscillatorySquared_isGlobalMin <;> assumption

#print axioms recovered_29

noncomputable def recovered_30 (n : ℕ) : ℝ :=
  1 / (Real.pi / 4 + (n : ℝ) * (2 * Real.pi))


example : @recovered_30 = @_root_.oscSeq₁ := rfl
#print axioms recovered_30

noncomputable def recovered_31 (n : ℕ) : ℝ :=
  1 / (3 * Real.pi / 4 + (n : ℝ) * (2 * Real.pi))


example : @recovered_31 = @_root_.oscSeq₂ := rfl
#print axioms recovered_31

lemma recovered_32 (n : ℕ) : 0 < oscSeq₁ n := by
  first
  | exact _root_.oscSeq₁_pos
  | solve | apply _root_.oscSeq₁_pos <;> assumption

#print axioms recovered_32

lemma recovered_33 (n : ℕ) : 0 < oscSeq₂ n := by
  first
  | exact _root_.oscSeq₂_pos
  | solve | apply _root_.oscSeq₂_pos <;> assumption

#print axioms recovered_33

lemma recovered_34 {a b : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n : ℝ) * a + b) atTop atTop := by
  first
  | exact _root_.tendsto_nat_mul_add_const_atTop
  | solve | apply _root_.tendsto_nat_mul_add_const_atTop <;> assumption

#print axioms recovered_34

lemma recovered_35 :
    Tendsto oscSeq₁ atTop (𝓝 (0 : ℝ)) := by
  first
  | exact _root_.oscSeq₁_tendsto_zero
  | solve | apply _root_.oscSeq₁_tendsto_zero <;> assumption

#print axioms recovered_35

lemma recovered_36 :
    Tendsto oscSeq₂ atTop (𝓝 (0 : ℝ)) := by
  first
  | exact _root_.oscSeq₂_tendsto_zero
  | solve | apply _root_.oscSeq₂_tendsto_zero <;> assumption

#print axioms recovered_36

lemma recovered_37 (n : ℕ) :
    Real.sin (oscSeq₁ n)⁻¹ = Real.sqrt 2 / 2 := by
  first
  | exact _root_.sin_inv_oscSeq₁
  | solve | apply _root_.sin_inv_oscSeq₁ <;> assumption

#print axioms recovered_37

lemma recovered_38 (n : ℕ) :
    Real.cos (oscSeq₁ n)⁻¹ = Real.sqrt 2 / 2 := by
  first
  | exact _root_.cos_inv_oscSeq₁
  | solve | apply _root_.cos_inv_oscSeq₁ <;> assumption

#print axioms recovered_38

lemma recovered_39 (n : ℕ) :
    Real.sin (oscSeq₂ n)⁻¹ = Real.sqrt 2 / 2 := by
  first
  | exact _root_.sin_inv_oscSeq₂
  | solve | apply _root_.sin_inv_oscSeq₂ <;> assumption

#print axioms recovered_39

lemma recovered_40 (n : ℕ) :
    Real.cos (oscSeq₂ n)⁻¹ = -Real.sin (oscSeq₂ n)⁻¹ := by
  first
  | exact _root_.cos_inv_oscSeq₂
  | solve | apply _root_.cos_inv_oscSeq₂ <;> assumption

#print axioms recovered_40

lemma recovered_41 (n : ℕ) :
    deriv oscillatorySquared (oscSeq₁ n) = oscSeq₁ n - 1 := by
  first
  | exact _root_.deriv_oscillatorySquared_oscSeq₁
  | solve | apply _root_.deriv_oscillatorySquared_oscSeq₁ <;> assumption

#print axioms recovered_41

lemma recovered_42 (n : ℕ) :
    deriv oscillatorySquared (oscSeq₂ n) = oscSeq₂ n + 1 := by
  first
  | exact _root_.deriv_oscillatorySquared_oscSeq₂
  | solve | apply _root_.deriv_oscillatorySquared_oscSeq₂ <;> assumption

#print axioms recovered_42

lemma recovered_43 :
    ¬ ContinuousAt (fun x => deriv oscillatorySquared x) 0 := by
  first
  | exact _root_.deriv_oscillatorySquared_not_continuous_at_zero
  | solve | apply _root_.deriv_oscillatorySquared_not_continuous_at_zero <;> assumption

#print axioms recovered_43

lemma recovered_44 :
    ∀ ε > 0, ∃ x₁ x₂,
      x₁ ∈ Set.Ioo (-ε) ε ∧ x₂ ∈ Set.Ioo (-ε) ε ∧
      deriv oscillatorySquared x₁ < 0 ∧ deriv oscillatorySquared x₂ > 0 := by
  first
  | exact _root_.deriv_oscillatorySquared_sign_changes
  | solve | apply _root_.deriv_oscillatorySquared_sign_changes <;> assumption

#print axioms recovered_44
end Section02
end Chap04

lemma recovered_45 (n : ℕ) : oscSeq₁ n ≠ 0 := by
  first
  | exact _root_.oscSeq₁_ne_zero
  | solve | apply _root_.oscSeq₁_ne_zero <;> assumption

#print axioms recovered_45

lemma recovered_46 (n : ℕ) : oscSeq₂ n ≠ 0 := by
  first
  | exact _root_.oscSeq₂_ne_zero
  | solve | apply _root_.oscSeq₂_ne_zero <;> assumption

#print axioms recovered_46



end Recovery_F_cd2b1c77a92020193d44a667
