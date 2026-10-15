import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap03.section01
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_cd1b60da37c8f7bea365875a



open Filter Topology

section Chap03
section Section01

/-  Definition 3.1.1: For a set `S ⊆ ℝ`, a real number `x` is a cluster point of
`S` if for every `ε > 0` the punctured neighborhood `(x - ε, x + ε) ∩ S \ {x}`
is nonempty. -/

def recovered_0 (S : Set ℝ) (x : ℝ) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε →
    ((Set.Ioo (x - ε) (x + ε) ∩ S) \ {x}).Nonempty

/-  Mathlib expresses cluster points via closure of punctured sets. -/

example : @recovered_0 = @_root_.IsClusterPoint := rfl
#print axioms recovered_0

lemma recovered_1 (S : Set ℝ) (x : ℝ) :
    IsClusterPoint S x ↔ x ∈ closure (S \ {x}) := by
  first
  | exact _root_.isClusterPoint_iff_mem_closure_diff
  | solve | apply _root_.isClusterPoint_iff_mem_closure_diff <;> assumption

#print axioms recovered_1

lemma recovered_2 (S : Set ℝ) (x : ℝ) :
    IsClusterPoint S x ↔
      ∃ u : ℕ → ℝ,
        (∀ n, u n ∈ S ∧ u n ≠ x) ∧ Tendsto u atTop (𝓝 x) := by
  first
  | exact _root_.isClusterPoint_iff_exists_seq_tendsto
  | solve | apply _root_.isClusterPoint_iff_exists_seq_tendsto <;> assumption

#print axioms recovered_2

def recovered_3 (S : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) : Prop :=
  IsClusterPoint S c ∧
    ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ δ > 0, ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → |x - c| < δ → |f x - L| < ε

/-  Given a cluster point and a radius, we can find a point of the set that
lies within that radius yet differs from the center. -/

example : @recovered_3 = @_root_.LimitWithin := rfl
#print axioms recovered_3

lemma recovered_4 {S : Set ℝ} {c δ : ℝ}
    (hc : IsClusterPoint S c) (hδ : 0 < δ) :
    ∃ x ∈ S, x ≠ c ∧ |x - c| < δ := by
  first
  | exact _root_.exists_mem_near_cluster
  | solve | apply _root_.exists_mem_near_cluster <;> assumption

#print axioms recovered_4

lemma recovered_5 {a b c ε : ℝ} (h₁ : |a - b| < ε / 2)
    (h₂ : |b - c| < ε / 2) : |a - c| < ε := by
  first
  | exact _root_.abs_sub_lt_of_add
  | solve | apply _root_.abs_sub_lt_of_add <;> assumption

#print axioms recovered_5

lemma recovered_6 {S : Set ℝ} {x c : ℝ} :
    x ∈ S \ {c} ↔ x ∈ S ∧ x ≠ c := by
  first
  | exact _root_.mem_diff_singleton_iff
  | solve | apply _root_.mem_diff_singleton_iff <;> assumption

#print axioms recovered_6

lemma recovered_7 {S : Set ℝ} {f : ℝ → ℝ} {c L : ℝ} :
    LimitWithin S f c L → Tendsto f (𝓝[S \ {c}] c) (𝓝 L) := by
  first
  | exact _root_.limitWithin_to_tendsto
  | solve | apply _root_.limitWithin_to_tendsto <;> assumption

#print axioms recovered_7

lemma recovered_8 {S : Set ℝ} {f : ℝ → ℝ} {c L : ℝ} :
    Tendsto f (𝓝[S \ {c}] c) (𝓝 L) →
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ δ > 0, ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → |x - c| < δ → |f x - L| < ε := by
  first
  | exact _root_.tendsto_to_limitWithin_epsdelta
  | solve | apply _root_.tendsto_to_limitWithin_epsdelta <;> assumption

#print axioms recovered_8

lemma recovered_9 (S : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) :
    LimitWithin S f c L ↔ IsClusterPoint S c ∧ Tendsto f (𝓝[S \ {c}] c) (𝓝 L) := by
  first
  | exact _root_.limitWithin_iff_tendsto
  | solve | apply _root_.limitWithin_iff_tendsto <;> assumption

#print axioms recovered_9

lemma recovered_10 (S : Set ℝ) (f : ℝ → ℝ) (c L₁ L₂ : ℝ)
    (h₁ : LimitWithin S f c L₁) (h₂ : LimitWithin S f c L₂) : L₁ = L₂ := by
  first
  | exact _root_.limitWithin_unique
  | solve | apply _root_.limitWithin_unique <;> assumption

#print axioms recovered_10

lemma recovered_11 {x c : ℝ} (h : |x - c| < 1) : |x| ≤ |c| + 1 := by
  first
  | exact _root_.abs_le_of_abs_sub_lt_one
  | solve | apply _root_.abs_le_of_abs_sub_lt_one <;> assumption

#print axioms recovered_11

lemma recovered_12 {x c : ℝ} (h : |x - c| < 1) :
    |x ^ 2 - c ^ 2| ≤ (2 * |c| + 1) * |x - c| := by
  first
  | exact _root_.abs_sq_sub_bound
  | solve | apply _root_.abs_sq_sub_bound <;> assumption

#print axioms recovered_12

lemma recovered_13 (c : ℝ) : Tendsto (fun x : ℝ => x ^ 2) (𝓝 c) (𝓝 (c ^ 2)) := by
  first
  | exact _root_.tendsto_sq
  | solve | apply _root_.tendsto_sq <;> assumption

#print axioms recovered_13

noncomputable def recovered_14 (x : ℝ) : ℝ :=
  if x = 0 then 1 else x


example : @recovered_14 = @_root_.limitValueDiff := rfl
#print axioms recovered_14

lemma recovered_15 {x : ℝ} (hx : x ≠ 0) :
    limitValueDiff x = x := by
  first
  | exact _root_.limitValueDiff_of_ne_zero
  | solve | apply _root_.limitValueDiff_of_ne_zero <;> assumption

#print axioms recovered_15

lemma recovered_16 {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : limitValueDiff x = x := by
  first
  | exact _root_.limitValueDiff_eq_self_of_mem_Ioo
  | solve | apply _root_.limitValueDiff_eq_self_of_mem_Ioo <;> assumption

#print axioms recovered_16

lemma recovered_17 {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : |limitValueDiff x| = x := by
  first
  | exact _root_.abs_limitValueDiff_eq_of_mem_Ioo
  | solve | apply _root_.abs_limitValueDiff_eq_of_mem_Ioo <;> assumption

#print axioms recovered_17

lemma recovered_18 :
    Tendsto limitValueDiff (𝓝[Set.Ioo 0 1] 0) (𝓝 (0 : ℝ)) := by
  first
  | exact _root_.tendsto_limitValueDiff
  | solve | apply _root_.tendsto_limitValueDiff <;> assumption

#print axioms recovered_18

lemma recovered_19 : limitValueDiff 0 = (1 : ℝ) := by
  first
  | exact _root_.limitValueDiff_zero
  | solve | apply _root_.limitValueDiff_zero <;> assumption

#print axioms recovered_19

lemma recovered_20 (S : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) :
    LimitWithin S f c L ↔
      IsClusterPoint S c ∧
        ∀ u : ℕ → ℝ,
          (∀ n, u n ∈ S \ {c}) →
          Tendsto u atTop (𝓝 c) →
          Tendsto (fun n => f (u n)) atTop (𝓝 L) := by
  first
  | exact _root_.limitWithin_iff_seq_tendsto
  | solve | apply _root_.limitWithin_iff_seq_tendsto <;> assumption

#print axioms recovered_20

noncomputable def recovered_21 (n : ℕ) : ℝ :=
  1 / (Real.pi * (n : ℝ) + Real.pi / 2)


example : @recovered_21 = @_root_.sinInvSeq := rfl
#print axioms recovered_21

lemma recovered_22 (n : ℕ) :
    0 < Real.pi * (n : ℝ) + Real.pi / 2 := by
  first
  | exact _root_.sinInvSeq_den_pos
  | solve | apply _root_.sinInvSeq_den_pos <;> assumption

#print axioms recovered_22

lemma recovered_23 (n : ℕ) : 0 < sinInvSeq n := by
  first
  | exact _root_.sinInvSeq_pos
  | solve | apply _root_.sinInvSeq_pos <;> assumption

#print axioms recovered_23

lemma recovered_24 (n : ℕ) : sinInvSeq n ≠ 0 := by
  first
  | exact _root_.sinInvSeq_ne_zero
  | solve | apply _root_.sinInvSeq_ne_zero <;> assumption

#print axioms recovered_24

lemma recovered_25 (n : ℕ) :
    sinInvSeq n = (1 / Real.pi) * (1 / ((n : ℝ) + (1 / 2 : ℝ))) := by
  first
  | exact _root_.sinInvSeq_eq
  | solve | apply _root_.sinInvSeq_eq <;> assumption

#print axioms recovered_25

lemma recovered_26 :
    Tendsto sinInvSeq atTop (𝓝 (0 : ℝ)) := by
  first
  | exact _root_.sin_inv_seq_tendsto
  | solve | apply _root_.sin_inv_seq_tendsto <;> assumption

#print axioms recovered_26

lemma recovered_27 (n : ℕ) :
    Real.sin (1 / sinInvSeq n) = (-1 : ℝ) ^ n := by
  first
  | exact _root_.sin_inv_seq_values
  | solve | apply _root_.sin_inv_seq_values <;> assumption

#print axioms recovered_27

lemma recovered_28 (n : ℕ) :
    Real.sin ((sinInvSeq n)⁻¹) = (-1 : ℝ) ^ n := by
  first
  | exact _root_.sin_inv_seq_values'
  | solve | apply _root_.sin_inv_seq_values' <;> assumption

#print axioms recovered_28

lemma recovered_29 :
    ¬ ∃ L : ℝ,
        Tendsto (fun n : ℕ => (-1 : ℝ) ^ n) atTop (𝓝 L) := by
  first
  | exact _root_.pow_neg_one_not_convergent
  | solve | apply _root_.pow_neg_one_not_convergent <;> assumption

#print axioms recovered_29

lemma recovered_30 {v : ℕ → ℝ}
    (hv_zero : Tendsto v atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun n => v n * Real.sin (1 / v n)) atTop (𝓝 (0 : ℝ)) := by
  first
  | exact _root_.seq_mul_sin_inv_tendsto_zero
  | solve | apply _root_.seq_mul_sin_inv_tendsto_zero <;> assumption

#print axioms recovered_30

lemma recovered_31 :
    ¬ ∃ L : ℝ, LimitWithin Set.univ (fun x : ℝ => Real.sin (1 / x)) 0 L := by
  first
  | exact _root_.sin_inv_no_limit
  | solve | apply _root_.sin_inv_no_limit <;> assumption

#print axioms recovered_31

lemma recovered_32 :
    LimitWithin Set.univ (fun x : ℝ => x * Real.sin (1 / x)) 0 0 := by
  first
  | exact _root_.limit_mul_sin_inv
  | solve | apply _root_.limit_mul_sin_inv <;> assumption

#print axioms recovered_32

lemma recovered_33 {a b : ℕ → ℝ} {L₁ L₂ : ℝ}
    (ha : Tendsto a atTop (𝓝 L₁)) (hb : Tendsto b atTop (𝓝 L₂))
    (hmono : ∀ n, a n ≤ b n) :
    L₁ ≤ L₂ := by
  first
  | exact _root_.seq_limit_le
  | solve | apply _root_.seq_limit_le <;> assumption

#print axioms recovered_33

lemma recovered_34 {S : Set ℝ} {c Lf Lg : ℝ} {f g : ℝ → ℝ}
    (hf : LimitWithin S f c Lf) (hg : LimitWithin S g c Lg)
    (hfg : ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → f x ≤ g x) :
    Lf ≤ Lg := by
  first
  | exact _root_.limitWithin_le_of_le
  | solve | apply _root_.limitWithin_le_of_le <;> assumption

#print axioms recovered_34

lemma recovered_35 {S : Set ℝ} {c L a b : ℝ} {f : ℝ → ℝ}
    (hlim : LimitWithin S f c L)
    (hbounds : ∀ ⦃x : ℝ⦄, x ∈ S \ {c} → a ≤ f x ∧ f x ≤ b) :
    a ≤ L ∧ L ≤ b := by
  first
  | exact _root_.limitWithin_mem_interval
  | solve | apply _root_.limitWithin_mem_interval <;> assumption

#print axioms recovered_35

lemma recovered_36 {S : Set ℝ} {c L : ℝ} {f g h : ℝ → ℝ}
    (hf : LimitWithin S f c L) (hh : LimitWithin S h c L)
    (hfg : ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → f x ≤ g x)
    (hgh : ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → g x ≤ h x) :
    LimitWithin S g c L := by
  exact _root_.limitWithin_squeeze (f := f) (g := g) (h := h) hf hh hfg hgh

#print axioms recovered_36

lemma recovered_37 {S : Set ℝ} {c Lf Lg : ℝ} {f g : ℝ → ℝ}
    (hf : LimitWithin S f c Lf) (hg : LimitWithin S g c Lg) :
    LimitWithin S (fun x => f x + g x) c (Lf + Lg) := by
  first
  | exact _root_.limitWithin_add
  | solve | apply _root_.limitWithin_add <;> assumption

#print axioms recovered_37

lemma recovered_38 {S : Set ℝ} {c Lf Lg : ℝ} {f g : ℝ → ℝ}
    (hf : LimitWithin S f c Lf) (hg : LimitWithin S g c Lg) :
    LimitWithin S (fun x => f x - g x) c (Lf - Lg) := by
  first
  | exact _root_.limitWithin_sub
  | solve | apply _root_.limitWithin_sub <;> assumption

#print axioms recovered_38

lemma recovered_39 {S : Set ℝ} {c Lf Lg : ℝ} {f g : ℝ → ℝ}
    (hf : LimitWithin S f c Lf) (hg : LimitWithin S g c Lg) :
    LimitWithin S (fun x => f x * g x) c (Lf * Lg) := by
  first
  | exact _root_.limitWithin_mul
  | solve | apply _root_.limitWithin_mul <;> assumption

#print axioms recovered_39

lemma recovered_40 {S : Set ℝ} {c Lf Lg : ℝ} {f g : ℝ → ℝ}
    (hf : LimitWithin S f c Lf) (hg : LimitWithin S g c Lg)
    (hg0 : ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → g x ≠ 0) (hL0 : Lg ≠ 0) :
    LimitWithin S (fun x => f x / g x) c (Lf / Lg) := by
  first
  | exact _root_.limitWithin_div
  | solve | apply _root_.limitWithin_div <;> assumption

#print axioms recovered_40

lemma recovered_41 {S : Set ℝ} {c L : ℝ} {f : ℝ → ℝ}
    (hlim : LimitWithin S f c L) :
    LimitWithin S (fun x => |f x|) c |L| := by
  first
  | exact _root_.limitWithin_abs
  | solve | apply _root_.limitWithin_abs <;> assumption

#print axioms recovered_41

def recovered_42 {S A : Set ℝ} (f : S → ℝ) (hAS : A ⊆ S) : A → ℝ :=
  fun x => f ⟨x, hAS x.property⟩

/-  Proposition 3.1.15(i): If `A ⊆ S ⊆ ℝ` agree with `S` on a punctured
neighborhood of `c` (i.e., there exists `α > 0` with `(A \ {c}) ∩ (c-α, c+α) =
(S \ {c}) ∩ (c-α, c+α)`), then `c` is a cluster point of `A` iff it is a cluster
point of `S`. -/

example : @recovered_42 = @_root_.restrictToSubset := rfl
#print axioms recovered_42

lemma recovered_43
    {S A : Set ℝ} {c α : ℝ}
    (hα : 0 < α)
    (hA : (A \ {c}) ∩ Set.Ioo (c - α) (c + α) =
          (S \ {c}) ∩ Set.Ioo (c - α) (c + α)) :
    IsClusterPoint A c ↔ IsClusterPoint S c := by
  first
  | exact _root_.clusterPoint_iff_of_local_agree
  | solve | apply _root_.clusterPoint_iff_of_local_agree <;> assumption

#print axioms recovered_43

lemma recovered_44
    {S A : Set ℝ} {c α L : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α)
    (hA : (A \ {c}) ∩ Set.Ioo (c - α) (c + α) =
          (S \ {c}) ∩ Set.Ioo (c - α) (c + α))
    (hlim : ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ δ > 0,
          ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → |x - c| < δ → |f x - L| < ε) :
    ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ δ > 0,
        ∀ ⦃x : ℝ⦄, x ∈ A → x ≠ c → |x - c| < δ → |f x - L| < ε := by
  first
  | exact _root_.limitWithin_imp_of_local_agree
  | solve | apply _root_.limitWithin_imp_of_local_agree <;> assumption

#print axioms recovered_44

lemma recovered_45
    {S A : Set ℝ} {c α L : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α)
    (hA : (A \ {c}) ∩ Set.Ioo (c - α) (c + α) =
          (S \ {c}) ∩ Set.Ioo (c - α) (c + α))
    (_ : IsClusterPoint S c) :
    LimitWithin S f c L ↔ LimitWithin A f c L := by
  first
  | exact _root_.limitWithin_iff_of_local_agree
  | solve | apply _root_.limitWithin_iff_of_local_agree <;> assumption

#print axioms recovered_45

def recovered_46 (S : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) : Prop :=
  LimitWithin (S ∩ Set.Ioi c) f c L

/-  The left-hand limit of `f` at `c` along `S`, given by restricting to
`S ∩ (-∞, c)` and taking the limit as `x → c`. -/

example : @recovered_46 = @_root_.RightLimitWithin := rfl
#print axioms recovered_46

def recovered_47 (S : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) : Prop :=
  LimitWithin (S ∩ Set.Iio c) f c L

/-  Right-hand limits coincide with mathlib's `Tendsto` along the `𝓝` within
the right half-neighborhood. -/

example : @recovered_47 = @_root_.LeftLimitWithin := rfl
#print axioms recovered_47

lemma recovered_48 (S : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) :
    RightLimitWithin S f c L ↔
      IsClusterPoint (S ∩ Set.Ioi c) c ∧
        Tendsto f (𝓝[S ∩ Set.Ioi c] c) (𝓝 L) := by
  first
  | exact _root_.rightLimitWithin_iff_tendsto
  | solve | apply _root_.rightLimitWithin_iff_tendsto <;> assumption

#print axioms recovered_48

lemma recovered_49 (S : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) :
    LeftLimitWithin S f c L ↔
      IsClusterPoint (S ∩ Set.Iio c) c ∧
        Tendsto f (𝓝[S ∩ Set.Iio c] c) (𝓝 L) := by
  first
  | exact _root_.leftLimitWithin_iff_tendsto
  | solve | apply _root_.leftLimitWithin_iff_tendsto <;> assumption

#print axioms recovered_49

lemma recovered_50 {S : Set ℝ} {c L : ℝ} {f : ℝ → ℝ}
    (hleft : IsClusterPoint (S ∩ Set.Iio c) c)
    (hright : IsClusterPoint (S ∩ Set.Ioi c) c) :
    IsClusterPoint S c ∧
      (LimitWithin S f c L ↔
        LeftLimitWithin S f c L ∧ RightLimitWithin S f c L) := by
  first
  | exact _root_.limitWithin_iff_left_right
  | solve | apply _root_.limitWithin_iff_left_right <;> assumption

#print axioms recovered_50
end Section01
end Chap03



end Recovery_F_cd1b60da37c8f7bea365875a
