import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section03
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5fe2d18b6536849a7f8eb593




section Chap02
section Section03

/-  The upper tail supremum sequence `a_n = sup { x_k | k ≥ n }` attached to a
real sequence `x`. -/

noncomputable def recovered_0 (x : RealSequence) (n : ℕ) : ℝ :=
  sSup {y : ℝ | ∃ k ≥ n, y = x k}

/-  The lower tail infimum sequence `b_n = inf { x_k | k ≥ n }` attached to a
real sequence `x`. -/

example : @recovered_0 = @_root_.tailSupSequence := rfl
#print axioms recovered_0

noncomputable def recovered_1 (x : RealSequence) (n : ℕ) : ℝ :=
  sInf {y : ℝ | ∃ k ≥ n, y = x k}

/-  The limit superior of a real sequence, realized as the infimum of the tail
suprema. -/

example : @recovered_1 = @_root_.tailInfSequence := rfl
#print axioms recovered_1

noncomputable def recovered_2 (x : RealSequence) : ℝ :=
  sInf (Set.range (tailSupSequence x))

/-  The limit inferior of a real sequence, realized as the supremum of the tail
infima. -/

example : @recovered_2 = @_root_.limsupSequence := rfl
#print axioms recovered_2

noncomputable def recovered_3 (x : RealSequence) : ℝ :=
  sSup (Set.range (tailInfSequence x))

/-  Proposition 2.3.2: For a bounded sequence `{x_n}`, with `a_n` the tail
suprema and `b_n` the tail infima as above: (i) `{a_n}` is bounded and
monotone decreasing while `{b_n}` is bounded and monotone increasing, so
`liminf_{n → ∞} x_n` and `limsup_{n → ∞} x_n` exist; (ii)
`limsup_{n → ∞} x_n = inf { a_n : n ∈ ℕ }` and
`liminf_{n → ∞} x_n = sup { b_n : n ∈ ℕ }`; (iii)
`liminf_{n → ∞} x_n ≤ limsup_{n → ∞} x_n`. -/

example : @recovered_3 = @_root_.liminfSequence := rfl
#print axioms recovered_3

theorem recovered_4 (x : RealSequence) (hx : BoundedSequence x) :
    MonotoneDecreasingSequence (tailSupSequence x) ∧
      MonotoneIncreasingSequence (tailInfSequence x) ∧
        ConvergentSequence (tailSupSequence x) ∧
          ConvergentSequence (tailInfSequence x) ∧
            limsupSequence x = sInf (Set.range (tailSupSequence x)) ∧
              liminfSequence x = sSup (Set.range (tailInfSequence x)) ∧
                liminfSequence x ≤ limsupSequence x := by
  first
  | exact _root_.limsup_liminf_properties
  | solve | apply _root_.limsup_liminf_properties <;> assumption

#print axioms recovered_4

lemma recovered_5 {x : RealSequence} (hx : BoundedSequence x)
    {L_sup L_inf : ℝ}
    (h_sup : ConvergesTo (tailSupSequence x) L_sup)
    (h_inf : ConvergesTo (tailInfSequence x) L_inf) :
    limsupSequence x = L_sup ∧ liminfSequence x = L_inf := by
  first
  | exact _root_.limsup_liminf_def_via_tail_extrema
  | solve | apply _root_.limsup_liminf_def_via_tail_extrema <;> assumption

#print axioms recovered_5

noncomputable def recovered_6 : RealSequence :=
  fun n => if Odd n.succ then ((n.succ + 1 : ℝ) / n.succ) else 0

/-  The terms of the sequence in Example 2.3.3 are nonnegative and bounded by
`2`. -/

example : @recovered_6 = @_root_.limsupLiminfExampleSequence := rfl
#print axioms recovered_6

lemma recovered_7 :
    ∀ n, 0 ≤ limsupLiminfExampleSequence n ∧
      limsupLiminfExampleSequence n ≤ 2 := by
  first
  | exact _root_.limsupLiminfExampleSequence_bounds
  | solve | apply _root_.limsupLiminfExampleSequence_bounds <;> assumption

#print axioms recovered_7

lemma recovered_8 (n : ℕ) :
    tailInfSequence limsupLiminfExampleSequence n = 0 := by
  first
  | exact _root_.limsupLiminfExample_tailInf_zero
  | solve | apply _root_.limsupLiminfExample_tailInf_zero <;> assumption

#print axioms recovered_8

lemma recovered_9 (n : ℕ) :
    tailSupSequence limsupLiminfExampleSequence n =
      if Odd n.succ then ((n.succ + 1 : ℝ) / n.succ)
      else ((n.succ + 2 : ℝ) / (n.succ + 1)) := by
  first
  | exact _root_.limsupLiminfExample_tailSup_formula
  | solve | apply _root_.limsupLiminfExample_tailSup_formula <;> assumption

#print axioms recovered_9

lemma recovered_10 :
    ConvergesTo (tailSupSequence limsupLiminfExampleSequence) 1 := by
  first
  | exact _root_.limsupLiminfExample_tailSup_tendsto_one
  | solve | apply _root_.limsupLiminfExample_tailSup_tendsto_one <;> assumption

#print axioms recovered_10

lemma recovered_11 :
    liminfSequence limsupLiminfExampleSequence = 0 ∧
      limsupSequence limsupLiminfExampleSequence = 1 ∧
        ¬ ConvergentSequence limsupLiminfExampleSequence := by
  first
  | exact _root_.limsupLiminfExample_values
  | solve | apply _root_.limsupLiminfExample_values <;> assumption

#print axioms recovered_11

theorem recovered_12 {x : RealSequence}
    (hx : BoundedSequence x) :
    (∃ s : RealSubsequence x, ConvergesTo (s.asSequence) (limsupSequence x)) ∧
      ∃ s : RealSubsequence x, ConvergesTo (s.asSequence) (liminfSequence x) := by
  first
  | exact _root_.subsequence_converging_to_limsup_liminf
  | solve | apply _root_.subsequence_converging_to_limsup_liminf <;> assumption

#print axioms recovered_12

lemma recovered_13 {x : RealSequence} (hx : BoundedSequence x) :
    ConvergentSequence x ↔ liminfSequence x = limsupSequence x := by
  first
  | exact _root_.convergent_iff_liminf_eq_limsup
  | solve | apply _root_.convergent_iff_liminf_eq_limsup <;> assumption

#print axioms recovered_13

lemma recovered_14 {x : RealSequence} {L : ℝ}
    (hx : BoundedSequence x) (hconv : ConvergesTo x L) :
    liminfSequence x = L ∧ limsupSequence x = L := by
  first
  | exact _root_.convergent_limit_eq_limsup_liminf
  | solve | apply _root_.convergent_limit_eq_limsup_liminf <;> assumption

#print axioms recovered_14

lemma recovered_15 {x : RealSequence} (hx : BoundedSequence x)
    (s : RealSubsequence x) :
    liminfSequence x ≤ liminfSequence (s.asSequence) ∧
      liminfSequence (s.asSequence) ≤ limsupSequence (s.asSequence) ∧
        limsupSequence (s.asSequence) ≤ limsupSequence x := by
  first
  | exact _root_.limsup_liminf_subsequence_bounds
  | solve | apply _root_.limsup_liminf_subsequence_bounds <;> assumption

#print axioms recovered_15

theorem recovered_16 {x : RealSequence}
    (hx : BoundedSequence x) :
    ∃ s : RealSubsequence x, ConvergentSequence (s.asSequence) := by
  first
  | exact _root_.bolzanoWeierstrass_real_sequence
  | solve | apply _root_.bolzanoWeierstrass_real_sequence <;> assumption

#print axioms recovered_16

lemma recovered_17
    {x : RealSequence} {l : ℝ} (hx : BoundedSequence x) :
    ConvergesTo x l ↔
      ∀ s : RealSubsequence x,
        ConvergentSequence (s.asSequence) → ConvergesTo (s.asSequence) l := by
  first
  | exact _root_.converges_iff_convergent_subsequences_converge
  | solve | apply _root_.converges_iff_convergent_subsequences_converge <;> assumption

#print axioms recovered_17

def recovered_18 (x : RealSequence) : Prop :=
  ∀ K : ℝ, ∃ M : ℕ, ∀ n ≥ M, K < x n

/-  A real sequence diverges to negative infinity when its terms eventually
stay below every real threshold. -/

example : @recovered_18 = @_root_.DivergesToInfinitySequence := rfl
#print axioms recovered_18

def recovered_19 (x : RealSequence) : Prop :=
  ∀ K : ℝ, ∃ M : ℕ, ∀ n ≥ M, x n < K

/-  Proposition 2.3.10: A monotone unbounded sequence diverges to an infinite
limit. If `{x_n}` is monotone increasing and unbounded above, then
`lim_{n → ∞} x_n = ∞`; if it is monotone decreasing and unbounded below, then
`lim_{n → ∞} x_n = -∞`. -/

example : @recovered_19 = @_root_.DivergesToMinusInfinitySequence := rfl
#print axioms recovered_19

lemma recovered_20 {x : RealSequence}
    (hx : MonotoneIncreasingSequence x) (h_unbounded : ¬ BoundedAboveSequence x) :
    DivergesToInfinitySequence x := by
  first
  | exact _root_.monotone_unbounded_diverges_to_infinity
  | solve | apply _root_.monotone_unbounded_diverges_to_infinity <;> assumption

#print axioms recovered_20

lemma recovered_21 {x : RealSequence}
    (hx : MonotoneDecreasingSequence x) (h_unbounded : ¬ BoundedBelowSequence x) :
    DivergesToMinusInfinitySequence x := by
  first
  | exact _root_.monotone_unbounded_diverges_to_minus_infinity
  | solve | apply _root_.monotone_unbounded_diverges_to_minus_infinity <;> assumption

#print axioms recovered_21

lemma recovered_22 (x : RealSequence) :
    DivergesToInfinitySequence x ↔
      Filter.Tendsto x Filter.atTop Filter.atTop := by
  first
  | exact _root_.divergesToInfinity_iff_tendsto_atTop
  | solve | apply _root_.divergesToInfinity_iff_tendsto_atTop <;> assumption

#print axioms recovered_22

lemma recovered_23 (x : RealSequence) :
    DivergesToMinusInfinitySequence x ↔
      Filter.Tendsto x Filter.atTop Filter.atBot := by
  first
  | exact _root_.divergesToMinusInfinity_iff_tendsto_atBot
  | solve | apply _root_.divergesToMinusInfinity_iff_tendsto_atBot <;> assumption

#print axioms recovered_23

lemma recovered_24 :
    DivergesToInfinitySequence (fun n : ℕ => (n : ℝ)) ∧
      DivergesToInfinitySequence (fun n : ℕ => (n : ℝ) ^ 2) ∧
        DivergesToMinusInfinitySequence (fun n : ℕ => - (n : ℝ)) := by
  first
  | exact _root_.example_2311_limits
  | solve | apply _root_.example_2311_limits <;> assumption

#print axioms recovered_24

noncomputable def recovered_25 (x : RealSequence) (n : ℕ) : EReal :=
  sSup {y : EReal | ∃ k ≥ n, y = (x k : EReal)}

/-  See the preceding comment: the lower tail infimum in the extended reals. -/

example : @recovered_25 = @_root_.tailSupSequenceEReal := rfl
#print axioms recovered_25

noncomputable def recovered_26 (x : RealSequence) (n : ℕ) : EReal :=
  sInf {y : EReal | ∃ k ≥ n, y = (x k : EReal)}

/-  The limit superior of a (possibly unbounded) real sequence, valued in `ℝ∞`. -/

example : @recovered_26 = @_root_.tailInfSequenceEReal := rfl
#print axioms recovered_26

noncomputable def recovered_27 (x : RealSequence) : EReal :=
  sInf (Set.range (tailSupSequenceEReal x))

/-  The limit inferior of a (possibly unbounded) real sequence, valued in `ℝ∞`. -/

example : @recovered_27 = @_root_.limsupSequenceEReal := rfl
#print axioms recovered_27

noncomputable def recovered_28 (x : RealSequence) : EReal :=
  sSup (Set.range (tailInfSequenceEReal x))

/-  The extended-real limsup defined via tail suprema coincides with the
`Filter.limsup` of the sequence viewed in `ℝ∞`. -/

example : @recovered_28 = @_root_.liminfSequenceEReal := rfl
#print axioms recovered_28

lemma recovered_29 (x : RealSequence) :
    limsupSequenceEReal x =
      Filter.limsup (fun n => (x n : EReal)) Filter.atTop := by
  first
  | exact _root_.limsupSequenceEReal_eq_filter_limsup
  | solve | apply _root_.limsupSequenceEReal_eq_filter_limsup <;> assumption

#print axioms recovered_29

lemma recovered_30 (x : RealSequence) :
    liminfSequenceEReal x =
      Filter.liminf (fun n => (x n : EReal)) Filter.atTop := by
  first
  | exact _root_.liminfSequenceEReal_eq_filter_liminf
  | solve | apply _root_.liminfSequenceEReal_eq_filter_liminf <;> assumption

#print axioms recovered_30

lemma recovered_31 (x : RealSequence)
    (_hx : ¬ BoundedSequence x) :
    Antitone (tailSupSequenceEReal x) ∧
      Monotone (tailInfSequenceEReal x) ∧
        (∀ _hfinite : ∀ n, ∃ r : ℝ, tailSupSequenceEReal x n = (r : EReal),
          ∃ l : EReal,
            Filter.Tendsto (fun n => tailSupSequenceEReal x n)
              Filter.atTop (nhds l) ∧
              limsupSequenceEReal x = l) ∧
        (∀ _hfinite : ∀ n, ∃ r : ℝ, tailInfSequenceEReal x n = (r : EReal),
          ∃ l : EReal,
            Filter.Tendsto (fun n => tailInfSequenceEReal x n)
              Filter.atTop (nhds l) ∧
              liminfSequenceEReal x = l) := by
  first
  | exact _root_.limsup_liminf_unbounded_properties
  | solve | apply _root_.limsup_liminf_unbounded_properties <;> assumption

#print axioms recovered_31

def recovered_32 : RealSequence := fun n => if Even n then (n : ℝ) else 0


example : @recovered_32 = @_root_.example2314Sequence := rfl
#print axioms recovered_32

lemma recovered_33 :
    (∀ n, tailSupSequenceEReal example2314Sequence n = (⊤ : EReal)) ∧
      (∀ n, tailInfSequenceEReal example2314Sequence n = (0 : EReal)) := by
  first
  | exact _root_.example2314_tailSup_tailInf
  | solve | apply _root_.example2314_tailSup_tailInf <;> assumption

#print axioms recovered_33

lemma recovered_34 :
    limsupSequenceEReal example2314Sequence = (⊤ : EReal) ∧
      liminfSequenceEReal example2314Sequence = (0 : EReal) ∧
        ¬ ConvergentSequence example2314Sequence := by
  first
  | exact _root_.example2314_limsup_liminf
  | solve | apply _root_.example2314_limsup_liminf <;> assumption

#print axioms recovered_34
end Section03
end Chap02



end Recovery_F_5fe2d18b6536849a7f8eb593
