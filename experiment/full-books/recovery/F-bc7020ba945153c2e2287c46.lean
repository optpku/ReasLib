import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap03.section06
import ReasLib.Topology.Order.Counterexamples
import ReasLib.Topology.Order.Interval
import ReasLib.Topology.Order.Monotone
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_bc7020ba945153c2e2287c46



open Filter
open BigOperators
open scoped BigOperators

section Chap03
section Section06

                                                                       
                                                                       
                                                                     
                                                                          
                                                                           
                                                                           
                   

def recovered_0 (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → x < y → f x ≤ f y


example : @recovered_0 = (by first | exact @_root_.increasingOn | (apply _root_.increasingOn <;> assumption) | (intros; apply _root_.increasingOn <;> assumption)) := rfl
#print axioms recovered_0

def recovered_1 (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → x < y → f x < f y


example : @recovered_1 = (by first | exact @_root_.strictlyIncreasingOn | (apply _root_.strictlyIncreasingOn <;> assumption) | (intros; apply _root_.strictlyIncreasingOn <;> assumption)) := rfl
#print axioms recovered_1

def recovered_2 (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → x < y → f y ≤ f x


example : @recovered_2 = (by first | exact @_root_.decreasingOn | (apply _root_.decreasingOn <;> assumption) | (intros; apply _root_.decreasingOn <;> assumption)) := rfl
#print axioms recovered_2

def recovered_3 (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → x < y → f y < f x


example : @recovered_3 = (by first | exact @_root_.strictlyDecreasingOn | (apply _root_.strictlyDecreasingOn <;> assumption) | (intros; apply _root_.strictlyDecreasingOn <;> assumption)) := rfl
#print axioms recovered_3

def recovered_4 (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  increasingOn f S ∨ decreasingOn f S


example : @recovered_4 = (by first | exact @_root_.monotoneOn | (apply _root_.monotoneOn <;> assumption) | (intros; apply _root_.monotoneOn <;> assumption)) := rfl
#print axioms recovered_4

def recovered_5 (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  strictlyIncreasingOn f S ∨ strictlyDecreasingOn f S


example : @recovered_5 = (by first | exact @_root_.strictlyMonotoneOn | (apply _root_.strictlyMonotoneOn <;> assumption) | (intros; apply _root_.strictlyMonotoneOn <;> assumption)) := rfl
#print axioms recovered_5

lemma recovered_6 {f : ℝ → ℝ} {S : Set ℝ} :
    increasingOn f S ↔ MonotoneOn f S := by
  first
  | exact _root_.increasingOn_iff_monotoneOn_real
  | exact _root_.increasingOn_iff_monotoneOn_real (f := f) (S := S)
  | solve | apply _root_.increasingOn_iff_monotoneOn_real <;> assumption
  | solve | symm; apply _root_.increasingOn_iff_monotoneOn_real <;> assumption

#print axioms recovered_6

lemma recovered_7 {f : ℝ → ℝ} {S : Set ℝ} :
    strictlyIncreasingOn f S ↔ StrictMonoOn f S := by
  first
  | exact _root_.strictlyIncreasingOn_iff_strictMonoOn_real
  | exact _root_.strictlyIncreasingOn_iff_strictMonoOn_real (f := f) (S := S)
  | solve | apply _root_.strictlyIncreasingOn_iff_strictMonoOn_real <;> assumption
  | solve | symm; apply _root_.strictlyIncreasingOn_iff_strictMonoOn_real <;> assumption

#print axioms recovered_7

lemma recovered_8 {f : ℝ → ℝ} {S : Set ℝ} :
    decreasingOn f S ↔ AntitoneOn f S := by
  first
  | exact _root_.decreasingOn_iff_antitoneOn_real
  | exact _root_.decreasingOn_iff_antitoneOn_real (f := f) (S := S)
  | solve | apply _root_.decreasingOn_iff_antitoneOn_real <;> assumption
  | solve | symm; apply _root_.decreasingOn_iff_antitoneOn_real <;> assumption

#print axioms recovered_8

lemma recovered_9 {f : ℝ → ℝ} {S : Set ℝ} :
    strictlyDecreasingOn f S ↔ StrictAntiOn f S := by
  first
  | exact _root_.strictlyDecreasingOn_iff_strictAntiOn_real
  | exact _root_.strictlyDecreasingOn_iff_strictAntiOn_real (f := f) (S := S)
  | solve | apply _root_.strictlyDecreasingOn_iff_strictAntiOn_real <;> assumption
  | solve | symm; apply _root_.strictlyDecreasingOn_iff_strictAntiOn_real <;> assumption

#print axioms recovered_9

lemma recovered_10 {f : ℝ → ℝ} {S : Set ℝ} :
    monotoneOn f S ↔ MonotoneOn f S ∨ AntitoneOn f S := by
  first
  | exact _root_.monotoneOn_iff_monotoneOrAntitone
  | exact _root_.monotoneOn_iff_monotoneOrAntitone (f := f) (S := S)
  | solve | apply _root_.monotoneOn_iff_monotoneOrAntitone <;> assumption
  | solve | symm; apply _root_.monotoneOn_iff_monotoneOrAntitone <;> assumption

#print axioms recovered_10

lemma recovered_11 {f : ℝ → ℝ} {S : Set ℝ} :
    strictlyMonotoneOn f S ↔ StrictMonoOn f S ∨ StrictAntiOn f S := by
  first
  | exact _root_.strictlyMonotoneOn_iff_strictMonoOrStrictAnti
  | exact _root_.strictlyMonotoneOn_iff_strictMonoOrStrictAnti (f := f) (S := S)
  | solve | apply _root_.strictlyMonotoneOn_iff_strictMonoOrStrictAnti <;> assumption
  | solve | symm; apply _root_.strictlyMonotoneOn_iff_strictMonoOrStrictAnti <;> assumption

#print axioms recovered_11

lemma recovered_12 {S : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : MonotoneOn f S) (hc : c ∈ closure (S ∩ Set.Iio c))
    (hB : BddAbove (f '' (S ∩ Set.Iio c))) :
    Tendsto f (nhdsWithin c (S ∩ Set.Iio c))
      (nhds (sSup (f '' (S ∩ Set.Iio c)))) := by
  first
  | exact _root_.Real.monotoneOn_left_limit_sup
  | exact _root_.Real.monotoneOn_left_limit_sup (S := S) (f := f) (c := c) (hf := hf) (hc := hc) (hB := hB)
  | solve | apply _root_.Real.monotoneOn_left_limit_sup <;> assumption
  | solve | symm; apply _root_.Real.monotoneOn_left_limit_sup <;> assumption

#print axioms recovered_12

lemma recovered_13 {S : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : MonotoneOn f S) (hc : c ∈ closure (S ∩ Set.Iio c))
    (hUnb : ¬ BddAbove (f '' (S ∩ Set.Iio c))) :
    Tendsto f (nhdsWithin c (S ∩ Set.Iio c)) atTop := by
  first
  | exact _root_.Real.monotoneOn_left_limit_atTop
  | exact _root_.Real.monotoneOn_left_limit_atTop (S := S) (f := f) (c := c) (hf := hf) (hc := hc) (hUnb := hUnb)
  | solve | apply _root_.Real.monotoneOn_left_limit_atTop <;> assumption
  | solve | symm; apply _root_.Real.monotoneOn_left_limit_atTop <;> assumption

#print axioms recovered_13

lemma recovered_14 {S : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : MonotoneOn f S) (hc : c ∈ closure (S ∩ Set.Ioi c))
    (hB : BddBelow (f '' (S ∩ Set.Ioi c))) :
    Tendsto f (nhdsWithin c (S ∩ Set.Ioi c))
      (nhds (sInf (f '' (S ∩ Set.Ioi c)))) := by
  first
  | exact _root_.Real.monotoneOn_right_limit_inf
  | exact _root_.Real.monotoneOn_right_limit_inf (S := S) (f := f) (c := c) (hf := hf) (hc := hc) (hB := hB)
  | solve | apply _root_.Real.monotoneOn_right_limit_inf <;> assumption
  | solve | symm; apply _root_.Real.monotoneOn_right_limit_inf <;> assumption

#print axioms recovered_14

lemma recovered_15 {S : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : MonotoneOn f S) (hc : c ∈ closure (S ∩ Set.Ioi c))
    (hUnb : ¬ BddBelow (f '' (S ∩ Set.Ioi c))) :
    Tendsto f (nhdsWithin c (S ∩ Set.Ioi c)) atBot := by
  first
  | exact _root_.Real.monotoneOn_right_limit_atBot
  | exact _root_.Real.monotoneOn_right_limit_atBot (S := S) (f := f) (c := c) (hf := hf) (hc := hc) (hUnb := hUnb)
  | solve | apply _root_.Real.monotoneOn_right_limit_atBot <;> assumption
  | solve | symm; apply _root_.Real.monotoneOn_right_limit_atBot <;> assumption

#print axioms recovered_15

lemma recovered_16 {S : Set ℝ} {f : ℝ → ℝ}
    (hf : MonotoneOn f S)
    (hS : Filter.NeBot ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)) :
    (BddAbove (f '' S) →
        Tendsto f ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)
          (nhds (sSup (f '' S)))) ∧
    (¬ BddAbove (f '' S) →
        Tendsto f ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S) atTop) := by
  first
  | exact _root_.Real.monotoneOn_limit_atTop_cases
  | exact _root_.Real.monotoneOn_limit_atTop_cases (S := S) (f := f) (hf := hf) (hS := hS)
  | solve | apply _root_.Real.monotoneOn_limit_atTop_cases <;> assumption
  | solve | symm; apply _root_.Real.monotoneOn_limit_atTop_cases <;> assumption

#print axioms recovered_16

lemma recovered_17 {S : Set ℝ} {f : ℝ → ℝ}
    (hf : MonotoneOn f S)
    (hS : Filter.NeBot ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)) :
    (BddBelow (f '' S) →
        Tendsto f ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)
          (nhds (sInf (f '' S)))) ∧
    (¬ BddBelow (f '' S) →
        Tendsto f ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S) atBot) := by
  first
  | exact _root_.Real.monotoneOn_limit_atBot_cases
  | exact _root_.Real.monotoneOn_limit_atBot_cases (S := S) (f := f) (hf := hf) (hS := hS)
  | solve | apply _root_.Real.monotoneOn_limit_atBot_cases <;> assumption
  | solve | symm; apply _root_.Real.monotoneOn_limit_atBot_cases <;> assumption

#print axioms recovered_17

lemma recovered_18 {S : Set ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hg : AntitoneOn g S) (hc : c ∈ closure (S ∩ Set.Iio c))
    (hB : BddBelow (g '' (S ∩ Set.Iio c))) :
    Tendsto g (nhdsWithin c (S ∩ Set.Iio c))
      (nhds (sInf (g '' (S ∩ Set.Iio c)))) := by
  first
  | exact _root_.Real.antitoneOn_left_limit_inf
  | exact _root_.Real.antitoneOn_left_limit_inf (S := S) (g := g) (c := c) (hg := hg) (hc := hc) (hB := hB)
  | solve | apply _root_.Real.antitoneOn_left_limit_inf <;> assumption
  | solve | symm; apply _root_.Real.antitoneOn_left_limit_inf <;> assumption

#print axioms recovered_18

lemma recovered_19 {S : Set ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hg : AntitoneOn g S) (hc : c ∈ closure (S ∩ Set.Iio c))
    (hUnb : ¬ BddBelow (g '' (S ∩ Set.Iio c))) :
    Tendsto g (nhdsWithin c (S ∩ Set.Iio c)) atBot := by
  first
  | exact _root_.Real.antitoneOn_left_limit_atBot
  | exact _root_.Real.antitoneOn_left_limit_atBot (S := S) (g := g) (c := c) (hg := hg) (hc := hc) (hUnb := hUnb)
  | solve | apply _root_.Real.antitoneOn_left_limit_atBot <;> assumption
  | solve | symm; apply _root_.Real.antitoneOn_left_limit_atBot <;> assumption

#print axioms recovered_19

lemma recovered_20 {S : Set ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hg : AntitoneOn g S) (hc : c ∈ closure (S ∩ Set.Ioi c))
    (hB : BddAbove (g '' (S ∩ Set.Ioi c))) :
    Tendsto g (nhdsWithin c (S ∩ Set.Ioi c))
      (nhds (sSup (g '' (S ∩ Set.Ioi c)))) := by
  first
  | exact _root_.Real.antitoneOn_right_limit_sup
  | exact _root_.Real.antitoneOn_right_limit_sup (S := S) (g := g) (c := c) (hg := hg) (hc := hc) (hB := hB)
  | solve | apply _root_.Real.antitoneOn_right_limit_sup <;> assumption
  | solve | symm; apply _root_.Real.antitoneOn_right_limit_sup <;> assumption

#print axioms recovered_20

lemma recovered_21 {S : Set ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hg : AntitoneOn g S) (hc : c ∈ closure (S ∩ Set.Ioi c))
    (hUnb : ¬ BddAbove (g '' (S ∩ Set.Ioi c))) :
    Tendsto g (nhdsWithin c (S ∩ Set.Ioi c)) atTop := by
  first
  | exact _root_.Real.antitoneOn_right_limit_atTop
  | exact _root_.Real.antitoneOn_right_limit_atTop (S := S) (g := g) (c := c) (hg := hg) (hc := hc) (hUnb := hUnb)
  | solve | apply _root_.Real.antitoneOn_right_limit_atTop <;> assumption
  | solve | symm; apply _root_.Real.antitoneOn_right_limit_atTop <;> assumption

#print axioms recovered_21

lemma recovered_22 {S : Set ℝ} {g : ℝ → ℝ}
    (hg : AntitoneOn g S)
    (hS : Filter.NeBot ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)) :
    (BddBelow (g '' S) →
        Tendsto g ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)
          (nhds (sInf (g '' S)))) ∧
    (¬ BddBelow (g '' S) →
        Tendsto g ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S) atBot) := by
  first
  | exact _root_.Real.antitoneOn_limit_atTop_cases
  | exact _root_.Real.antitoneOn_limit_atTop_cases (S := S) (g := g) (hg := hg) (hS := hS)
  | solve | apply _root_.Real.antitoneOn_limit_atTop_cases <;> assumption
  | solve | symm; apply _root_.Real.antitoneOn_limit_atTop_cases <;> assumption

#print axioms recovered_22

lemma recovered_23 {S : Set ℝ} {g : ℝ → ℝ}
    (hg : AntitoneOn g S)
    (hS : Filter.NeBot ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)) :
    (BddAbove (g '' S) →
        Tendsto g ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)
          (nhds (sSup (g '' S)))) ∧
    (¬ BddAbove (g '' S) →
        Tendsto g ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S) atTop) := by
  first
  | exact _root_.Real.antitoneOn_limit_atBot_cases
  | exact _root_.Real.antitoneOn_limit_atBot_cases (S := S) (g := g) (hg := hg) (hS := hS)
  | solve | apply _root_.Real.antitoneOn_limit_atBot_cases <;> assumption
  | solve | symm; apply _root_.Real.antitoneOn_limit_atBot_cases <;> assumption

#print axioms recovered_23

lemma recovered_24 {S : Set ℝ} {c : ℝ} {f g : ℝ → ℝ}
    (hf : MonotoneOn f S) (hg : AntitoneOn g S) :
    (c ∈ closure (S ∩ Set.Iio c) →
        (BddAbove (f '' (S ∩ Set.Iio c)) →
            Tendsto f (nhdsWithin c (S ∩ Set.Iio c))
              (nhds (sSup (f '' (S ∩ Set.Iio c))))) ∧
        (¬ BddAbove (f '' (S ∩ Set.Iio c)) →
            Tendsto f (nhdsWithin c (S ∩ Set.Iio c)) atTop) ∧
        (BddBelow (g '' (S ∩ Set.Iio c)) →
            Tendsto g (nhdsWithin c (S ∩ Set.Iio c))
              (nhds (sInf (g '' (S ∩ Set.Iio c))))) ∧
        (¬ BddBelow (g '' (S ∩ Set.Iio c)) →
            Tendsto g (nhdsWithin c (S ∩ Set.Iio c)) atBot)) ∧
    (c ∈ closure (S ∩ Set.Ioi c) →
        (BddBelow (f '' (S ∩ Set.Ioi c)) →
            Tendsto f (nhdsWithin c (S ∩ Set.Ioi c))
              (nhds (sInf (f '' (S ∩ Set.Ioi c))))) ∧
        (¬ BddBelow (f '' (S ∩ Set.Ioi c)) →
            Tendsto f (nhdsWithin c (S ∩ Set.Ioi c)) atBot) ∧
        (BddAbove (g '' (S ∩ Set.Ioi c)) →
            Tendsto g (nhdsWithin c (S ∩ Set.Ioi c))
              (nhds (sSup (g '' (S ∩ Set.Ioi c))))) ∧
        (¬ BddAbove (g '' (S ∩ Set.Ioi c)) →
            Tendsto g (nhdsWithin c (S ∩ Set.Ioi c)) atTop)) ∧
    (Filter.NeBot ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S) →
        (BddAbove (f '' S) →
            Tendsto f ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)
              (nhds (sSup (f '' S)))) ∧
        (¬ BddAbove (f '' S) →
            Tendsto f ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S) atTop) ∧
        (BddBelow (g '' S) →
            Tendsto g ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)
              (nhds (sInf (g '' S)))) ∧
        (¬ BddBelow (g '' S) →
            Tendsto g ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S) atBot)) ∧
    (Filter.NeBot ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S) →
        (BddBelow (f '' S) →
            Tendsto f ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)
              (nhds (sInf (f '' S)))) ∧
        (¬ BddBelow (f '' S) →
            Tendsto f ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S) atBot) ∧
        (BddAbove (g '' S) →
            Tendsto g ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)
              (nhds (sSup (g '' S)))) ∧
        (¬ BddAbove (g '' S) →
            Tendsto g ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S) atTop)) := by
  first
  | exact _root_.proposition_3_6_2
  | exact _root_.proposition_3_6_2 (S := S) (c := c) (f := f) (g := g) (hf := hf) (hg := hg)
  | solve | apply _root_.proposition_3_6_2 <;> assumption
  | solve | symm; apply _root_.proposition_3_6_2 <;> assumption

#print axioms recovered_24

lemma recovered_25 {I : Set ℝ} (hI : I.OrdConnected)
    {c : I} (hleft : ∃ x ∈ I, x < c) :
    (c : ℝ) ∈ closure (I ∩ Set.Iio (c : ℝ)) := by
  first
  | exact _root_.Set.OrdConnected.mem_closure_inter_Iio
  | exact _root_.Set.OrdConnected.mem_closure_inter_Iio (I := I) (hI := hI) (c := c) (hleft := hleft)
  | solve | apply _root_.Set.OrdConnected.mem_closure_inter_Iio <;> assumption
  | solve | symm; apply _root_.Set.OrdConnected.mem_closure_inter_Iio <;> assumption

#print axioms recovered_25

lemma recovered_26 {I : Set ℝ} (hI : I.OrdConnected)
    {c : I} (hright : ∃ x ∈ I, c < x) :
    (c : ℝ) ∈ closure (I ∩ Set.Ioi (c : ℝ)) := by
  first
  | exact _root_.Set.OrdConnected.mem_closure_inter_Ioi
  | exact _root_.Set.OrdConnected.mem_closure_inter_Ioi (I := I) (hI := hI) (c := c) (hright := hright)
  | solve | apply _root_.Set.OrdConnected.mem_closure_inter_Ioi <;> assumption
  | solve | symm; apply _root_.Set.OrdConnected.mem_closure_inter_Ioi <;> assumption

#print axioms recovered_26

theorem recovered_27 {I : Set ℝ} (hI : I.OrdConnected)
    {f : I → ℝ} (hf : Monotone f) (hconst : ∃ x y : I, f x ≠ f y) :
    Set.OrdConnected (Set.range f) ↔ Continuous f := by
  first
  | exact _root_.Real.monotone_range_ordConnected_iff_continuous
  | exact _root_.Real.monotone_range_ordConnected_iff_continuous (I := I) (hI := hI) (f := f) (hf := hf) (hconst := hconst)
  | solve | apply _root_.Real.monotone_range_ordConnected_iff_continuous <;> assumption
  | solve | symm; apply _root_.Real.monotone_range_ordConnected_iff_continuous <;> assumption

#print axioms recovered_27

theorem recovered_28 {I : Set ℝ} (hI : I.OrdConnected)
    {f : I → ℝ} (hf : Monotone f) :
    Set.Countable {x : I | ¬ ContinuousAt f x} := by
  first
  | exact _root_.monotone_discontinuities_countable
  | exact _root_.monotone_discontinuities_countable (I := I) (hI := hI) (f := f) (hf := hf)
  | solve | apply _root_.monotone_discontinuities_countable <;> assumption
  | solve | symm; apply _root_.monotone_discontinuities_countable <;> assumption

#print axioms recovered_28

lemma recovered_29 :
    ∃ f : ℝ → ℝ,
      StrictMonoOn f (Set.Icc 0 1) ∧
      BddBelow (f '' Set.Icc 0 1) ∧ BddAbove (f '' Set.Icc 0 1) ∧
      (∀ k : ℕ, ¬ ContinuousAt f (1 - (1 / (k.succ : ℝ)))) ∧
      Set.Countable {x : ℝ | x ∈ Set.Icc 0 1 ∧ ¬ ContinuousAt f x} := by
  first
  | exact _root_.Real.exists_strictMonoOn_Icc_discontinuous_at_one_sub_inv_nat
  | solve | apply _root_.Real.exists_strictMonoOn_Icc_discontinuous_at_one_sub_inv_nat <;> assumption
  | solve | symm; apply _root_.Real.exists_strictMonoOn_Icc_discontinuous_at_one_sub_inv_nat <;> assumption

#print axioms recovered_29

theorem recovered_30 {I : Set ℝ} (hI : I.OrdConnected) {f : I → ℝ}
    (hf : StrictMono f) (hTop : OrderTopology ↥(Set.range f)) :
    Continuous ((StrictMono.orderIso f hf).symm) := by
  first
  | exact _root_.proposition_3_6_6
  | exact _root_.proposition_3_6_6 (I := I) (hI := hI) (f := f) (hf := hf) (hTop := hTop)
  | solve | apply _root_.proposition_3_6_6 <;> assumption
  | solve | symm; apply _root_.proposition_3_6_6 <;> assumption

#print axioms recovered_30

lemma recovered_31 :
    (let f : ℝ → ℝ := fun x => if x < 0 then x else x + 1
     let S : Set ℝ := {y : ℝ | y < 0 ∨ 1 ≤ y}
     let g : S → ℝ := fun y => if (y : ℝ) < 0 then (y : ℝ) else (y : ℝ) - 1
     ¬ ContinuousAt f 0 ∧ Set.image f Set.univ = S ∧ Continuous g) := by
  first
  | exact _root_.Real.jump_function_discontinuous_range_continuous_inverse
  | solve | apply _root_.Real.jump_function_discontinuous_range_continuous_inverse <;> assumption
  | solve | symm; apply _root_.Real.jump_function_discontinuous_range_continuous_inverse <;> assumption

#print axioms recovered_31
end Section06
end Chap03



end Recovery_F_bc7020ba945153c2e2287c46
