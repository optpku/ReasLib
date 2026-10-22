import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section02
import ReasLib.Analysis.MetricSpace.Boundary
import ReasLib.Topology.Connected
import ReasLib.Topology.Order.Interval
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ff49b3d0d3d9aece8dfe33d8

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



section Chap07
section Section02

section

variable {X : Type*} [PseudoMetricSpace X] (x : X) (δ : ℝ)

                                                                                
                                                                                 
                                       

def recovered_0 : Set X := {y : X | dist y x < δ}

                                                  

example : @recovered_0 = (by first | exact @_root_.Metric.ball | (apply _root_.Metric.ball <;> assumption) | (intros; apply _root_.Metric.ball <;> assumption)) := rfl
#print axioms recovered_0
abbrev openBall : Set X := {y : X | dist y x < δ}

                                                  

def recovered_1 : Set X := {y : X | dist y x ≤ δ}

                                                      

example : @recovered_1 = (by first | exact @_root_.Metric.closedBall | (apply _root_.Metric.closedBall <;> assumption) | (intros; apply _root_.Metric.closedBall <;> assumption)) := rfl
#print axioms recovered_1
abbrev closedBall : Set X := {y : X | dist y x ≤ δ}

                                                      

theorem recovered_2 : openBall x δ = Metric.ball x δ := by
  rfl

#print axioms recovered_2
alias «openBall_eq_metric_ball» := recovered_2

theorem recovered_3 :
    closedBall x δ = Metric.closedBall x δ := by
  rfl

#print axioms recovered_3
alias «closedBall_eq_metric_closedBall» := recovered_3
end

section

variable (x δ : ℝ)

                                                                           
                                                                               
                                                          

lemma recovered_4 :
    openBall x δ = Set.Ioo (x - δ) (x + δ) := by
  ext y; constructor
  · intro hy
    have hy' : |x - y| < δ := by
      have : |y - x| < δ := by
        simpa [openBall, Real.dist_eq] using hy
      simpa [abs_sub_comm] using this
    obtain ⟨h₁, h₂⟩ := abs_sub_lt_iff.mp hy'
    have hx : x - δ < y := by linarith
    have hy'' : y < x + δ := by linarith
    exact ⟨hx, hy''⟩
  · intro hy
    have hx : x - y < δ := by linarith [hy.1]
    have hy_lt : y - x < δ := by linarith [hy.2]
    have h : |x - y| < δ := abs_sub_lt_iff.mpr ⟨hx, hy_lt⟩
    have h' : |y - x| < δ := by simpa [abs_sub_comm] using h
    simpa [openBall, Real.dist_eq] using h'

#print axioms recovered_4
alias «real_openBall_eq_Ioo» := recovered_4

lemma recovered_5 :
    closedBall x δ = Set.Icc (x - δ) (x + δ) := by
  ext y; constructor
  · intro hy
    have hy' : |x - y| ≤ δ := by
      have : |y - x| ≤ δ := by
        simpa [closedBall, Real.dist_eq] using hy
      simpa [abs_sub_comm] using this
    obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.mp hy'
    have hx : x - δ ≤ y := by linarith
    have hy'' : y ≤ x + δ := by linarith
    exact ⟨hx, hy''⟩
  · intro hy
    have hx : x - y ≤ δ := by linarith [hy.1]
    have hy_le : y - x ≤ δ := by linarith [hy.2]
    have h : |x - y| ≤ δ := abs_sub_le_iff.mpr ⟨hx, hy_le⟩
    have h' : |y - x| ≤ δ := by simpa [abs_sub_comm] using h
    simpa [closedBall, Real.dist_eq] using h'

#print axioms recovered_5
alias «real_closedBall_eq_Icc» := recovered_5
end


lemma recovered_6
    (y : { y : ℝ // y ∈ Set.Icc (0 : ℝ) 1 }) :
    y ∈ Metric.ball
        (x :=
            (⟨0, by
              constructor <;> norm_num⟩ :
            { y : ℝ // y ∈ Set.Icc (0 : ℝ) 1 }))
        (1 / 2 : ℝ) ↔
      (y : ℝ) < (1 / 2 : ℝ) := by
  first
  | exact (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section02.0.mem_unitInterval_ball_half_iff")
  | exact (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section02.0.mem_unitInterval_ball_half_iff") (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section02.0.mem_unitInterval_ball_half_iff") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section02.0.mem_unitInterval_ball_half_iff") <;> assumption

#print axioms recovered_6
alias «mem_unitInterval_ball_half_iff» := recovered_6

lemma recovered_7 :
    Metric.ball
        (x :=
          (⟨0, by
            constructor <;> norm_num⟩ :
            { y : ℝ // y ∈ Set.Icc (0 : ℝ) 1 }))
        (1 / 2 : ℝ) =
      { y : { y : ℝ // y ∈ Set.Icc (0 : ℝ) 1 } |
        (y : ℝ) < (1 / 2 : ℝ) } := by
  first
  | exact _root_.unitInterval_ball_half
  | solve | apply _root_.unitInterval_ball_half <;> assumption
  | solve | symm; apply _root_.unitInterval_ball_half <;> assumption

#print axioms recovered_7
alias «unitInterval_ball_half» := recovered_7

def recovered_8 {X : Type*} [PseudoMetricSpace X] (V : Set X) : Prop :=
  ∀ x ∈ V, ∃ δ > 0, Metric.ball x δ ⊆ V

                                                                     

example : @recovered_8 = (by first | exact @_root_.IsOpenMetric | (apply _root_.IsOpenMetric <;> assumption) | (intros; apply _root_.IsOpenMetric <;> assumption)) := rfl
#print axioms recovered_8
abbrev IsOpenMetric {X : Type*} [PseudoMetricSpace X] (V : Set X) : Prop :=
  ∀ x ∈ V, ∃ δ > 0, Metric.ball x δ ⊆ V

                                                                     

def recovered_9 {X : Type*} [PseudoMetricSpace X] (E : Set X) : Prop :=
  IsOpenMetric (Eᶜ)

                                                                              
                                   

example : @recovered_9 = (by first | exact @_root_.IsClosedMetric | (apply _root_.IsClosedMetric <;> assumption) | (intros; apply _root_.IsClosedMetric <;> assumption)) := rfl
#print axioms recovered_9
abbrev IsClosedMetric {X : Type*} [PseudoMetricSpace X] (E : Set X) : Prop :=
  IsOpenMetric (Eᶜ)

                                                                              
                                   

theorem recovered_10 {X : Type*} [PseudoMetricSpace X] (V : Set X) :
    IsOpenMetric V ↔ IsOpen V := by
  first
  | exact _root_.isOpenMetric_iff_isOpen
  | exact _root_.isOpenMetric_iff_isOpen (X := X) (V := V)
  | solve | apply _root_.isOpenMetric_iff_isOpen <;> assumption
  | solve | symm; apply _root_.isOpenMetric_iff_isOpen <;> assumption

#print axioms recovered_10
alias «isOpenMetric_iff_isOpen» := recovered_10

theorem recovered_11 {X : Type*} [PseudoMetricSpace X]
    (E : Set X) :
    IsClosedMetric E ↔ IsClosed E := by
  simpa [IsClosedMetric] using
    (isOpenMetric_iff_isOpen (V := Eᶜ)).trans (isOpen_compl_iff (s := E))

#print axioms recovered_11
alias «isClosedMetric_iff_isClosed» := recovered_11

theorem isOpenMetric.recovered_12 {X : Type*} [PseudoMetricSpace X] {V : Set X}
    {x : X} (hV : IsOpenMetric V) (hx : x ∈ V) : V ∈ nhds x := by
  have hV' : IsOpen V := (isOpenMetric_iff_isOpen (V := V)).1 hV
  exact hV'.mem_nhds hx

#print axioms isOpenMetric.recovered_12
alias «isOpenMetric».«mem_nhds» := isOpenMetric.recovered_12

lemma recovered_13 : IsOpen (Set.Ioi (0 : ℝ)) := by
  first
  | exact _root_.isOpen_Ioi
  | solve | apply _root_.isOpen_Ioi <;> assumption
  | solve | symm; apply _root_.isOpen_Ioi <;> assumption

#print axioms recovered_13
alias «real_Ioi_zero_isOpen» := recovered_13

lemma recovered_14 : IsClosed (Set.Ici (0 : ℝ)) := by
  first
  | exact _root_.isClosed_Ici
  | solve | apply _root_.isClosed_Ici <;> assumption
  | solve | symm; apply _root_.isClosed_Ici <;> assumption

#print axioms recovered_14
alias «real_Ici_zero_isClosed» := recovered_14

lemma recovered_15 : ¬ IsOpen (Set.Ico (0 : ℝ) 1) := by
  intro h
  rcases (Metric.isOpen_iff.mp h) 0 (by simp) with ⟨ε, hεpos, hsub⟩
  have hmem : (-ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    have hlt : |ε| / 2 < ε := by
      have hpos : 0 < ε := hεpos
      have hlt' : ε / 2 < ε := by linarith
      have hεabs : |ε| = ε := abs_of_pos hpos
      simpa [hεabs] using hlt'
    have htwo : (|(2 : ℝ)|) = 2 := by norm_num
    have hdist_lt : dist (-ε / 2) (0 : ℝ) < ε := by
      simpa [Real.dist_eq, abs_div, abs_neg, htwo] using hlt
    simpa [Metric.mem_ball] using hdist_lt
  have hcontra := hsub hmem
  have : (0 : ℝ) ≤ -ε / 2 := hcontra.1
  linarith

#print axioms recovered_15
alias «real_Ico_zero_one_not_isOpen» := recovered_15

lemma recovered_16 : ¬ IsClosed (Set.Ico (0 : ℝ) 1) := by
  first
  | exact _root_.real_Ico_zero_one_not_isClosed
  | solve | apply _root_.real_Ico_zero_one_not_isClosed <;> assumption
  | solve | symm; apply _root_.real_Ico_zero_one_not_isClosed <;> assumption

#print axioms recovered_16
alias «real_Ico_zero_one_not_isClosed» := recovered_16

lemma recovered_17 {X : Type*} [PseudoMetricSpace X] [T1Space X] (x : X) :
    IsClosed ({x} : Set X) := by
  first
  | exact _root_.isClosed_singleton
  | exact _root_.isClosed_singleton (X := X) (x := x)
  | solve | apply _root_.isClosed_singleton <;> assumption
  | solve | symm; apply _root_.isClosed_singleton <;> assumption

#print axioms recovered_17
alias «singleton_isClosed» := recovered_17

lemma recovered_18 : ¬ IsOpen ({0} : Set ℝ) := by
  first
  | exact _root_.not_isOpen_singleton
  | solve | apply _root_.not_isOpen_singleton <;> assumption
  | solve | symm; apply _root_.not_isOpen_singleton <;> assumption

#print axioms recovered_18
alias «real_singleton_zero_not_isOpen» := recovered_18

lemma recovered_19 {X : Type*} [PseudoMetricSpace X]
    [Subsingleton X] (x : X) :
    IsOpen ({x} : Set X) := by
  first
  | exact _root_.isOpen_discrete
  | exact _root_.isOpen_discrete (X := X) (x := x)
  | solve | apply _root_.isOpen_discrete <;> assumption
  | solve | symm; apply _root_.isOpen_discrete <;> assumption

#print axioms recovered_19
alias «singleton_isOpen_of_subsingleton» := recovered_19

lemma recovered_20 {X : Type*} [PseudoMetricSpace X] :
    (IsOpen (∅ : Set X) ∧ IsOpen (Set.univ : Set X)) ∧
      (∀ {ι : Type*} (s : Finset ι) (V : ι → Set X),
        (∀ i, IsOpen (V i)) → IsOpen (⋂ i ∈ s, V i)) ∧
      (∀ {ι : Sort*} (V : ι → Set X),
        (∀ i, IsOpen (V i)) → IsOpen (⋃ i, V i)) := by
  first
  | exact _root_.open_sets_basic
  | exact _root_.open_sets_basic (X := X)
  | solve | apply _root_.open_sets_basic <;> assumption
  | solve | symm; apply _root_.open_sets_basic <;> assumption

#print axioms recovered_20
alias «open_sets_basic» := recovered_20

lemma recovered_21 :
    (⋂ n : ℕ, Set.Ioo (-(1 / (n.succ : ℝ))) (1 / (n.succ : ℝ))) ⊆
      ({0} : Set ℝ) := by
  first
  | exact (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section02.0.iInter_openIntervals_subset_singleton")
  | solve | apply (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section02.0.iInter_openIntervals_subset_singleton") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section02.0.iInter_openIntervals_subset_singleton") <;> assumption

#print axioms recovered_21
alias «iInter_openIntervals_subset_singleton» := recovered_21

lemma recovered_22 :
    (⋂ n : ℕ, Set.Ioo (-(1 / (n.succ : ℝ))) (1 / (n.succ : ℝ))) =
      ({0} : Set ℝ) := by
  first
  | exact _root_.iInter_openIntervals_eq_singleton
  | solve | apply _root_.iInter_openIntervals_eq_singleton <;> assumption
  | solve | symm; apply _root_.iInter_openIntervals_eq_singleton <;> assumption

#print axioms recovered_22
alias «iInter_openIntervals_eq_singleton» := recovered_22

lemma recovered_23 :
    ¬ IsOpen (⋂ n : ℕ, Set.Ioo (-(1 / (n.succ : ℝ))) (1 / (n.succ : ℝ))) := by
  first
  | exact _root_.not_isOpen_iInter_openIntervals
  | solve | apply _root_.not_isOpen_iInter_openIntervals <;> assumption
  | solve | symm; apply _root_.not_isOpen_iInter_openIntervals <;> assumption

#print axioms recovered_23
alias «not_isOpen_iInter_openIntervals» := recovered_23

lemma recovered_24 {X : Type*} [PseudoMetricSpace X] :
    (IsClosed (∅ : Set X) ∧ IsClosed (Set.univ : Set X)) ∧
      (∀ {ι : Sort*} (E : ι → Set X),
        (∀ i, IsClosed (E i)) → IsClosed (⋂ i, E i)) ∧
      (∀ {ι : Type*} (s : Finset ι) (E : ι → Set X),
        (∀ i, IsClosed (E i)) → IsClosed (⋃ i ∈ s, E i)) := by
  first
  | exact _root_.closed_sets_basic
  | exact _root_.closed_sets_basic (X := X)
  | solve | apply _root_.closed_sets_basic <;> assumption
  | solve | symm; apply _root_.closed_sets_basic <;> assumption

#print axioms recovered_24
alias «closed_sets_basic» := recovered_24

lemma recovered_25 {X : Type*} [PseudoMetricSpace X]
    (x : X) {δ : ℝ} (_hδ : 0 < δ) :
    IsOpen (openBall x δ) ∧ IsClosed (closedBall x δ) := by
  constructor
  · simp [openBall_eq_metric_ball (x := x) (δ := δ), Metric.isOpen_ball]
  · simp [closedBall_eq_metric_closedBall (x := x) (δ := δ), Metric.isClosed_closedBall]

#print axioms recovered_25
alias «openBall_isOpen_closedBall_isClosed» := recovered_25

lemma recovered_26 {a b : ℝ} (_h : a < b) :
    IsOpen (Set.Ioo a b) ∧ IsOpen (Set.Ioi a) ∧ IsOpen (Set.Iio b) ∧
      IsClosed (Set.Icc a b) ∧ IsClosed (Set.Ici a) ∧ IsClosed (Set.Iic b) := by
  first
  | exact _root_.real_intervals_open_closed
  | exact _root_.real_intervals_open_closed (a := a) (b := b) (_h := _h)
  | solve | apply _root_.real_intervals_open_closed <;> assumption
  | solve | symm; apply _root_.real_intervals_open_closed <;> assumption

#print axioms recovered_26
alias «real_intervals_open_closed» := recovered_26

lemma recovered_27 {X : Type*} {Y : Set X} (U : Set Y)
    (V : Set X) :
    Subtype.val ⁻¹' V = U ↔ V ∩ Y = Subtype.val '' U := by
  constructor
  · intro hpre
    ext x; constructor
    · intro hx
      rcases hx with ⟨hxV, hxY⟩
      refine ⟨⟨x, hxY⟩, ?_, rfl⟩
      have hxpre : ⟨x, hxY⟩ ∈ Subtype.val ⁻¹' V := by
        simpa using hxV
      simpa [hpre] using hxpre
    · intro hx
      rcases hx with ⟨y, hy, rfl⟩
      have hy' : y ∈ Subtype.val ⁻¹' V := by simpa [hpre] using hy
      have hyV : y.val ∈ V := by simpa using hy'
      exact ⟨hyV, y.property⟩
  · intro hInter
    ext y; constructor
    · intro hy
      have hy' : y.val ∈ V ∩ Y := ⟨hy, y.property⟩
      have hy'' : y.val ∈ Subtype.val '' U := by simpa [hInter] using hy'
      rcases hy'' with ⟨u, hu, hval⟩
      have : u = y := Subtype.ext hval
      simpa [this] using hu
    · intro hy
      have hy' : y.val ∈ Subtype.val '' U := ⟨y, hy, rfl⟩
      have hy'' : y.val ∈ V ∩ Y := by simpa [hInter] using hy'
      exact hy''.1

#print axioms recovered_27
alias «preimage_eq_iff_inter_image_subtype» := recovered_27

lemma recovered_28 {X : Type*} [PseudoMetricSpace X]
    {Y : Set X} {U : Set Y} :
    IsOpen U → ∃ V : Set X, IsOpen V ∧ V ∩ Y = Subtype.val '' U := by
  intro hU
  rcases
      (isOpen_induced_iff :
        IsOpen U ↔ ∃ V : Set X, IsOpen V ∧ Subtype.val ⁻¹' V = U).mp hU with
    ⟨V, hV, hpre⟩
  exact ⟨V, hV,
    (preimage_eq_iff_inter_image_subtype (U := U) (V := V)).1 hpre⟩

#print axioms recovered_28
alias «subspace_open_exists_open_superset» := recovered_28

lemma recovered_29 {X : Type*} [PseudoMetricSpace X]
    {Y : Set X} {U : Set Y} :
    (∃ V : Set X, IsOpen V ∧ V ∩ Y = Subtype.val '' U) → IsOpen U := by
  rintro ⟨V, hV, hVU⟩
  have hpre :
      Subtype.val ⁻¹' V = U :=
    (preimage_eq_iff_inter_image_subtype (U := U) (V := V)).2 hVU
  exact
    (isOpen_induced_iff :
        IsOpen U ↔ ∃ V : Set X, IsOpen V ∧ Subtype.val ⁻¹' V = U).mpr
      ⟨V, hV, hpre⟩

#print axioms recovered_29
alias «exists_open_superset_subspace_open» := recovered_29

lemma recovered_30 {X : Type*} {V U : Set X} (hUV : U ⊆ V) :
    Subtype.val '' (Subtype.val ⁻¹' U : Set V) = U := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hxU
    exact ⟨⟨x, hUV hxU⟩, hxU, rfl⟩

#print axioms recovered_30
alias «image_preimage_subtype_eq» := recovered_30

lemma recovered_31 {X : Type*} [PseudoMetricSpace X] {Y : Set X} (U : Set Y) :
    IsOpen U ↔ ∃ V : Set X, IsOpen V ∧ V ∩ Y = Subtype.val '' U := by
  constructor
  · exact subspace_open_exists_open_superset (U := U)
  · exact exists_open_superset_subspace_open (U := U)

#print axioms recovered_31
alias «subspace_open_iff» := recovered_31

lemma recovered_32 {X : Type*} [PseudoMetricSpace X] {V U : Set X}
    (hV : IsOpen V) (hUV : U ⊆ V) :
    IsOpen (Subtype.val ⁻¹' U : Set V) ↔ IsOpen U := by
  constructor
  · intro hUsub
    rcases
        (subspace_open_iff
            (U := (Subtype.val ⁻¹' U : Set V))).1
          hUsub with
      ⟨W, hWopen, hW⟩
    have himage :
        Subtype.val '' (Subtype.val ⁻¹' U : Set V) = U :=
      image_preimage_subtype_eq (V := V) (U := U) hUV
    have hW' : W ∩ V = U := by simpa [himage] using hW
    have hopen : IsOpen (W ∩ V) := hWopen.inter hV
    simpa [hW'] using hopen
  · intro hUopen
    refine
      (subspace_open_iff
          (U := (Subtype.val ⁻¹' U : Set V))).2
        ?_
    have hUV' : U ∩ V = U := Set.inter_eq_left.mpr hUV
    have himage :
        Subtype.val '' (Subtype.val ⁻¹' U : Set V) = U :=
      image_preimage_subtype_eq (V := V) (U := U) hUV
    refine ⟨U, hUopen, ?_⟩
    simp [hUV', himage]

#print axioms recovered_32
alias «open_in_open_subspace_iff» := recovered_32

lemma recovered_33 {X : Type*} [PseudoMetricSpace X]
    {E F : Set X} (hE : IsClosed E) (hFE : F ⊆ E) :
    IsClosed (Subtype.val ⁻¹' F : Set E) ↔ IsClosed F := by
  constructor
  · intro hFsub
    rcases
        (isClosed_induced_iff :
            IsClosed (Subtype.val ⁻¹' F : Set E) ↔
              ∃ C : Set X, IsClosed C ∧
                Subtype.val ⁻¹' C =
                  (Subtype.val ⁻¹' F : Set E)).mp hFsub with
      ⟨C, hCclosed, hpre⟩
    have hCE :
        C ∩ E = Subtype.val '' (Subtype.val ⁻¹' F : Set E) :=
      (preimage_eq_iff_inter_image_subtype
          (U := (Subtype.val ⁻¹' F : Set E)) (V := C)).1 hpre
    have hCE' : C ∩ E = F := by
      have himage :
          Subtype.val '' (Subtype.val ⁻¹' F : Set E) = F :=
        image_preimage_subtype_eq (V := E) (U := F) hFE
      simpa [himage] using hCE
    have hclosed_inter : IsClosed (C ∩ E) := hCclosed.inter hE
    simpa [hCE'] using hclosed_inter
  · intro hF
    refine
      (isClosed_induced_iff :
          IsClosed (Subtype.val ⁻¹' F : Set E) ↔
            ∃ C : Set X, IsClosed C ∧
              Subtype.val ⁻¹' C =
                (Subtype.val ⁻¹' F : Set E)).mpr ?_
    exact ⟨F, hF, rfl⟩

#print axioms recovered_33
alias «closed_in_closed_subspace_iff» := recovered_33

def recovered_34 (X : Type*) [PseudoMetricSpace X] : Prop :=
  Nonempty X ∧
    ∀ V : Set X, IsOpen V → IsClosed V → V = (∅ : Set X) ∨ V = Set.univ

                                                             
                    

example : @recovered_34 = (by first | exact @_root_.IsConnectedMetricSpace | (apply _root_.IsConnectedMetricSpace <;> assumption) | (intros; apply _root_.IsConnectedMetricSpace <;> assumption)) := rfl
#print axioms recovered_34
abbrev IsConnectedMetricSpace (X : Type*) [PseudoMetricSpace X] : Prop :=
  Nonempty X ∧
    ∀ V : Set X, IsOpen V → IsClosed V → V = (∅ : Set X) ∨ V = Set.univ

                                                             
                    

theorem recovered_35 (X : Type*)
    [PseudoMetricSpace X] :
    IsConnectedMetricSpace X ↔ ConnectedSpace X := by
  first
  | exact _root_.isConnectedMetricSpace_iff_connectedSpace
  | exact _root_.isConnectedMetricSpace_iff_connectedSpace (X := X)
  | solve | apply _root_.isConnectedMetricSpace_iff_connectedSpace <;> assumption
  | solve | symm; apply _root_.isConnectedMetricSpace_iff_connectedSpace <;> assumption

#print axioms recovered_35
alias «isConnectedMetricSpace_iff_connectedSpace» := recovered_35

def recovered_36 {X : Type*} [PseudoMetricSpace X] (A : Set X) : Prop :=
  IsConnected A

                                                                               
                                                                    
                                                                             
                             

theorem recovered_owner_equation_36 {X : Type*} [PseudoMetricSpace X] (A : Set X) : recovered_36 (X := X) (A := A) = (_root_.IsConnected A) := by
  rfl

#print axioms recovered_owner_equation_36
#print axioms recovered_36
abbrev IsConnectedSubset {X : Type*} [PseudoMetricSpace X] (A : Set X) : Prop :=
  IsConnected A

                                                                               
                                                                    
                                                                             
                             

lemma recovered_37 {X : Type*} [PseudoMetricSpace X]
    {S : Set X} (hS : S.Nonempty) :
    ¬ IsConnectedSubset S ↔
      ∃ U₁ U₂ : Set X,
        IsOpen U₁ ∧ IsOpen U₂ ∧
          U₁ ∩ U₂ ∩ S = (∅ : Set X) ∧
          (U₁ ∩ S).Nonempty ∧ (U₂ ∩ S).Nonempty ∧
          S = (U₁ ∩ S) ∪ (U₂ ∩ S) := by
  classical
  have hconn : ¬ IsConnectedSubset S ↔ ¬ IsPreconnected S := by
    constructor
    · intro h
      exact fun hpre => h ⟨hS, hpre⟩
    · intro hpre
      exact fun hconn => hpre hconn.2
  constructor
  · intro hdisc
    have hpre : ¬ IsPreconnected S := hconn.mp hdisc
    have hpre' :
        ∃ U₁ U₂ : Set X,
          IsOpen U₁ ∧ IsOpen U₂ ∧ S ⊆ U₁ ∪ U₂ ∧
            (S ∩ U₁).Nonempty ∧ (S ∩ U₂).Nonempty ∧
            S ∩ (U₁ ∩ U₂) = (∅ : Set X) := by
      classical
      have hpre'' :
          ¬ ∀ U₁ U₂ : Set X,
            IsOpen U₁ → IsOpen U₂ → S ⊆ U₁ ∪ U₂ →
              (S ∩ U₁).Nonempty → (S ∩ U₂).Nonempty →
              (S ∩ (U₁ ∩ U₂)).Nonempty := by
        simpa [IsPreconnected] using hpre
      push_neg at hpre''
      exact hpre''
    rcases hpre' with
      ⟨U₁, U₂, hU₁open, hU₂open, hcover, hU₁ne, hU₂ne, hdisj⟩
    have hdisj' : U₁ ∩ U₂ ∩ S = (∅ : Set X) := by
      simpa [Set.inter_assoc, Set.inter_comm] using hdisj
    refine ⟨U₁, U₂, hU₁open, hU₂open, hdisj', ?_, ?_, ?_⟩
    · simpa [Set.inter_comm] using hU₁ne
    · simpa [Set.inter_comm] using hU₂ne
    · apply subset_antisymm
      · intro x hx
        have hx' : x ∈ U₁ ∪ U₂ := hcover hx
        rcases hx' with hxU₁ | hxU₂
        · exact Or.inl ⟨hxU₁, hx⟩
        · exact Or.inr ⟨hxU₂, hx⟩
      · intro x hx
        rcases hx with hx | hx
        · exact hx.2
        · exact hx.2
  · intro h
    rcases h with ⟨U₁, U₂, hU₁open, hU₂open, hdisj, hU₁ne, hU₂ne, hcoverEq⟩
    have hcover : S ⊆ U₁ ∪ U₂ := by
      intro x hx
      have hx' : x ∈ (U₁ ∩ S) ∪ (U₂ ∩ S) := hcoverEq ▸ hx
      rcases hx' with hx' | hx'
      · exact Or.inl hx'.1
      · exact Or.inr hx'.1
    have hpre : ¬ IsPreconnected S := by
      intro hpre
      have hinter : (U₁ ∩ U₂ ∩ S).Nonempty := by
        have h := hpre U₁ U₂ hU₁open hU₂open hcover
            (by simpa [Set.inter_comm] using hU₁ne)
            (by simpa [Set.inter_comm] using hU₂ne)
        simpa [Set.inter_assoc, Set.inter_comm] using h
      cases hdisj ▸ hinter with
      | intro x hx => cases hx
    exact hconn.mpr hpre

#print axioms recovered_37
alias «disconnected_iff_exists_open_separation» := recovered_37

lemma recovered_38 {S : Set ℝ} {z : ℝ} (hz : z ∉ S) :
    S ⊆ Set.Iio z ∪ Set.Ioi z := by
  intro s hs
  have hsz : s ≠ z := by
    intro h
    exact hz (h ▸ hs)
  rcases lt_or_gt_of_ne hsz with hlt | hgt
  · exact Or.inl hlt
  · exact Or.inr hgt

#print axioms recovered_38
alias «subset_union_Iio_Ioi_of_not_mem» := recovered_38

lemma recovered_39 {S : Set ℝ} {x y z : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hxz : x < z) (hzy : z < y) (hz : z ∉ S) :
    ¬ IsConnectedSubset (S : Set ℝ) := by
  classical
  have hS : S.Nonempty := ⟨x, hx⟩
  refine
    (disconnected_iff_exists_open_separation (S := S) hS).2 ?_
  refine ⟨Set.Iio z, Set.Ioi z, isOpen_Iio, isOpen_Ioi, ?_, ?_, ?_, ?_⟩
  · have hIioIoi : Set.Iio z ∩ Set.Ioi z = (∅ : Set ℝ) := by
      ext u; constructor
      · intro h
        rcases h with ⟨h₁, h₂⟩
        have h₁' : u < z := h₁
        have h₂' : z < u := h₂
        exact (lt_asymm h₁' h₂')
      · intro h
        cases h
    simp [hIioIoi]
  · exact ⟨x, ⟨hxz, hx⟩⟩
  · exact ⟨y, ⟨hzy, hy⟩⟩
  · apply subset_antisymm
    · intro s hs
      have hmem :
          s ∈ Set.Iio z ∪ Set.Ioi z :=
        subset_union_Iio_Ioi_of_not_mem (S := S) (z := z) hz hs
      rcases hmem with hlt | hgt
      · exact Or.inl ⟨hlt, hs⟩
      · exact Or.inr ⟨hgt, hs⟩
    · intro s hs
      rcases hs with hs | hs
      · exact hs.2
      · exact hs.2

#print axioms recovered_39
alias «real_set_disconnected_of_gap» := recovered_39

lemma recovered_40 {S : Set ℝ} (hS : S.Nonempty) :
    IsConnected S ↔ Set.OrdConnected S ∨ ∃ x : ℝ, S = ({x} : Set ℝ) := by
  first
  | exact _root_.real_connected_iff_interval_or_singleton
  | exact _root_.real_connected_iff_interval_or_singleton (S := S) (hS := hS)
  | solve | apply _root_.real_connected_iff_interval_or_singleton <;> assumption
  | solve | symm; apply _root_.real_connected_iff_interval_or_singleton <;> assumption

#print axioms recovered_40
alias «real_connected_iff_interval_or_singleton» := recovered_40
section


noncomputable local instance recovered_41 :
    PseudoMetricSpace Bool :=
  PseudoMetricSpace.induced (fun b : Bool => if b then (1 : ℝ) else 0) inferInstance


example : @recovered_41 = (by first | exact @_root_.discretePseudoMetricSpaceBool | (apply _root_.discretePseudoMetricSpaceBool <;> assumption) | (intros; apply _root_.discretePseudoMetricSpaceBool <;> assumption)) := rfl
#print axioms recovered_41
noncomputable abbrev discretePseudoMetricSpaceBool := @recovered_41

noncomputable local instance recovered_42 : UniformSpace Bool :=
  (inferInstance : PseudoMetricSpace Bool).toUniformSpace


#print axioms recovered_42

noncomputable local instance recovered_43 : TopologicalSpace Bool :=
  (inferInstance : UniformSpace Bool).toTopologicalSpace

                                                                              
                                                                              
                                                  

#print axioms recovered_43

lemma recovered_44 :
    Metric.ball (x := true) (2 : ℝ) = (Set.univ : Set Bool) ∧
      ¬ IsConnected (Set.univ : Set Bool) := by
  first
  | exact _root_.discrete_two_point_ball_not_connected
  | solve | apply _root_.discrete_two_point_ball_not_connected <;> assumption
  | solve | symm; apply _root_.discrete_two_point_ball_not_connected <;> assumption

#print axioms recovered_44
alias «discrete_two_point_ball_not_connected» := recovered_44
end

                                                                              
                                                              

def recovered_45 {X : Type*} [PseudoMetricSpace X] (A : Set X) : Set X :=
  ⋂₀ {E : Set X | IsClosed E ∧ A ⊆ E}

                                                                               
                       

example : @recovered_45 = (by first | exact @_root_.closure | (apply _root_.closure <;> assumption) | (intros; apply _root_.closure <;> assumption)) := rfl
#print axioms recovered_45
abbrev closureByClosed {X : Type*} [PseudoMetricSpace X] (A : Set X) : Set X :=
  ⋂₀ {E : Set X | IsClosed E ∧ A ⊆ E}

                                                                               
                       

theorem recovered_46 {X : Type*} [PseudoMetricSpace X]
    (A : Set X) : closureByClosed A = closure A := by
  rfl

#print axioms recovered_46
alias «closureByClosed_eq_closure» := recovered_46

lemma recovered_47 {X : Type*} [PseudoMetricSpace X] (A : Set X) :
    IsClosed (closure A) ∧ A ⊆ closure A ∧ (IsClosed A → closure A = A) := by
  first
  | exact _root_.closure_properties
  | exact _root_.closure_properties (X := X) (A := A)
  | solve | apply _root_.closure_properties <;> assumption
  | solve | symm; apply _root_.closure_properties <;> assumption

#print axioms recovered_47
alias «closure_properties» := recovered_47

lemma recovered_48 :
    closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 := by
  simp [closure_Ioo (a := (0 : ℝ)) (b := 1)]

#print axioms recovered_48
alias «closure_openInterval_zero_one» := recovered_48

lemma recovered_49 :
    Subtype.val '' {x : Set.Ioi (0 : ℝ) | (x : ℝ) < 1} = Set.Ioo (0 : ℝ) 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section02.0.image_subtype_lt_one_eq_Ioo")
  | solve | apply (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section02.0.image_subtype_lt_one_eq_Ioo") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section02.0.image_subtype_lt_one_eq_Ioo") <;> assumption

#print axioms recovered_49
alias «image_subtype_lt_one_eq_Ioo» := recovered_49

lemma recovered_50 (x : Set.Ioi (0 : ℝ)) :
    x ∈ closure ({x : Set.Ioi (0 : ℝ) | (x : ℝ) < 1}) ↔
      (x : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
  have h :=
    (Topology.IsInducing.subtypeVal :
      Topology.IsInducing (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)).closure_eq_preimage_closure_image
        ({x : Set.Ioi (0 : ℝ) | (x : ℝ) < 1})
  simp [h, image_subtype_lt_one_eq_Ioo]

#print axioms recovered_50
alias «closure_subtype_rewrite» := recovered_50

lemma recovered_51 (x : Set.Ioi (0 : ℝ)) :
    (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 ↔ (x : ℝ) ≤ 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section02.0.mem_target_set_iff_le_one")
  | exact (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section02.0.mem_target_set_iff_le_one") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section02.0.mem_target_set_iff_le_one") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section02.0.mem_target_set_iff_le_one") <;> assumption

#print axioms recovered_51
alias «mem_target_set_iff_le_one» := recovered_51

lemma recovered_52 :
    closure ({x : Set.Ioi (0 : ℝ) | (x : ℝ) < 1}) =
      {x : Set.Ioi (0 : ℝ) | (x : ℝ) ≤ 1} := by
  first
  | exact _root_.closure_Ioo_in_Ioi_eq_Ioc
  | solve | apply _root_.closure_Ioo_in_Ioi_eq_Ioc <;> assumption
  | solve | symm; apply _root_.closure_Ioo_in_Ioi_eq_Ioc <;> assumption

#print axioms recovered_52
alias «closure_Ioo_in_Ioi_eq_Ioc» := recovered_52

lemma recovered_53 {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {x : X} :
    x ∈ closure A ↔
      ∀ δ > 0, (Metric.ball x δ ∩ A).Nonempty := by
  constructor
  · intro hx δ hδ
    rcases (Metric.mem_closure_iff.mp hx) δ hδ with ⟨y, hyA, hyδ⟩
    refine ⟨y, ?_, hyA⟩
    have : dist y x < δ := by simpa [dist_comm] using hyδ
    simpa [Metric.ball] using this
  · intro h
    refine (Metric.mem_closure_iff : x ∈ closure A ↔ _).2 ?_
    intro δ hδ
    rcases h δ hδ with ⟨y, hyBall, hyA⟩
    have : dist x y < δ := by
      have : dist y x < δ := by simpa [Metric.ball] using hyBall
      simpa [dist_comm] using this
    exact ⟨y, hyA, this⟩

#print axioms recovered_53
alias «mem_closure_iff_ball_intersects» := recovered_53

def recovered_54 {X : Type*} [PseudoMetricSpace X] (A : Set X) : Set X :=
  {x | x ∈ A ∧ ∃ δ > 0, Metric.ball x δ ⊆ A}

                                                                               
                                          

example : @recovered_54 = (by first | exact @_root_.metricInterior | (apply _root_.metricInterior <;> assumption) | (intros; apply _root_.metricInterior <;> assumption)) := rfl
#print axioms recovered_54
abbrev metricInterior {X : Type*} [PseudoMetricSpace X] (A : Set X) : Set X :=
  {x | x ∈ A ∧ ∃ δ > 0, Metric.ball x δ ⊆ A}

                                                                               
                                          

theorem recovered_55 {X : Type*} [PseudoMetricSpace X]
    (A : Set X) : metricInterior A = interior A := by
  first
  | exact _root_.metricInterior_eq_interior
  | exact _root_.metricInterior_eq_interior (X := X) (A := A)
  | solve | apply _root_.metricInterior_eq_interior <;> assumption
  | solve | symm; apply _root_.metricInterior_eq_interior <;> assumption

#print axioms recovered_55
alias «metricInterior_eq_interior» := recovered_55

def recovered_56 {X : Type*} [PseudoMetricSpace X] (A : Set X) : Set X :=
  closure A \ metricInterior A

                                                                             
            

example : @recovered_56 = (by first | exact @_root_.metricBoundary | (apply _root_.metricBoundary <;> assumption) | (intros; apply _root_.metricBoundary <;> assumption)) := rfl
#print axioms recovered_56
abbrev metricBoundary {X : Type*} [PseudoMetricSpace X] (A : Set X) : Set X :=
  closure A \ metricInterior A

                                                                             
            

theorem recovered_57 {X : Type*} [PseudoMetricSpace X]
    (A : Set X) : metricBoundary A = frontier A := by
  first
  | exact _root_.metricBoundary_eq_frontier
  | exact _root_.metricBoundary_eq_frontier (X := X) (A := A)
  | solve | apply _root_.metricBoundary_eq_frontier <;> assumption
  | solve | symm; apply _root_.metricBoundary_eq_frontier <;> assumption

#print axioms recovered_57
alias «metricBoundary_eq_frontier» := recovered_57

lemma recovered_58 :
    closure (Set.Ioc (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 ∧
      interior (Set.Ioc (0 : ℝ) 1) = Set.Ioo (0 : ℝ) 1 ∧
      frontier (Set.Ioc (0 : ℝ) 1) = ({0, 1} : Set ℝ) := by
  first
  | exact _root_.closure_interior_boundary_Ioc_zero_one
  | solve | apply _root_.closure_interior_boundary_Ioc_zero_one <;> assumption
  | solve | symm; apply _root_.closure_interior_boundary_Ioc_zero_one <;> assumption

#print axioms recovered_58
alias «closure_interior_boundary_Ioc_zero_one» := recovered_58

lemma recovered_59 :
    closure ({true} : Set Bool) = ({true} : Set Bool) ∧
      interior ({true} : Set Bool) = ({true} : Set Bool) ∧
      frontier ({true} : Set Bool) = (∅ : Set Bool) := by
  first
  | exact _root_.closure_interior_boundary_discrete_pair
  | solve | apply _root_.closure_interior_boundary_discrete_pair <;> assumption
  | solve | symm; apply _root_.closure_interior_boundary_discrete_pair <;> assumption

#print axioms recovered_59
alias «closure_interior_boundary_discrete_pair» := recovered_59

lemma recovered_60 {X : Type*} [PseudoMetricSpace X]
    (A : Set X) : IsOpen (interior A) ∧ IsClosed (frontier A) := by
  first
  | exact _root_.interior_open_boundary_closed
  | exact _root_.interior_open_boundary_closed (X := X) (A := A)
  | solve | apply _root_.interior_open_boundary_closed <;> assumption
  | solve | symm; apply _root_.interior_open_boundary_closed <;> assumption

#print axioms recovered_60
alias «interior_open_boundary_closed» := recovered_60

lemma recovered_61 {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {x : X} :
    x ∉ interior A ↔ ∀ δ > 0, (Metric.ball x δ ∩ Aᶜ).Nonempty := by
  classical
  constructor
  · intro hx δ hδ
    by_contra hEmpty
    have hsubset : Metric.ball x δ ⊆ A := by
      intro y hy
      by_contra hyA
      exact hEmpty ⟨y, hy, hyA⟩
    have hx_ball : x ∈ Metric.ball x δ := by
      have : dist x x < δ := by simpa using hδ
      simpa [Metric.ball] using this
    have hball_open : IsOpen (Metric.ball x δ) := Metric.isOpen_ball
    have hball_interior : Metric.ball x δ ⊆ interior A :=
      interior_maximal hsubset hball_open
    exact hx (hball_interior hx_ball)
  · intro h hxint
    rcases (Metric.isOpen_iff.mp isOpen_interior) x hxint with
      ⟨δ, hδ, hsubset⟩
    have hsubsetA : Metric.ball x δ ⊆ A :=
      Set.Subset.trans hsubset interior_subset
    rcases h δ hδ with ⟨y, hyBall, hyCompl⟩
    exact hyCompl (hsubsetA hyBall)

#print axioms recovered_61
alias «not_mem_interior_iff_ball_meets_compl» := recovered_61

lemma recovered_62 {X : Type*}
    [PseudoMetricSpace X] (A : Set X) :
    IsOpen (metricInterior A) ∧ IsClosed (metricBoundary A) := by
  first
  | exact _root_.metricInterior_open_metricBoundary_closed
  | exact _root_.metricInterior_open_metricBoundary_closed (X := X) (A := A)
  | solve | apply _root_.metricInterior_open_metricBoundary_closed <;> assumption
  | solve | symm; apply _root_.metricInterior_open_metricBoundary_closed <;> assumption

#print axioms recovered_62
alias «metricInterior_open_metricBoundary_closed» := recovered_62

lemma recovered_63 {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {x : X} :
    x ∈ frontier A ↔
      ∀ δ > 0,
        (Metric.ball x δ ∩ A).Nonempty ∧ (Metric.ball x δ ∩ Aᶜ).Nonempty := by
  first
  | exact _root_.Metric.mem_frontier_iff_ball_intersects
  | exact _root_.Metric.mem_frontier_iff_ball_intersects (X := X) (A := A) (x := x)
  | solve | apply _root_.Metric.mem_frontier_iff_ball_intersects <;> assumption
  | solve | symm; apply _root_.Metric.mem_frontier_iff_ball_intersects <;> assumption

#print axioms recovered_63
alias «mem_frontier_iff_ball_intersects» := recovered_63

lemma recovered_64 {X : Type*} [PseudoMetricSpace X]
    (A : Set X) : frontier A = closure A ∩ closure (Aᶜ) := by
  first
  | exact _root_.frontier_eq_closure_inter_closure
  | exact _root_.frontier_eq_closure_inter_closure (X := X) (A := A)
  | solve | apply _root_.frontier_eq_closure_inter_closure <;> assumption
  | solve | symm; apply _root_.frontier_eq_closure_inter_closure <;> assumption

#print axioms recovered_64
alias «frontier_eq_closure_inter_closure_compl» := recovered_64
end Section02
end Chap07



end Recovery_F_ff49b3d0d3d9aece8dfe33d8
