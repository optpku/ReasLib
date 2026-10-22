import Lean
import Mathlib
import Analysis2_Tao_2022.Chap02.section01
import ReasLib.Topology.Neighborhood
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1047aa97f8a39da00c3172e2



section Chap02
section Section01

                                                                                                   
                                                                              
                                                                                              

abbrev recovered_0 {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (x0 : X) : Prop :=
  ContinuousAt f x0

                                                                                         

example : @recovered_0 = (by first | exact @_root_.IsContinuousAt | (apply _root_.IsContinuousAt <;> assumption) | (intros; apply _root_.IsContinuousAt <;> assumption)) := rfl
#print axioms recovered_0
abbrev IsContinuousAt {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (x0 : X) : Prop :=
  ContinuousAt f x0

                                                                                         

abbrev recovered_1 {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  ∀ x : X, IsContinuousAt f x

                                                                                             
                                                                 

example : @recovered_1 = (by first | exact @_root_.IsContinuous | (apply _root_.IsContinuous <;> assumption) | (intros; apply _root_.IsContinuous <;> assumption)) := rfl
#print axioms recovered_1
abbrev IsContinuous {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  ∀ x : X, IsContinuousAt f x

                                                                                             
                                                                 

theorem recovered_2 {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    Continuous f → Continuous (fun x => (f x) ^ 2) := by
  intro hf
  simpa [pow_two] using hf.mul hf

#print axioms recovered_2
alias «continuous_sq_of_continuous» := recovered_2

lemma recovered_3
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (x0 : X) :
    IsContinuousAt f x0 ↔
      ∀ V : Set Y, IsOpen V → f x0 ∈ V →
        ∃ U : Set X, IsOpen U ∧ x0 ∈ U ∧ f '' U ⊆ V := by
  first
  | exact _root_.continuousAt_iff_exists_open_image_subset
  | exact _root_.continuousAt_iff_exists_open_image_subset (X := X) (Y := Y) (f := f) (x0 := x0)
  | solve | apply _root_.continuousAt_iff_exists_open_image_subset <;> assumption
  | solve | symm; apply _root_.continuousAt_iff_exists_open_image_subset <;> assumption

#print axioms recovered_3
alias «helperForTheorem_2_1_openImage_iff_continuousAt» := recovered_3

theorem recovered_4
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (x0 : X) :
    (IsContinuousAt f x0 ↔
      ∀ x : ℕ → X, Filter.Tendsto x Filter.atTop (nhds x0) →
        Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x0))) ∧
    (IsContinuousAt f x0 ↔
      ∀ V : Set Y, IsOpen V → f x0 ∈ V →
        ∃ U : Set X, IsOpen U ∧ x0 ∈ U ∧ f '' U ⊆ V) := by
  first
  | exact _root_.continuity_preserves_convergence
  | exact _root_.continuity_preserves_convergence (X := X) (Y := Y) (f := f) (x0 := x0)
  | solve | apply _root_.continuity_preserves_convergence <;> assumption
  | solve | symm; apply _root_.continuity_preserves_convergence <;> assumption

#print axioms recovered_4
alias «continuity_preserves_convergence» := recovered_4

theorem recovered_5 {X : Type*} [MetricSpace X] (E : Set X) :
    IsContinuous (Subtype.val : E → X) := by
  intro x
  simpa [IsContinuousAt] using (continuousAt_subtype_val (x:=x))

#print axioms recovered_5
alias «isContinuous_inclusion_subtype» := recovered_5

lemma recovered_6
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) :
    IsContinuous f ↔ Continuous f := by
  first
  | exact _root_.continuous_iff_continuousAt
  | exact _root_.continuous_iff_continuousAt (X := X) (Y := Y) (f := f)
  | solve | apply _root_.continuous_iff_continuousAt <;> assumption
  | solve | symm; apply _root_.continuous_iff_continuousAt <;> assumption

#print axioms recovered_6
alias «helperForTheorem_2_2_isContinuous_iff_continuous» := recovered_6

theorem recovered_7
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) :
    (IsContinuous f ↔
      ∀ x0 : X, ∀ x : ℕ → X, Filter.Tendsto x Filter.atTop (nhds x0) →
        Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x0))) ∧
    (IsContinuous f ↔
      ∀ V : Set Y, IsOpen V → IsOpen (f ⁻¹' V)) ∧
    (IsContinuous f ↔
      ∀ F : Set Y, IsClosed F → IsClosed (f ⁻¹' F)) := by
  first
  | exact _root_.continuous_iff_sequential_iff_preimage_open_iff_preimage_closed
  | exact _root_.continuous_iff_sequential_iff_preimage_open_iff_preimage_closed (X := X) (Y := Y) (f := f)
  | solve | apply _root_.continuous_iff_sequential_iff_preimage_open_iff_preimage_closed <;> assumption
  | solve | symm; apply _root_.continuous_iff_sequential_iff_preimage_open_iff_preimage_closed <;> assumption

#print axioms recovered_7
alias «continuous_iff_sequential_iff_preimage_open_iff_preimage_closed» := recovered_7

lemma recovered_8
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (E : Set X) (x0 : E) :
    IsContinuousAt f x0 → IsContinuousAt (fun x : E => f x) x0 := by
  intro hcont
  have hcont' : ContinuousAt f x0 := by
    simpa [IsContinuousAt] using hcont
  have hcomp : ContinuousAt (fun x : E => f x) x0 :=
    hcont'.comp (continuousAt_subtype_val (x:=x0))
  simpa [IsContinuousAt] using hcomp

#print axioms recovered_8
alias «helperForProposition_2_3_restrict_isContinuousAt» := recovered_8

lemma recovered_9
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (E : Set X) :
    IsContinuous f → IsContinuous (fun x : E => f x) := by
  intro hcont x0
  have hcontAt : IsContinuousAt f x0 := hcont x0
  exact helperForProposition_2_3_restrict_isContinuousAt f E x0 hcontAt

#print axioms recovered_9
alias «helperForProposition_2_3_restrict_isContinuous» := recovered_9

theorem recovered_10
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (E : Set X) :
    (∀ x0 : E, IsContinuousAt f x0 → IsContinuousAt (fun x : E => f x) x0) ∧
    (IsContinuous f → IsContinuous (fun x : E => f x)) := by
  first
  | exact _root_.continuous_restrict_of_continuous
  | exact _root_.continuous_restrict_of_continuous (X := X) (Y := Y) (f := f) (E := E)
  | solve | apply _root_.continuous_restrict_of_continuous <;> assumption
  | solve | symm; apply _root_.continuous_restrict_of_continuous <;> assumption

#print axioms recovered_10
alias «continuous_restrict_of_continuous» := recovered_10

theorem recovered_11
    {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] :
    (∀ (f : X → Y) (g : Y → Z) (x0 : X),
      IsContinuousAt f x0 → IsContinuousAt g (f x0) →
        IsContinuousAt (fun x => g (f x)) x0) ∧
    (∀ (f : X → Y) (g : Y → Z),
      IsContinuous f → IsContinuous g → IsContinuous (fun x => g (f x))) := by
  first
  | exact _root_.continuity_preserved_by_composition
  | exact _root_.continuity_preserved_by_composition (X := X) (Y := Y) (Z := Z)
  | solve | apply _root_.continuity_preserved_by_composition <;> assumption
  | solve | symm; apply _root_.continuity_preserved_by_composition <;> assumption

#print axioms recovered_11
alias «continuity_preserved_by_composition» := recovered_11

theorem recovered_12
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (E : Set Y)
    (hE : ∀ x, f x ∈ E) (x0 : X) :
    IsContinuousAt f x0 ↔ IsContinuousAt (Set.codRestrict f E hE) x0 := by
  first
  | exact _root_.continuousAt_codRestrict_iff
  | exact _root_.continuousAt_codRestrict_iff (X := X) (Y := Y) (f := f) (E := E) (hE := hE) (x0 := x0)
  | solve | apply _root_.continuousAt_codRestrict_iff <;> assumption
  | solve | symm; apply _root_.continuousAt_codRestrict_iff <;> assumption

#print axioms recovered_12
alias «continuousAt_codomainRestrict_iff» := recovered_12
end Section01
end Chap02



end Recovery_F_1047aa97f8a39da00c3172e2
