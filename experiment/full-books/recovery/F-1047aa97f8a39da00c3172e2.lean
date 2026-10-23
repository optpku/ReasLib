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

                                                                                         

theorem recovered_owner_equation_0 {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (x0 : X) : recovered_0 (X := X) (Y := Y) (f := f) (x0 := x0) = (_root_.ContinuousAt f x0) := by rfl
#print axioms recovered_owner_equation_0
#print axioms recovered_0
abbrev IsContinuousAt {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (x0 : X) : Prop :=
  ContinuousAt f x0

                                                                                         

abbrev recovered_1 {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  ∀ x : X, IsContinuousAt f x

                                                                                             
                                                                 

theorem recovered_owner_equation_1 {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : recovered_1 (X := X) (Y := Y) (f := f) = (_root_.Continuous f) := by exact propext (continuous_iff_continuousAt (f := f)).symm
#print axioms recovered_owner_equation_1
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
  refine And.intro ?_ ?_
  · simpa [IsContinuousAt, ContinuousAt, Function.comp] using
      (tendsto_nhds_iff_seq_tendsto (f:=f) (a:=x0) (b:=f x0))
  · simpa using helperForTheorem_2_1_openImage_iff_continuousAt f x0

/-  Proposition 2.2: Let `(X, d)` be a metric space and let `(E, d|_{E × E})` be a subspace of
`(X, d)`. The inclusion map `ι_{E → X} : E → X`, defined by `ι_{E → X}(x) = x`, is continuous. -/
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
  refine And.intro ?_ (And.intro ?_ ?_)
  · constructor
    · intro hcont x0 x hx
      have hcontAt : IsContinuousAt f x0 := hcont x0
      have hseqEquiv := (continuity_preserves_convergence f x0).1
      have hseq :
          ∀ x : ℕ → X, Filter.Tendsto x Filter.atTop (nhds x0) →
            Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x0)) :=
        hseqEquiv.mp hcontAt
      exact hseq x hx
    · intro hseq x0
      have hseqAt :
          ∀ x : ℕ → X, Filter.Tendsto x Filter.atTop (nhds x0) →
            Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x0)) :=
        hseq x0
      have hseqEquiv := (continuity_preserves_convergence f x0).1
      exact hseqEquiv.mpr hseqAt
  · constructor
    · intro hcont V hV
      have hcont' : Continuous f :=
        (helperForTheorem_2_2_isContinuous_iff_continuous f).1 hcont
      exact (continuous_def (f:=f)).1 hcont' V hV
    · intro hopen
      have hcont' : Continuous f := by
        refine (continuous_def (f:=f)).2 ?_
        intro V hV
        exact hopen V hV
      exact (helperForTheorem_2_2_isContinuous_iff_continuous f).2 hcont'
  · constructor
    · intro hcont F hF
      have hcont' : Continuous f :=
        (helperForTheorem_2_2_isContinuous_iff_continuous f).1 hcont
      exact (continuous_iff_isClosed (f:=f)).1 hcont' F hF
    · intro hclosed
      have hcont' : Continuous f := by
        refine (continuous_iff_isClosed (f:=f)).2 ?_
        intro F hF
        exact hclosed F hF
      exact (helperForTheorem_2_2_isContinuous_iff_continuous f).2 hcont'

/-  Helper for Proposition 2.3: continuity at a point is preserved under restriction to a subset. -/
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
  constructor
  · intro x0 hcont
    exact helperForProposition_2_3_restrict_isContinuousAt f E x0 hcont
  · intro hcont
    exact helperForProposition_2_3_restrict_isContinuous f E hcont

/-  Theorem 2.3 (Continuity preserved by composition): Let `(X,d_X)`, `(Y,d_Y)`, and `(Z,d_Z)` be
metric spaces. (a) If `f : X → Y` is continuous at `x0` and `g : Y → Z` is continuous at `f x0`,
then `g ∘ f` is continuous at `x0`. (b) If `f` is continuous on `X` and `g` is continuous on `Y`,
then `g ∘ f` is continuous on `X`. -/
#print axioms recovered_10
alias «continuous_restrict_of_continuous» := recovered_10

theorem recovered_11
    {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] :
    (∀ (f : X → Y) (g : Y → Z) (x0 : X),
      IsContinuousAt f x0 → IsContinuousAt g (f x0) →
        IsContinuousAt (fun x => g (f x)) x0) ∧
    (∀ (f : X → Y) (g : Y → Z),
      IsContinuous f → IsContinuous g → IsContinuous (fun x => g (f x))) := by
  constructor
  · intro f g x0 hf hg
    have hf' : ContinuousAt f x0 := by
      simpa [IsContinuousAt] using hf
    have hg' : ContinuousAt g (f x0) := by
      simpa [IsContinuousAt] using hg
    have hcomp : ContinuousAt (fun x => g (f x)) x0 := hg'.comp hf'
    simpa [IsContinuousAt] using hcomp
  · intro f g hf hg
    intro x0
    have hf' : ContinuousAt f x0 := by
      have hfAt : IsContinuousAt f x0 := hf x0
      simpa [IsContinuousAt] using hfAt
    have hg' : ContinuousAt g (f x0) := by
      have hgAt : IsContinuousAt g (f x0) := hg (f x0)
      simpa [IsContinuousAt] using hgAt
    have hcomp : ContinuousAt (fun x => g (f x)) x0 := hg'.comp hf'
    simpa [IsContinuousAt] using hcomp

/-  Proposition 2.4: Let `f : X → Y` be a function between metric spaces, and let `E ⊆ Y`
contain the image of `f`. Let `g : X → E` be the codomain restriction of `f` with `g x = f x`.
Then for any `x0 ∈ X`, `f` is continuous at `x0` iff `g` is continuous at `x0`. -/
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
