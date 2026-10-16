import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_da213c3ab02c9f02e4fa5073



-- Declarations for this item will be appended below by the statement pipeline.

universe u

variable {α : Type u}

section

variable [TopologicalSpace α]

/- Definition 2.2: the textbook notion of a closed extended-real-valued function is the
canonical predicate `LowerSemicontinuous`; for `EReal`-valued functions, mathlib identifies this
with closedness of the epigraph. -/
#check (LowerSemicontinuous : (α → EReal) → Prop)

/- Closed epigraphs are the canonical source-facing characterization of lower semicontinuity for
`EReal`-valued functions. -/
recall lowerSemicontinuous_iff_isClosed_epigraph

end

/-  The extended-real-valued indicator function of a set, equal to `0` on the set and `⊤`
outside it. -/

noncomputable def recovered_0 (C : Set α) : α → EReal :=
  open scoped Classical in
  Set.indicator Cᶜ (fun _ ↦ (⊤ : EReal))



example : @recovered_0 = @_root_.extendedIndicator := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 {C : Set α} {x : α} (hx : x ∈ C) :
    (δ_ C) x = 0 := by
  first
  | exact _root_.extendedIndicator_of_mem
  | exact _root_.extendedIndicator_of_mem (C := C) (x := x) (hx := hx)
  | solve | apply _root_.extendedIndicator_of_mem <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2 {C : Set α} {x : α} (hx : x ∉ C) :
    (δ_ C) x = ⊤ := by
  first
  | exact _root_.extendedIndicator_of_not_mem
  | exact _root_.extendedIndicator_of_not_mem (C := C) (x := x) (hx := hx)
  | solve | apply _root_.extendedIndicator_of_not_mem <;> assumption

#print axioms recovered_2

theorem recovered_3 (C : Set α) :
    δ_ C = Set.indicator Cᶜ (fun _ ↦ (⊤ : EReal)) := by
  first
  | exact _root_.extendedIndicator_eq_indicator_compl
  | exact _root_.extendedIndicator_eq_indicator_compl (C := C)
  | solve | apply _root_.extendedIndicator_eq_indicator_compl <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4 (C : Set α) :
    effective_domain (δ_ C) = C := by
  first
  | exact _root_.effective_domain_extendedIndicator
  | exact _root_.effective_domain_extendedIndicator (C := C)
  | solve | apply _root_.effective_domain_extendedIndicator <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5 {C : Set α} {x : α} :
    x ∈ effective_domain (δ_ C) ↔ x ∈ C := by
  first
  | exact _root_.mem_effective_domain_extendedIndicator
  | exact _root_.mem_effective_domain_extendedIndicator (C := C) (x := x)
  | solve | apply _root_.mem_effective_domain_extendedIndicator <;> assumption

#print axioms recovered_5
section

variable [TopologicalSpace α]

-- Proof sketch: if `extendedIndicator C` is lower semicontinuous, then the zero slice of its
-- closed epigraph recovers `C`; conversely, if `C` is closed then `Cᶜ` is open, so the indicator
-- presentation `Set.indicator Cᶜ (fun _ ↦ ⊤)` is lower semicontinuous by the canonical mathlib
-- indicator theorem.
/-  The indicator function `δ_C` is closed, equivalently lower
semicontinuous, if and only if the underlying set `C` is closed. -/

theorem recovered_6 (C : Set α) :
    LowerSemicontinuous (δ_ C) ↔ IsClosed C := by
  first
  | exact _root_.extendedIndicator_lowerSemicontinuous_iff_isClosed
  | exact _root_.extendedIndicator_lowerSemicontinuous_iff_isClosed (C := C)
  | solve | apply _root_.extendedIndicator_lowerSemicontinuous_iff_isClosed <;> assumption

#print axioms recovered_6

theorem IsClosed.recovered_7 {C : Set α} (hC : IsClosed C) :
    LowerSemicontinuous (δ_ C) := by
  first
  | exact _root_.IsClosed.lowerSemicontinuous_extendedIndicator
  | exact _root_.IsClosed.lowerSemicontinuous_extendedIndicator (C := C) (hC := hC)
  | solve | apply _root_.IsClosed.lowerSemicontinuous_extendedIndicator <;> assumption

#print axioms IsClosed.recovered_7
end



end Recovery_F_da213c3ab02c9f02e4fa5073
