import Lean
import Mathlib
import Analysis2_Tao_2022.Chap06.section04_part1
import ReasLib.Analysis.Calculus.ChainRule
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a5751f12a2f0a55df703ea61



section Chap06
section Section04

                                                                                  
                                                                             
                                                                            
                                                                    
                                       

theorem recovered_0
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (h_map : Set.MapsTo f E F)
    (hx0 : x0 ∈ interior E)
    (hf : DifferentiableAt ℝ f x0)
    (hfx0 : f x0 ∈ interior F)
    (hg : DifferentiableAt ℝ g (f x0)) :
    DifferentiableAt ℝ (g ∘ f) x0 ∧
      fderiv ℝ (g ∘ f) x0 = (fderiv ℝ g (f x0)).comp (fderiv ℝ f x0) := by
  first
  | exact _root_.severalVariableCalculus_chainRule
  | exact _root_.severalVariableCalculus_chainRule (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (h_map := h_map) (hx0 := hx0) (hf := hf) (hfx0 := hfx0) (hg := hg)
  | solve | apply _root_.severalVariableCalculus_chainRule <;> assumption
  | solve | symm; apply _root_.severalVariableCalculus_chainRule <;> assumption

#print axioms recovered_0

theorem recovered_1
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hcomp :
      fderivWithin ℝ (g ∘ f) E x0 =
        (fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0)) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
        (fderivWithin ℝ (g ∘ f) E x0).toLinearMap =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
          (fderivWithin ℝ g F (f x0)).toLinearMap *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
          (fderivWithin ℝ f E x0).toLinearMap := by
  first
  | exact _root_.matrixIdentity_of_fderivWithin_comp
  | exact _root_.matrixIdentity_of_fderivWithin_comp (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hcomp := hcomp)
  | solve | apply _root_.matrixIdentity_of_fderivWithin_comp <;> assumption
  | solve | symm; apply _root_.matrixIdentity_of_fderivWithin_comp <;> assumption

#print axioms recovered_1

theorem recovered_2
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ} :
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
          (fderivWithin ℝ (g ∘ f) E x0).toLinearMap =
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
            (fderivWithin ℝ g F (f x0)).toLinearMap *
          LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
            (fderivWithin ℝ f E x0).toLinearMap) ↔
      fderivWithin ℝ (g ∘ f) E x0 =
        (fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.matrixIdentity_iff_fderivWithin_comp
  | exact _root_.matrixIdentity_iff_fderivWithin_comp (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0)
  | solve | apply _root_.matrixIdentity_iff_fderivWithin_comp <;> assumption
  | solve | symm; apply _root_.matrixIdentity_iff_fderivWithin_comp <;> assumption

#print axioms recovered_2

theorem recovered_3
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0)) :
    HasFDerivWithinAt (g ∘ f)
      ((fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0)) E x0 := by
  first
  | exact _root_.hasFDerivWithinAt_comp_of_selectedWithinDerivatives
  | exact _root_.hasFDerivWithinAt_comp_of_selectedWithinDerivatives (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hg := hg)
  | solve | apply _root_.hasFDerivWithinAt_comp_of_selectedWithinDerivatives <;> assumption
  | solve | symm; apply _root_.hasFDerivWithinAt_comp_of_selectedWithinDerivatives <;> assumption

#print axioms recovered_3

theorem recovered_4
    {n p : ℕ}
    {E : Set (Fin n → ℝ)}
    {h : (Fin n → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    {L1 L2 : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ)}
    (hL1 : HasFDerivWithinAt h L1 E x0)
    (hL2 : HasFDerivWithinAt h L2 E x0)
    (hUnique : UniqueDiffWithinAt ℝ E x0) :
    L1 = L2 := by
  first
  | exact _root_.eq_of_two_hasFDerivWithinAt_of_uniqueDiff
  | exact _root_.eq_of_two_hasFDerivWithinAt_of_uniqueDiff (n := n) (p := p) (E := E) (h := h) (x0 := x0) (L1 := L1) (L2 := L2) (hL1 := hL1) (hL2 := hL2) (hUnique := hUnique)
  | solve | apply _root_.eq_of_two_hasFDerivWithinAt_of_uniqueDiff <;> assumption
  | solve | symm; apply _root_.eq_of_two_hasFDerivWithinAt_of_uniqueDiff <;> assumption

#print axioms recovered_4

theorem recovered_5
    {n p : ℕ}
    {E : Set (Fin n → ℝ)}
    {h : (Fin n → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hUnique : UniqueDiffWithinAt ℝ E x0) :
    ∀ L1 L2 : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ),
      HasFDerivWithinAt h L1 E x0 →
      HasFDerivWithinAt h L2 E x0 →
      L1 = L2 := by
  first
  | exact _root_.hasFDerivWithinAt_canonicity_of_uniqueDiff
  | exact _root_.hasFDerivWithinAt_canonicity_of_uniqueDiff (n := n) (p := p) (E := E) (h := h) (x0 := x0) (hUnique := hUnique)
  | solve | apply _root_.hasFDerivWithinAt_canonicity_of_uniqueDiff <;> assumption
  | solve | symm; apply _root_.hasFDerivWithinAt_canonicity_of_uniqueDiff <;> assumption

#print axioms recovered_5

theorem recovered_6
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hDerivSelected :
      HasFDerivWithinAt (g ∘ f) (fderivWithin ℝ (g ∘ f) E x0) E x0)
    (hDerivComp :
      HasFDerivWithinAt (g ∘ f)
        ((fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0)) E x0)
    (hCanonicity :
      ∀ L1 L2 : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ),
        HasFDerivWithinAt (g ∘ f) L1 E x0 →
        HasFDerivWithinAt (g ∘ f) L2 E x0 →
        L1 = L2) :
    fderivWithin ℝ (g ∘ f) E x0 =
      (fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.fderivWithin_comp_of_twoWitnesses_and_canonicity
  | exact _root_.fderivWithin_comp_of_twoWitnesses_and_canonicity (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hDerivSelected := hDerivSelected) (hDerivComp := hDerivComp) (hCanonicity := hCanonicity)
  | solve | apply _root_.fderivWithin_comp_of_twoWitnesses_and_canonicity <;> assumption
  | solve | symm; apply _root_.fderivWithin_comp_of_twoWitnesses_and_canonicity <;> assumption

#print axioms recovered_6

theorem recovered_7
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hUnique : UniqueDiffWithinAt ℝ E x0) :
    fderivWithin ℝ (g ∘ f) E x0 =
      (fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.fderivWithin_comp_of_uniqueDiff_from_selectedDerivs
  | exact _root_.fderivWithin_comp_of_uniqueDiff_from_selectedDerivs (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hg := hg) (hUnique := hUnique)
  | solve | apply _root_.fderivWithin_comp_of_uniqueDiff_from_selectedDerivs <;> assumption
  | solve | symm; apply _root_.fderivWithin_comp_of_uniqueDiff_from_selectedDerivs <;> assumption

#print axioms recovered_7

theorem recovered_8
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hUnique : UniqueDiffWithinAt ℝ E x0) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
        (fderivWithin ℝ (g ∘ f) E x0).toLinearMap =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
          (fderivWithin ℝ g F (f x0)).toLinearMap *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
          (fderivWithin ℝ f E x0).toLinearMap := by
  first
  | exact _root_.ReasLib.toMatrix_fderivWithin_comp
  | exact _root_.ReasLib.toMatrix_fderivWithin_comp (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hg := hg) (hUnique := hUnique)
  | solve | apply _root_.ReasLib.toMatrix_fderivWithin_comp <;> assumption
  | solve | symm; apply _root_.ReasLib.toMatrix_fderivWithin_comp <;> assumption

#print axioms recovered_8

theorem recovered_9
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hUnique : UniqueDiffWithinAt ℝ E x0) :
    DifferentiableWithinAt ℝ (g ∘ f) E x0 ∧
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
          (fderivWithin ℝ (g ∘ f) E x0).toLinearMap =
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
            (fderivWithin ℝ g F (f x0)).toLinearMap *
          LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
            (fderivWithin ℝ f E x0).toLinearMap := by
  first
  | exact _root_.helperForTheorem_6_4_matrixForm_chainRule_conclusion_of_uniqueDiff
  | exact _root_.helperForTheorem_6_4_matrixForm_chainRule_conclusion_of_uniqueDiff (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hg := hg) (hUnique := hUnique)
  | solve | apply _root_.helperForTheorem_6_4_matrixForm_chainRule_conclusion_of_uniqueDiff <;> assumption
  | solve | symm; apply _root_.helperForTheorem_6_4_matrixForm_chainRule_conclusion_of_uniqueDiff <;> assumption

#print axioms recovered_9

theorem recovered_10
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0)) :
    DifferentiableWithinAt ℝ (g ∘ f) E x0 := by
  first
  | exact _root_.helperForTheorem_6_4_matrixForm_chainRule_differentiableWithin
  | exact _root_.helperForTheorem_6_4_matrixForm_chainRule_differentiableWithin (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hg := hg)
  | solve | apply _root_.helperForTheorem_6_4_matrixForm_chainRule_differentiableWithin <;> assumption
  | solve | symm; apply _root_.helperForTheorem_6_4_matrixForm_chainRule_differentiableWithin <;> assumption

#print axioms recovered_10

theorem recovered_11
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hUnique : UniqueDiffWithinAt ℝ E x0) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
        (fderivWithin ℝ (g ∘ f) E x0).toLinearMap =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
          (fderivWithin ℝ g F (f x0)).toLinearMap *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
          (fderivWithin ℝ f E x0).toLinearMap := by
  first
  | exact _root_.ReasLib.toMatrix_fderivWithin_comp
  | exact _root_.ReasLib.toMatrix_fderivWithin_comp (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hg := hg) (hUnique := hUnique)
  | solve | apply _root_.ReasLib.toMatrix_fderivWithin_comp <;> assumption
  | solve | symm; apply _root_.ReasLib.toMatrix_fderivWithin_comp <;> assumption

#print axioms recovered_11

theorem recovered_12
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hx0 : x0 ∈ E)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hfx0 : f x0 ∈ F)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hUnique : UniqueDiffWithinAt ℝ E x0) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
        (fderivWithin ℝ (g ∘ f) E x0).toLinearMap =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
          (fderivWithin ℝ g F (f x0)).toLinearMap *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
          (fderivWithin ℝ f E x0).toLinearMap := by
  first
  | exact _root_.matrixIdentity_of_uniqueDiff_mainHypotheses
  | exact _root_.matrixIdentity_of_uniqueDiff_mainHypotheses (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hx0 := hx0) (hf := hf) (hfx0 := hfx0) (hg := hg) (hUnique := hUnique)
  | solve | apply _root_.matrixIdentity_of_uniqueDiff_mainHypotheses <;> assumption
  | solve | symm; apply _root_.matrixIdentity_of_uniqueDiff_mainHypotheses <;> assumption

#print axioms recovered_12

theorem recovered_13
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hZeroDerivF : HasFDerivWithinAt f (0 : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) E x0) :
    fderivWithin ℝ (g ∘ f) E x0 =
      (fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.fderivWithin_comp_of_hasFDerivWithinAt_zero
  | exact _root_.fderivWithin_comp_of_hasFDerivWithinAt_zero (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hg := hg) (hZeroDerivF := hZeroDerivF)
  | solve | apply _root_.fderivWithin_comp_of_hasFDerivWithinAt_zero <;> assumption
  | solve | symm; apply _root_.fderivWithin_comp_of_hasFDerivWithinAt_zero <;> assumption

#print axioms recovered_13

theorem recovered_14
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hUniqueOrZero :
      UniqueDiffWithinAt ℝ E x0 ∨
        HasFDerivWithinAt f (0 : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) E x0) :
    fderivWithin ℝ (g ∘ f) E x0 =
      (fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.fderivWithin_comp_of_uniqueDiff_or_hasFDerivWithinAt_zero
  | exact _root_.fderivWithin_comp_of_uniqueDiff_or_hasFDerivWithinAt_zero (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hg := hg) (hUniqueOrZero := hUniqueOrZero)
  | solve | apply _root_.fderivWithin_comp_of_uniqueDiff_or_hasFDerivWithinAt_zero <;> assumption
  | solve | symm; apply _root_.fderivWithin_comp_of_uniqueDiff_or_hasFDerivWithinAt_zero <;> assumption

#print axioms recovered_14

theorem recovered_15
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hZeroDerivF : HasFDerivWithinAt f (0 : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) E x0) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
        (fderivWithin ℝ (g ∘ f) E x0).toLinearMap =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
          (fderivWithin ℝ g F (f x0)).toLinearMap *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
          (fderivWithin ℝ f E x0).toLinearMap := by
  first
  | exact _root_.matrixIdentity_of_hasFDerivWithinAt_zero
  | exact _root_.matrixIdentity_of_hasFDerivWithinAt_zero (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hg := hg) (hZeroDerivF := hZeroDerivF)
  | solve | apply _root_.matrixIdentity_of_hasFDerivWithinAt_zero <;> assumption
  | solve | symm; apply _root_.matrixIdentity_of_hasFDerivWithinAt_zero <;> assumption

#print axioms recovered_15

theorem recovered_16
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hZeroDerivG :
      HasFDerivWithinAt g (0 : (Fin m → ℝ) →L[ℝ] (Fin p → ℝ)) F (f x0)) :
    fderivWithin ℝ (g ∘ f) E x0 =
      (fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.fderivWithin_comp_of_hasFDerivWithinAt_zero_right
  | exact _root_.fderivWithin_comp_of_hasFDerivWithinAt_zero_right (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hZeroDerivG := hZeroDerivG)
  | solve | apply _root_.fderivWithin_comp_of_hasFDerivWithinAt_zero_right <;> assumption
  | solve | symm; apply _root_.fderivWithin_comp_of_hasFDerivWithinAt_zero_right <;> assumption

#print axioms recovered_16

theorem recovered_17
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hZeroDerivG :
      HasFDerivWithinAt g (0 : (Fin m → ℝ) →L[ℝ] (Fin p → ℝ)) F (f x0)) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
        (fderivWithin ℝ (g ∘ f) E x0).toLinearMap =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
          (fderivWithin ℝ g F (f x0)).toLinearMap *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
          (fderivWithin ℝ f E x0).toLinearMap := by
  first
  | exact _root_.matrixIdentity_of_hasFDerivWithinAt_zero_right
  | exact _root_.matrixIdentity_of_hasFDerivWithinAt_zero_right (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hZeroDerivG := hZeroDerivG)
  | solve | apply _root_.matrixIdentity_of_hasFDerivWithinAt_zero_right <;> assumption
  | solve | symm; apply _root_.matrixIdentity_of_hasFDerivWithinAt_zero_right <;> assumption

#print axioms recovered_17

theorem recovered_18
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0)) :
    HasFDerivWithinAt (g ∘ f) (fderivWithin ℝ (g ∘ f) E x0) E x0 ∧
      HasFDerivWithinAt (g ∘ f)
        ((fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0)) E x0 := by
  first
  | exact _root_.ReasLib.hasFDerivWithinAt_comp_witnesses
  | exact _root_.ReasLib.hasFDerivWithinAt_comp_witnesses (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hg := hg)
  | solve | apply _root_.ReasLib.hasFDerivWithinAt_comp_witnesses <;> assumption
  | solve | symm; apply _root_.ReasLib.hasFDerivWithinAt_comp_witnesses <;> assumption

#print axioms recovered_18

theorem recovered_19
    {n p : ℕ}
    {E : Set (Fin n → ℝ)}
    {h : (Fin n → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hh : DifferentiableWithinAt ℝ h E x0)
    (hNotZeroDerivH :
      ¬ HasFDerivWithinAt h (0 : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ)) E x0) :
    fderivWithin ℝ h E x0 = Classical.choose hh := by
  first
  | exact _root_.fderivWithin_eq_choose_of_not_hasFDerivWithinAt_zero
  | exact _root_.fderivWithin_eq_choose_of_not_hasFDerivWithinAt_zero (n := n) (p := p) (E := E) (h := h) (x0 := x0) (hh := hh) (hNotZeroDerivH := hNotZeroDerivH)
  | solve | apply _root_.fderivWithin_eq_choose_of_not_hasFDerivWithinAt_zero <;> assumption
  | solve | symm; apply _root_.fderivWithin_eq_choose_of_not_hasFDerivWithinAt_zero <;> assumption

#print axioms recovered_19

theorem recovered_20
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hfEqChoose : fderivWithin ℝ f E x0 = Classical.choose hf)
    (hgEqChoose : fderivWithin ℝ g F (f x0) = Classical.choose hg) :
    HasFDerivWithinAt (g ∘ f)
      ((fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0)) E x0 := by
  first
  | exact _root_.hasFDerivWithinAt_comp_of_selectedDerivs_of_eq_choose
  | exact _root_.hasFDerivWithinAt_comp_of_selectedDerivs_of_eq_choose (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hg := hg) (hfEqChoose := hfEqChoose) (hgEqChoose := hgEqChoose)
  | solve | apply _root_.hasFDerivWithinAt_comp_of_selectedDerivs_of_eq_choose <;> assumption
  | solve | symm; apply _root_.hasFDerivWithinAt_comp_of_selectedDerivs_of_eq_choose <;> assumption

#print axioms recovered_20

theorem recovered_21
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hNotZeroDerivF :
      ¬ HasFDerivWithinAt f (0 : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) E x0)
    (hNotZeroDerivG :
      ¬ HasFDerivWithinAt g (0 : (Fin m → ℝ) →L[ℝ] (Fin p → ℝ)) F (f x0)) :
    HasFDerivWithinAt (g ∘ f)
      ((fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0)) E x0 := by
  first
  | exact _root_.hasFDerivWithinAt_comp_of_selectedDerivs_of_not_zero
  | exact _root_.hasFDerivWithinAt_comp_of_selectedDerivs_of_not_zero (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hg := hg) (hNotZeroDerivF := hNotZeroDerivF) (hNotZeroDerivG := hNotZeroDerivG)
  | solve | apply _root_.hasFDerivWithinAt_comp_of_selectedDerivs_of_not_zero <;> assumption
  | solve | symm; apply _root_.hasFDerivWithinAt_comp_of_selectedDerivs_of_not_zero <;> assumption

#print axioms recovered_21

theorem recovered_22
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hNotZeroDerivF :
      ¬ HasFDerivWithinAt f (0 : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) E x0)
    (hNotZeroDerivG :
      ¬ HasFDerivWithinAt g (0 : (Fin m → ℝ) →L[ℝ] (Fin p → ℝ)) F (f x0)) :
    HasFDerivWithinAt (g ∘ f) (fderivWithin ℝ (g ∘ f) E x0) E x0 ∧
      HasFDerivWithinAt (g ∘ f)
        ((fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0)) E x0 := by
  first
  | exact _root_.twoHasFDerivWithinAt_witnesses_of_not_hasFDerivWithinAt_zero
  | exact _root_.twoHasFDerivWithinAt_witnesses_of_not_hasFDerivWithinAt_zero (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hg := hg) (hNotZeroDerivF := hNotZeroDerivF) (hNotZeroDerivG := hNotZeroDerivG)
  | solve | apply _root_.twoHasFDerivWithinAt_witnesses_of_not_hasFDerivWithinAt_zero <;> assumption
  | solve | symm; apply _root_.twoHasFDerivWithinAt_witnesses_of_not_hasFDerivWithinAt_zero <;> assumption

#print axioms recovered_22

theorem recovered_23
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hNotZeroDerivF :
      ¬ HasFDerivWithinAt f (0 : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) E x0)
    (hNotZeroDerivG :
      ¬ HasFDerivWithinAt g (0 : (Fin m → ℝ) →L[ℝ] (Fin p → ℝ)) F (f x0)) :
    HasFDerivWithinAt (g ∘ f) (fderivWithin ℝ (g ∘ f) E x0) E x0 := by
  first
  | exact _root_.hasFDerivWithinAt_selectedWitness_of_not_zero
  | exact _root_.hasFDerivWithinAt_selectedWitness_of_not_zero (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hg := hg) (hNotZeroDerivF := hNotZeroDerivF) (hNotZeroDerivG := hNotZeroDerivG)
  | solve | apply _root_.hasFDerivWithinAt_selectedWitness_of_not_zero <;> assumption
  | solve | symm; apply _root_.hasFDerivWithinAt_selectedWitness_of_not_zero <;> assumption

#print axioms recovered_23

theorem recovered_24
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hNotZeroDerivF :
      ¬ HasFDerivWithinAt f (0 : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) E x0)
    (hNotZeroDerivG :
      ¬ HasFDerivWithinAt g (0 : (Fin m → ℝ) →L[ℝ] (Fin p → ℝ)) F (f x0)) :
    HasFDerivWithinAt (g ∘ f)
      ((fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0)) E x0 := by
  first
  | exact _root_.hasFDerivWithinAt_compWitness_of_not_zero
  | exact _root_.hasFDerivWithinAt_compWitness_of_not_zero (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hg := hg) (hNotZeroDerivF := hNotZeroDerivF) (hNotZeroDerivG := hNotZeroDerivG)
  | solve | apply _root_.hasFDerivWithinAt_compWitness_of_not_zero <;> assumption
  | solve | symm; apply _root_.hasFDerivWithinAt_compWitness_of_not_zero <;> assumption

#print axioms recovered_24

theorem recovered_25
    {n m : ℕ}
    {E : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {x0 : Fin n → ℝ}
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hNotZeroDerivF :
      ¬ HasFDerivWithinAt f (0 : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) E x0) :
    fderivWithin ℝ f E x0 ≠ (0 : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) := by
  first
  | exact _root_.fderivWithin_ne_zero_of_not_hasFDerivWithinAt_zero
  | exact _root_.fderivWithin_ne_zero_of_not_hasFDerivWithinAt_zero (n := n) (m := m) (E := E) (f := f) (x0 := x0) (hf := hf) (hNotZeroDerivF := hNotZeroDerivF)
  | solve | apply _root_.fderivWithin_ne_zero_of_not_hasFDerivWithinAt_zero <;> assumption
  | solve | symm; apply _root_.fderivWithin_ne_zero_of_not_hasFDerivWithinAt_zero <;> assumption

#print axioms recovered_25

theorem recovered_26
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hcomp :
      fderivWithin ℝ (g ∘ f) E x0 =
        (fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0)) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
        (fderivWithin ℝ (g ∘ f) E x0).toLinearMap =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
          (fderivWithin ℝ g F (f x0)).toLinearMap *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
          (fderivWithin ℝ f E x0).toLinearMap := by
  first
  | exact _root_.matrixIdentity_of_not_uniqueDiff_from_fderivWithin_comp
  | exact _root_.matrixIdentity_of_not_uniqueDiff_from_fderivWithin_comp (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hcomp := hcomp)
  | solve | apply _root_.matrixIdentity_of_not_uniqueDiff_from_fderivWithin_comp <;> assumption
  | solve | symm; apply _root_.matrixIdentity_of_not_uniqueDiff_from_fderivWithin_comp <;> assumption

#print axioms recovered_26

theorem recovered_27
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hZeroDerivComp :
      HasFDerivWithinAt (g ∘ f) (0 : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ)) E x0)
    (hCompZero :
      (fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0) =
        (0 : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ))) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
        (fderivWithin ℝ (g ∘ f) E x0).toLinearMap =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
          (fderivWithin ℝ g F (f x0)).toLinearMap *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
          (fderivWithin ℝ f E x0).toLinearMap := by
  first
  | exact _root_.matrixIdentity_of_hasFDerivWithinAt_zero_and_comp_eq_zero
  | exact _root_.matrixIdentity_of_hasFDerivWithinAt_zero_and_comp_eq_zero (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hZeroDerivComp := hZeroDerivComp) (hCompZero := hCompZero)
  | solve | apply _root_.matrixIdentity_of_hasFDerivWithinAt_zero_and_comp_eq_zero <;> assumption
  | solve | symm; apply _root_.matrixIdentity_of_hasFDerivWithinAt_zero_and_comp_eq_zero <;> assumption

#print axioms recovered_27

theorem recovered_28
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hNotZeroDerivF :
      ¬ HasFDerivWithinAt f (0 : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) E x0)
    (hNotZeroDerivG :
      ¬ HasFDerivWithinAt g (0 : (Fin m → ℝ) →L[ℝ] (Fin p → ℝ)) F (f x0))
    (hCanonicity :
      ∀ L1 L2 : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ),
        HasFDerivWithinAt (g ∘ f) L1 E x0 →
        HasFDerivWithinAt (g ∘ f) L2 E x0 →
        L1 = L2) :
    fderivWithin ℝ (g ∘ f) E x0 =
      (fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.fderivWithin_comp_of_not_zeroDeriv_and_canonicity
  | exact _root_.fderivWithin_comp_of_not_zeroDeriv_and_canonicity (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hg := hg) (hNotZeroDerivF := hNotZeroDerivF) (hNotZeroDerivG := hNotZeroDerivG) (hCanonicity := hCanonicity)
  | solve | apply _root_.fderivWithin_comp_of_not_zeroDeriv_and_canonicity <;> assumption
  | solve | symm; apply _root_.fderivWithin_comp_of_not_zeroDeriv_and_canonicity <;> assumption

#print axioms recovered_28

theorem recovered_29
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hCanonicity :
      ∀ L1 L2 : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ),
        HasFDerivWithinAt (g ∘ f) L1 E x0 →
        HasFDerivWithinAt (g ∘ f) L2 E x0 →
        L1 = L2) :
    fderivWithin ℝ (g ∘ f) E x0 =
      (fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.fderivWithin_comp_of_canonicity_by_zeroFallbackSplit
  | exact _root_.fderivWithin_comp_of_canonicity_by_zeroFallbackSplit (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hg := hg) (hCanonicity := hCanonicity)
  | solve | apply _root_.fderivWithin_comp_of_canonicity_by_zeroFallbackSplit <;> assumption
  | solve | symm; apply _root_.fderivWithin_comp_of_canonicity_by_zeroFallbackSplit <;> assumption

#print axioms recovered_29

theorem recovered_30
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hNotZeroDerivF :
      ¬ HasFDerivWithinAt f (0 : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) E x0)
    (hNotZeroDerivG :
      ¬ HasFDerivWithinAt g (0 : (Fin m → ℝ) →L[ℝ] (Fin p → ℝ)) F (f x0))
    (hCanonicity :
      ∀ L1 L2 : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ),
        HasFDerivWithinAt (g ∘ f) L1 E x0 →
        HasFDerivWithinAt (g ∘ f) L2 E x0 →
        L1 = L2) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
        (fderivWithin ℝ (g ∘ f) E x0).toLinearMap =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
          (fderivWithin ℝ g F (f x0)).toLinearMap *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
          (fderivWithin ℝ f E x0).toLinearMap := by
  first
  | exact _root_.matrixIdentity_of_not_uniqueDiff_nonzero_and_canonicity
  | exact _root_.matrixIdentity_of_not_uniqueDiff_nonzero_and_canonicity (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hg := hg) (hNotZeroDerivF := hNotZeroDerivF) (hNotZeroDerivG := hNotZeroDerivG) (hCanonicity := hCanonicity)
  | solve | apply _root_.matrixIdentity_of_not_uniqueDiff_nonzero_and_canonicity <;> assumption
  | solve | symm; apply _root_.matrixIdentity_of_not_uniqueDiff_nonzero_and_canonicity <;> assumption

#print axioms recovered_30

theorem recovered_31
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hCanonicity :
      ∀ L1 L2 : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ),
        HasFDerivWithinAt (g ∘ f) L1 E x0 →
        HasFDerivWithinAt (g ∘ f) L2 E x0 →
        L1 = L2) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
        (fderivWithin ℝ (g ∘ f) E x0).toLinearMap =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
          (fderivWithin ℝ g F (f x0)).toLinearMap *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
          (fderivWithin ℝ f E x0).toLinearMap := by
  first
  | exact _root_.matrixIdentity_of_not_uniqueDiff_of_canonicity
  | exact _root_.matrixIdentity_of_not_uniqueDiff_of_canonicity (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hg := hg) (hCanonicity := hCanonicity)
  | solve | apply _root_.matrixIdentity_of_not_uniqueDiff_of_canonicity <;> assumption
  | solve | symm; apply _root_.matrixIdentity_of_not_uniqueDiff_of_canonicity <;> assumption

#print axioms recovered_31

theorem recovered_32
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hNotZeroDerivF :
      ¬ HasFDerivWithinAt f (0 : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) E x0)
    (hNotZeroDerivG :
      ¬ HasFDerivWithinAt g (0 : (Fin m → ℝ) →L[ℝ] (Fin p → ℝ)) F (f x0)) :
    (∀ L1 L2 : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ),
      HasFDerivWithinAt (g ∘ f) L1 E x0 →
      HasFDerivWithinAt (g ∘ f) L2 E x0 →
      L1 = L2) →
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
          (fderivWithin ℝ (g ∘ f) E x0).toLinearMap =
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
            (fderivWithin ℝ g F (f x0)).toLinearMap *
          LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
            (fderivWithin ℝ f E x0).toLinearMap := by
  first
  | exact _root_.matrixIdentity_of_not_uniqueDiff_nonzeroFallbacks_reduced
  | exact _root_.matrixIdentity_of_not_uniqueDiff_nonzeroFallbacks_reduced (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hg := hg) (hNotZeroDerivF := hNotZeroDerivF) (hNotZeroDerivG := hNotZeroDerivG)
  | solve | apply _root_.matrixIdentity_of_not_uniqueDiff_nonzeroFallbacks_reduced <;> assumption
  | solve | symm; apply _root_.matrixIdentity_of_not_uniqueDiff_nonzeroFallbacks_reduced <;> assumption

#print axioms recovered_32

theorem recovered_33
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hNotZeroDerivF :
      ¬ HasFDerivWithinAt f (0 : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) E x0)
    (hNotZeroDerivG :
      ¬ HasFDerivWithinAt g (0 : (Fin m → ℝ) →L[ℝ] (Fin p → ℝ)) F (f x0))
    (hCanonicity :
      ∀ L1 L2 : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ),
        HasFDerivWithinAt (g ∘ f) L1 E x0 →
        HasFDerivWithinAt (g ∘ f) L2 E x0 →
        L1 = L2) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
        (fderivWithin ℝ (g ∘ f) E x0).toLinearMap =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
          (fderivWithin ℝ g F (f x0)).toLinearMap *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
          (fderivWithin ℝ f E x0).toLinearMap := by
  first
  | exact _root_.matrixIdentity_of_not_uniqueDiff_nonzeroFallbacks
  | exact _root_.matrixIdentity_of_not_uniqueDiff_nonzeroFallbacks (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hMaps := hMaps) (hf := hf) (hg := hg) (hNotZeroDerivF := hNotZeroDerivF) (hNotZeroDerivG := hNotZeroDerivG) (hCanonicity := hCanonicity)
  | solve | apply _root_.matrixIdentity_of_not_uniqueDiff_nonzeroFallbacks <;> assumption
  | solve | symm; apply _root_.matrixIdentity_of_not_uniqueDiff_nonzeroFallbacks <;> assumption

#print axioms recovered_33

theorem recovered_34
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hDiffComp : DifferentiableWithinAt ℝ (g ∘ f) E x0)
    (hWitness :
      ∃ L : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ),
        HasFDerivWithinAt (g ∘ f) L E x0 ∧
          LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
              L.toLinearMap =
            LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
                (fderivWithin ℝ g F (f x0)).toLinearMap *
              LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
                (fderivWithin ℝ f E x0).toLinearMap)
    (hCanonicity :
      ∀ L1 L2 : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ),
        HasFDerivWithinAt (g ∘ f) L1 E x0 →
        HasFDerivWithinAt (g ∘ f) L2 E x0 →
        L1 = L2) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
        (fderivWithin ℝ (g ∘ f) E x0).toLinearMap =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
          (fderivWithin ℝ g F (f x0)).toLinearMap *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
          (fderivWithin ℝ f E x0).toLinearMap := by
  first
  | exact _root_.matrixIdentity_of_witnessForm_and_canonicity
  | exact _root_.matrixIdentity_of_witnessForm_and_canonicity (n := n) (m := m) (p := p) (E := E) (F := F) (f := f) (g := g) (x0 := x0) (hDiffComp := hDiffComp) (hWitness := hWitness) (hCanonicity := hCanonicity)
  | solve | apply _root_.matrixIdentity_of_witnessForm_and_canonicity <;> assumption
  | solve | symm; apply _root_.matrixIdentity_of_witnessForm_and_canonicity <;> assumption

#print axioms recovered_34
end Section04
end Chap06



end Recovery_F_a5751f12a2f0a55df703ea61
