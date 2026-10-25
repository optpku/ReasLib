import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.HalfSquaredDiameterBound
import ReasLib.Analysis.Normed.HalfSquaredDiameter
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_688455ea26929fe174a028e7

open _root_.Set




universe u

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E]

namespace Set

                                                                                           
                                                                                              
                     

def recovered_0 (C : Set E) (Θ : ℝ) : Prop :=
  ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → (1 / 2 : ℝ) * ‖x - y‖ ^ (2 : ℕ) ≤ Θ

                                                                                            
                     

example : @Set.recovered_0 = @_root_.Set.HasHalfSquaredDiameterBound := rfl
#print axioms Set.recovered_0

theorem HasHalfSquaredDiameterBound.recovered_1
    {C : Set E} {Θ : ℝ} (hΘ : C.HasHalfSquaredDiameterBound Θ)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    (1 / 2 : ℝ) * ‖x - y‖ ^ (2 : ℕ) ≤ Θ := by
  first
  | exact _root_.Set.HasHalfSquaredDiameterBound.bound
  | exact _root_.Set.HasHalfSquaredDiameterBound.bound (C := C) (Θ := Θ) (hΘ := hΘ) (x := x) (y := y) (hx := hx) (hy := hy)
  | solve | apply _root_.Set.HasHalfSquaredDiameterBound.bound <;> assumption

#print axioms Set.HasHalfSquaredDiameterBound.recovered_1
end Set

                                                                                              
                                                                                                
                                            
                                                                          

theorem recovered_2
    (C : Set E) (hC_compact : IsCompact C) :
    ∃ Θ : ℝ, C.HasHalfSquaredDiameterBound Θ := by
  first
  | exact _root_.exists_half_squared_diameter_bound_of_isCompact
  | exact _root_.exists_half_squared_diameter_bound_of_isCompact (C := C) (hC_compact := hC_compact)
  | solve | apply _root_.exists_half_squared_diameter_bound_of_isCompact <;> assumption

#print axioms recovered_2

theorem recovered_3
    (C XStar : Set E) {Θ : ℝ}
    (hXStar_subset : XStar ⊆ C)
    (hΘ : C.HasHalfSquaredDiameterBound Θ)
    (x0 : C) {xStar : E} (hxStar : xStar ∈ XStar) :
    (1 / 2 : ℝ) * ‖(x0 : E) - xStar‖ ^ (2 : ℕ) ≤ Θ := by
  first
  | exact _root_.half_sqdist_to_optimal_point_le_of_half_squared_diameter_bound
  | exact _root_.half_sqdist_to_optimal_point_le_of_half_squared_diameter_bound (C := C) (XStar := XStar) (Θ := Θ) (hXStar_subset := hXStar_subset) (hΘ := hΘ) (x0 := x0) (xStar := xStar) (hxStar := hxStar)
  | solve | apply _root_.half_sqdist_to_optimal_point_le_of_half_squared_diameter_bound <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_688455ea26929fe174a028e7
