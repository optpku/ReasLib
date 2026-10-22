import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Assumption_13_18
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_22
import ReasLib.Analysis.Convex.FiniteCombination
import ReasLib.Analysis.Optimization.StrictVertexSublevel
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_48d88b823ff7cc446540ea6b




                                                                               

open scoped BigOperators

universe u

section AffineData

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]
variable {l : ℕ}

                                                                                           
                                                       

                                                                                            
                                                                       
                                                                                
                                                      
                                                                                          

                                                                                                  
                                                

                                                                                               
                                                                                        
                                                                                      

class recovered_structure_0
    (f_q : E → ℝ) (a : Fin l → E) (x0 : E)
    (v0 : stdSimplex ℝ (Fin l)) : Prop where
  objective_lt_vertex (i : Fin l) : f_q x0 < f_q (a i)
  eq_weighted_sum : x0 = ∑ i, v0 i • a i
  weights_mem_positiveOrthant : (v0 : Fin l → ℝ) ∈ positiveOrthant l

                                                                                        

theorem recovered_structure_equivalence_0 (f_q : E → ℝ) (a : Fin l → E) (x0 : E) (v0 : stdSimplex ℝ (Fin l)) : recovered_structure_0 (f_q := f_q) (a := a) (x0 := x0) (v0 := v0) ↔ (_root_.IsStrictVertexSublevelInitialPoint f_q a x0 v0) := by
  constructor
  · intro h; exact ⟨h.objective_lt_vertex, h.eq_weighted_sum, h.weights_mem_positiveOrthant⟩
  · intro h; exact ⟨h.objective_lt_vertex, h.eq_weighted_sum, h.weights_mem_positiveOrthant⟩
#print axioms recovered_structure_equivalence_0
abbrev IsStrictVertexSublevelInitialPoint := @recovered_structure_0

theorem IsStrictVertexSublevelInitialPoint.recovered_1
    {f_q : E → ℝ} {a : Fin l → E} {x0 : E} {v0 : stdSimplex ℝ (Fin l)}
    (h : IsStrictVertexSublevelInitialPoint f_q a x0 v0) (i : Fin l) :
    0 < v0 i := by
  have hv : ∀ j, 0 < v0 j := by
    simpa [positiveOrthant] using h.weights_mem_positiveOrthant
  exact hv i
#print axioms IsStrictVertexSublevelInitialPoint.recovered_1
alias «IsStrictVertexSublevelInitialPoint».«weight_pos» := IsStrictVertexSublevelInitialPoint.recovered_1
section FeasibleSet

variable {f_q : E → ℝ} {a : Fin l → E} {x0 : E} {v0 : stdSimplex ℝ (Fin l)}

local notation "Ω" => convexHull ℝ (Set.range a)

                                                                                                 
                                                                 

lemma recovered_2
    (w : Fin l → ℝ) {x : E}
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1)
    (hx : x = ∑ i, w i • a i) :
    x ∈ convexHull ℝ (Set.range a) := by
                                                                                               
                                                 
  let L : (Fin l → ℝ) →ₗ[ℝ] E :=
    ∑ i, (LinearMap.proj (R := ℝ) i).smulRight (a i)
  have hw_mem : (w : Fin l → ℝ) ∈ stdSimplex ℝ (Fin l) := ⟨hw_nonneg, hw_sum⟩
  have hxL : L w = x := by
    simpa [L] using hx.symm
  have hL_basis : L ∘ (fun i : Fin l ↦ Pi.single i 1) = a := by
    funext i
    simp [L]
  rw [← hxL]
  rw [← convexHull_rangle_single_eq_stdSimplex (R := ℝ) (ι := Fin l)] at hw_mem
  rw [← hL_basis, Set.range_comp, ← LinearMap.image_convexHull]
  exact ⟨w, hw_mem, rfl⟩
#print axioms recovered_2
alias «weighted_sum_mem_convexHull_range» := recovered_2

theorem IsStrictVertexSublevelInitialPoint.recovered_3
    (h : IsStrictVertexSublevelInitialPoint f_q a x0 v0) :
    x0 ∈ Ω := by
                                                                                      
  refine weighted_sum_mem_convexHull_range (a := a) (w := v0) ?_ (stdSimplex.sum_eq_one v0)
    h.eq_weighted_sum
  intro i
  exact stdSimplex.zero_le _ i
#print axioms IsStrictVertexSublevelInitialPoint.recovered_3
alias «IsStrictVertexSublevelInitialPoint».«mem_feasible_set» := IsStrictVertexSublevelInitialPoint.recovered_3
end FeasibleSet

end AffineData

section InteriorFeasibleSet

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {l : ℕ}
variable {f_q : E → ℝ} {a : Fin l → E} {x0 : E} {v0 : stdSimplex ℝ (Fin l)}

local notation "Ω" => convexHull ℝ (Set.range a)

                                                                                         
                                                                                           
                                                                                              
                                                
                                                                                           
                                                                          

theorem IsStrictVertexSublevelInitialPoint.recovered_4
    (h : IsStrictVertexSublevelInitialPoint f_q a x0 v0)
    (hΩ : (interior Ω).Nonempty) :
    x0 ∈ interior Ω := by
                                                                                                    
                                                                                 
  have hspan : affineSpan ℝ (Set.range a) = ⊤ := by
    exact (interior_convexHull_nonempty_iff_affineSpan_eq_top).mp hΩ
  obtain ⟨s, hs, b, hb⟩ := AffineBasis.exists_affine_subbasis hspan
  classical
  haveI : Finite s := b.finite
  letI : Fintype s := Fintype.ofFinite s
  letI : Nonempty s := b.nonempty
  let y : E := Finset.univ.centroid ℝ b
  have hrange : Set.range b ⊆ Set.range a := by
    intro z hz
    rcases hz with ⟨p, rfl⟩
    simpa [hb] using hs p.2
  have hyΩ : y ∈ interior Ω := by
                                                                                               
                                                           
    have hyb : y ∈ interior (convexHull ℝ (Set.range b)) := by
      simpa [y] using b.centroid_mem_interior_convexHull
    exact interior_mono (convexHull_mono hrange) hyb
  let σ : s → Fin l := fun p => Classical.choose (hs p.2)
  have hσ : ∀ p : s, a (σ p) = p := by
    intro p
    exact Classical.choose_spec (hs p.2)
  have hσ_injective : Function.Injective σ := by
    intro p q hpq
    apply Subtype.ext
    calc
      (p : E) = a (σ p) := by symm; exact hσ p
      _ = a (σ q) := by rw [hpq]
      _ = (q : E) := hσ q
  let e : s ↪ Fin l := ⟨σ, hσ_injective⟩
  let t : Finset (Fin l) := Finset.univ.map e
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : s ↦ v0 (σ p))
  have hm_pos : 0 < m := by
                                                                                                  
    exact (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun p _ ↦ h.weight_pos (σ p)
  have hm_le : ∀ p : s, m ≤ v0 (σ p) := by
                                                                              
    intro p
    exact Finset.inf'_le _ (Finset.mem_univ p)
  have hs_card_pos_nat : 0 < Fintype.card s := Fintype.card_pos_iff.mpr b.nonempty
  have hs_card_pos : 0 < (Fintype.card s : ℝ) := by
    exact_mod_cast hs_card_pos_nat
  have hs_card_ne : (Fintype.card s : ℝ) ≠ 0 := ne_of_gt hs_card_pos
  let β : ℝ := (Fintype.card s : ℝ) * m
  have hβ_pos : 0 < β := by
                                                                          
    dsimp [β]
    positivity
  have hβ_le : β ≤ 1 := by
                                                                   
    calc
      β = ∑ p : s, m := by
        simp [β, nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ ∑ p : s, v0 (σ p) := by
        exact Finset.sum_le_sum fun p _ ↦ hm_le p
      _ = Finset.sum t fun i ↦ v0 i := by
        simpa [t, e] using (Finset.univ.sum_map e fun i : Fin l ↦ v0 i).symm
      _ ≤ ∑ i, v0 i := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (by intro i hi; exact Finset.mem_univ i)
          (fun i _ _ ↦ stdSimplex.zero_le _ i)
      _ = 1 := stdSimplex.sum_eq_one v0
  have hcentroid : β • y = ∑ p : s, m • a (σ p) := by
                                                                                             
    calc
      β • y = β • ∑ p : s, b.coord p y • b p := by
        rw [b.linear_combination_coord_eq_self y]
      _ = ∑ p : s, β • (b.coord p y • b p) := by
        simpa using
          (Finset.smul_sum (s := Finset.univ) (r := β) (f := fun p : s ↦ b.coord p y • b p))
      _ = ∑ p : s, (β * b.coord p y) • b p := by
        apply Finset.sum_congr rfl
        intro p hp
        simp [smul_smul, mul_comm, mul_left_comm, mul_assoc]
      _ = ∑ p : s, (β * (Fintype.card s : ℝ)⁻¹) • b p := by
        apply Finset.sum_congr rfl
        intro p hp
        simpa [Finset.card_univ] using
          congrArg (fun t : ℝ ↦ (β * t) • b p)
            (by
              rw [show y = Finset.univ.centroid ℝ b by rfl]
              simpa [Finset.card_univ] using
                b.coord_apply_centroid (Finset.mem_univ p))
      _ = ∑ p : s, m • b p := by
        apply Finset.sum_congr rfl
        intro p hp
        have hβm : β * (Fintype.card s : ℝ)⁻¹ = m := by
          dsimp [β]
          calc
            ((Fintype.card s : ℝ) * m) * (Fintype.card s : ℝ)⁻¹
                = m * ((Fintype.card s : ℝ) * (Fintype.card s : ℝ)⁻¹) := by
                  ring
            _ = m := by
              rw [mul_inv_cancel₀ hs_card_ne, mul_one]
        rw [hβm]
      _ = ∑ p : s, m • a (σ p) := by
        apply Finset.sum_congr rfl
        intro p hp
        simpa [hb, hσ p]
  let ρ : Fin l → ℝ := fun i ↦ v0 i - if i ∈ t then m else 0
  have hρ_nonneg : ∀ i, 0 ≤ ρ i := by
                                                                                
    intro i
    by_cases hi : i ∈ t
    · have hi_range : i ∈ Set.range σ := by
        simpa [t, e] using hi
      rcases hi_range with ⟨p, rfl⟩
      simpa [ρ, hi] using (sub_nonneg.mpr (hm_le p))
    · simpa [ρ, hi] using stdSimplex.zero_le v0 i
  have hindicator_sum : (∑ i, if i ∈ t then m else 0) = β := by
                                                                                       
    calc
      (∑ i, if i ∈ t then m else 0) = Finset.sum t fun _ : Fin l ↦ m := by
        simpa using (Fintype.sum_ite_mem t fun _ : Fin l ↦ m)
      _ = β := by
        simp [β, t, e, Finset.card_map, nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
  have hρ_sum : (∑ i, ρ i) = 1 - β := by
                                                             
    calc
      (∑ i, ρ i) = ∑ i, v0 i - ∑ i, if i ∈ t then m else 0 := by
        simp [ρ, Finset.sum_sub_distrib]
      _ = 1 - β := by
        rw [stdSimplex.sum_eq_one, hindicator_sum]
  have hsplit : x0 = ∑ i, ρ i • a i + β • y := by
                                                                                       
    calc
      x0 = ∑ i, v0 i • a i := h.eq_weighted_sum
      _ = ∑ i, (ρ i • a i + (if i ∈ t then m else 0) • a i) := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hti : i ∈ t
        · simp [ρ, hti, sub_smul]
        · simp [ρ, hti, add_smul]
      _ = ∑ i, ρ i • a i + ∑ i, (if i ∈ t then m else 0) • a i := by
        rw [Finset.sum_add_distrib]
      _ = ∑ i, ρ i • a i + Finset.sum t (fun i ↦ m • a i) := by
        congr 1
        simpa using (Fintype.sum_ite_mem t fun i : Fin l ↦ m • a i)
      _ = ∑ i, ρ i • a i + ∑ p : s, m • a (σ p) := by
        congr 1
        simpa [t, e] using (Finset.univ.sum_map e fun i : Fin l ↦ m • a i)
      _ = ∑ i, ρ i • a i + β • y := by
        rw [hcentroid]
  by_cases hβ1 : β = 1
  · have hρ_zero_sum : ∑ i, ρ i = 0 := by
                                                        
      simpa [hβ1] using hρ_sum
    have hρ_zero : ∀ i, ρ i = 0 := by
                                                                            
      have hρ_eq_zero : ρ = 0 := (Fintype.sum_eq_zero_iff_of_nonneg hρ_nonneg).1 hρ_zero_sum
      intro i
      exact congrFun hρ_eq_zero i
    have hx0_eq_y : x0 = y := by
                                                            
      calc
        x0 = ∑ i, ρ i • a i + β • y := hsplit
        _ = 0 + 1 • y := by
          simp [hβ1, hρ_zero]
        _ = y := by simp
    simpa [hx0_eq_y] using hyΩ
  · have hβ_lt_one : β < 1 := lt_of_le_of_ne hβ_le hβ1
    have hden_pos : 0 < 1 - β := sub_pos.mpr hβ_lt_one
    let w : Fin l → ℝ := fun i ↦ ρ i / (1 - β)
    let z : E := ∑ i, w i • a i
    have hw_nonneg : ∀ i, 0 ≤ w i := by
                                                                              
      intro i
      exact div_nonneg (hρ_nonneg i) hden_pos.le
    have hw_sum : ∑ i, w i = 1 := by
                                                              
      calc
        ∑ i, w i = (∑ i, ρ i) / (1 - β) := by
          simp [w, div_eq_mul_inv, Finset.sum_mul]
        _ = (1 - β) / (1 - β) := by
          rw [hρ_sum]
        _ = 1 := by
          field_simp [hden_pos.ne']
    have hzΩ : z ∈ Ω := by
                                                                                        
      exact weighted_sum_mem_convexHull_range (a := a) (w := w) (x := z) hw_nonneg hw_sum rfl
    have hresidual : ∑ i, ρ i • a i = (1 - β) • z := by
                                                                                        
      calc
        ∑ i, ρ i • a i = ∑ i, ((1 - β) * w i) • a i := by
          apply Finset.sum_congr rfl
          intro i hi
          have hwi : (1 - β) * w i = ρ i := by
            dsimp [w]
            field_simp [hden_pos.ne']
          rw [← hwi]
        _ = (1 - β) • z := by
          rw [show z = ∑ i, w i • a i by rfl]
          simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc] using
            (Finset.smul_sum (s := Finset.univ) (r := 1 - β) (f := fun i : Fin l ↦ w i • a i)).symm
    have hx0_combo : x0 = (1 - β) • z + β • y := by
                                                                                                             
      calc
        x0 = ∑ i, ρ i • a i + β • y := hsplit
        _ = (1 - β) • z + β • y := by
          rw [hresidual]
    have hcombo : (1 - β) • z + β • y ∈ interior Ω := by
                                                                                                   
      exact (convex_convexHull ℝ (Set.range a)).combo_self_interior_mem_interior
        hzΩ hyΩ (sub_nonneg.mpr hβ_le) hβ_pos (by ring)
    exact hx0_combo ▸ hcombo
#print axioms IsStrictVertexSublevelInitialPoint.recovered_4
alias «IsStrictVertexSublevelInitialPoint».«mem_interior_feasible_set» := IsStrictVertexSublevelInitialPoint.recovered_4
end InteriorFeasibleSet



end Recovery_F_48d88b823ff7cc446540ea6b
