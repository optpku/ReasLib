import Lean
import Mathlib
import Analysis2_Tao_2022.Chap06.section07
import ReasLib.Analysis.Calculus.InverseFunction
import ReasLib.LinearAlgebra.Inverse
import ReasLib.Topology.Order.Interval
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d630b69d9a66b0bfa6ba11ee



section Chap06
section Section07

                                                                       
                                       

lemma recovered_0
    {n : ℕ}
    (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hT : Function.Bijective T) :
    ∃ Tinv : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ),
      (∀ x, Tinv (T x) = x) ∧ ∀ y, T (Tinv y) = y := by
  first
  | exact _root_.LinearMap.exists_inverse_of_bijective
  | exact _root_.LinearMap.exists_inverse_of_bijective (n := n) (T := T) (hT := hT)
  | solve | apply _root_.LinearMap.exists_inverse_of_bijective <;> assumption
  | solve | symm; apply _root_.LinearMap.exists_inverse_of_bijective <;> assumption

#print axioms recovered_0
alias «linear_inverse_of_bijective_linear_map» := recovered_0

lemma recovered_1
    (f : ℝ → ℝ) (I : Set ℝ) (x0 : ℝ)
    (hI_open : IsOpen I)
    (hx0 : x0 ∈ I)
    (hdiff : DifferentiableOn ℝ f I) :
    HasDerivAt f (deriv f x0) x0 := by
  exact ((hdiff x0 hx0).differentiableAt (hI_open.mem_nhds hx0)).hasDerivAt
#print axioms recovered_1
alias «helperForTheorem_6_9_hasDerivAt_f_at_x0» := recovered_1

lemma recovered_2
    (f g : ℝ → ℝ) (J : Set ℝ) (x0 : ℝ)
    (hJ_open : IsOpen J)
    (hy0 : f x0 ∈ J)
    (hright : Set.RightInvOn g f J) :
    ∀ᶠ y in nhds (f x0), f (g y) = y := by
  exact Filter.mem_of_superset (IsOpen.mem_nhds hJ_open hy0) fun y hy => hright hy
#print axioms recovered_2
alias «helperForTheorem_6_9_eventually_right_inverse_near_y0» := recovered_2

lemma recovered_3
    (f : ℝ → ℝ) (I J : Set ℝ) (x0 : ℝ)
    (hI_open : IsOpen I)
    (hx0 : x0 ∈ I)
    (hJ_open : IsOpen J)
    (hy0 : f x0 ∈ J)
    (hdiff : DifferentiableOn ℝ f I) :
    ∃ p q : ℝ,
      p < x0 ∧ x0 < q ∧
      Set.Icc p q ⊆ I ∧ Set.MapsTo f (Set.Icc p q) J := by
  have hfd : HasDerivAt f (deriv f x0) x0 :=
    helperForTheorem_6_9_hasDerivAt_f_at_x0 f I x0 hI_open hx0 hdiff
  have hcont : ContinuousAt f x0 := hfd.continuousAt
  have hI_nhds : I ∈ nhds x0 := hI_open.mem_nhds hx0
  have hpreJ_nhds : f ⁻¹' J ∈ nhds x0 := hcont.preimage_mem_nhds (hJ_open.mem_nhds hy0)
  have hInter_nhds : I ∩ (f ⁻¹' J) ∈ nhds x0 := Filter.inter_mem hI_nhds hpreJ_nhds
  obtain ⟨a, b, hx0_mem_Ioo, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hInter_nhds
  have hax0 : a < x0 := hx0_mem_Ioo.1
  have hx0b : x0 < b := hx0_mem_Ioo.2
  let p : ℝ := (a + x0) / 2
  let q : ℝ := (x0 + b) / 2
  have hap : a < p := by
    dsimp [p]
    linarith
  have hpx0 : p < x0 := by
    dsimp [p]
    linarith
  have hx0q : x0 < q := by
    dsimp [q]
    linarith
  have hqb : q < b := by
    dsimp [q]
    linarith
  have hIcc_subset_Ioo : Set.Icc p q ⊆ Set.Ioo a b := by
    intro x hx
    constructor
    · exact lt_of_lt_of_le hap hx.1
    · exact lt_of_le_of_lt hx.2 hqb
  have hIcc_subset_I : Set.Icc p q ⊆ I := by
    intro x hx
    exact (hab (hIcc_subset_Ioo hx)).1
  have hMaps_f : Set.MapsTo f (Set.Icc p q) J := by
    intro x hx
    exact (hab (hIcc_subset_Ioo hx)).2
  exact ⟨p, q, hpx0, hx0q, hIcc_subset_I, hMaps_f⟩
#print axioms recovered_3
alias «helperForTheorem_6_9_localIntervalWithinIAndPreimageJ» := recovered_3

lemma recovered_4
    (f : ℝ → ℝ) (I : Set ℝ) (p q : ℝ)
    (hpq : p ≤ q)
    (hinj : Set.InjOn f I)
    (hIcc_subset_I : Set.Icc p q ⊆ I)
    (hdiff : DifferentiableOn ℝ f I) :
    StrictMonoOn f (Set.Icc p q) ∨ StrictAntiOn f (Set.Icc p q) := by
  have hcontI : ContinuousOn f I := hdiff.continuousOn
  have hcontIcc : ContinuousOn f (Set.Icc p q) := hcontI.mono hIcc_subset_I
  have hinjIcc : Set.InjOn f (Set.Icc p q) := hinj.mono hIcc_subset_I
  exact ContinuousOn.strictMonoOn_of_injOn_Icc' hpq hcontIcc hinjIcc
#print axioms recovered_4
alias «helperForTheorem_6_9_strictOrderOnLocalInterval» := recovered_4

lemma recovered_5
    (f : ℝ → ℝ) (p q x0 : ℝ)
    (hpx0 : p < x0)
    (hx0q : x0 < q)
    (hcontIcc : ContinuousOn f (Set.Icc p q))
    (horder : StrictMonoOn f (Set.Icc p q) ∨ StrictAntiOn f (Set.Icc p q)) :
    f '' Set.Icc p q ∈ nhds (f x0) := by
  first
  | exact _root_.Real.image_Icc_mem_nhds_of_strictMonoOn_or_strictAntiOn
  | exact _root_.Real.image_Icc_mem_nhds_of_strictMonoOn_or_strictAntiOn (f := f) (p := p) (q := q) (x0 := x0) (hpx0 := hpx0) (hx0q := hx0q) (hcontIcc := hcontIcc) (horder := horder)
  | solve | apply _root_.Real.image_Icc_mem_nhds_of_strictMonoOn_or_strictAntiOn <;> assumption
  | solve | symm; apply _root_.Real.image_Icc_mem_nhds_of_strictMonoOn_or_strictAntiOn <;> assumption

#print axioms recovered_5
alias «helperForTheorem_6_9_localImageNeighborhoodAt_y0» := recovered_5

lemma recovered_6
    (f g : ℝ → ℝ) (I J : Set ℝ) (x0 p q : ℝ)
    (hpx0 : p < x0)
    (hx0q : x0 < q)
    (hIcc_subset_I : Set.Icc p q ⊆ I)
    (hMaps_f : Set.MapsTo f (Set.Icc p q) J)
    (hleft : ∀ ⦃x⦄, x ∈ I → f x ∈ J → g (f x) = x)
    (hright : Set.RightInvOn g f J)
    (horder : StrictMonoOn f (Set.Icc p q) ∨ StrictAntiOn f (Set.Icc p q)) :
    (MonotoneOn g (f '' Set.Icc p q) ∨ AntitoneOn g (f '' Set.Icc p q)) ∧
      g '' (f '' Set.Icc p q) ∈ nhds x0 := by
  exact _root_.Real.inverse_orderOn_image_Icc_and_image_mem_nhds f g I J x0 p q hpx0 hx0q hIcc_subset_I hMaps_f hleft hright horder

#print axioms recovered_6
alias «helperForTheorem_6_9_orderBehaviorOf_g_on_localImage» := recovered_6

lemma recovered_7
    (f g : ℝ → ℝ) (I J : Set ℝ) (x0 : ℝ)
    (hinj : Set.InjOn f I)
    (hI_open : IsOpen I)
    (hI_interval : Convex ℝ I)
    (hx0 : x0 ∈ I)
    (hdiff : DifferentiableOn ℝ f I)
    (hJ_open : IsOpen J)
    (hy0 : f x0 ∈ J)
    (hMapsInv : Set.MapsTo g J I)
    (hleft : ∀ ⦃x⦄, x ∈ I → f x ∈ J → g (f x) = x)
    (hright : Set.RightInvOn g f J) :
    ContinuousAt g (f x0) := by
  first
  | exact _root_.Real.continuousAt_inverse_of_injOn
  | exact _root_.Real.continuousAt_inverse_of_injOn (f := f) (g := g) (I := I) (J := J) (x0 := x0) (hinj := hinj) (hI_open := hI_open) (hI_interval := hI_interval) (hx0 := hx0) (hdiff := hdiff) (hJ_open := hJ_open) (hy0 := hy0) (hMapsInv := hMapsInv) (hleft := hleft) (hright := hright)
  | solve | apply _root_.Real.continuousAt_inverse_of_injOn <;> assumption
  | solve | symm; apply _root_.Real.continuousAt_inverse_of_injOn <;> assumption

#print axioms recovered_7
alias «helperForTheorem_6_9_continuousAt_g_at_y0» := recovered_7

lemma recovered_8
    (f g : ℝ → ℝ) (I J : Set ℝ) (x0 : ℝ)
    (hinj : Set.InjOn f I)
    (hI_open : IsOpen I)
    (hI_interval : Convex ℝ I)
    (hx0 : x0 ∈ I)
    (hdiff : DifferentiableOn ℝ f I)
    (hderiv_ne : deriv f x0 ≠ 0)
    (hJ_open : IsOpen J)
    (hy0 : f x0 ∈ J)
    (hMapsInv : Set.MapsTo g J I)
    (hleft : ∀ ⦃x⦄, x ∈ I → f x ∈ J → g (f x) = x)
    (hright : Set.RightInvOn g f J) :
    HasDerivAt g (deriv f x0)⁻¹ (f x0) := by
  first
  | exact _root_.Real.hasDerivAt_inverse_of_injOn
  | exact _root_.Real.hasDerivAt_inverse_of_injOn (f := f) (g := g) (I := I) (J := J) (x0 := x0) (hinj := hinj) (hI_open := hI_open) (hI_interval := hI_interval) (hx0 := hx0) (hdiff := hdiff) (hderiv_ne := hderiv_ne) (hJ_open := hJ_open) (hy0 := hy0) (hMapsInv := hMapsInv) (hleft := hleft) (hright := hright)
  | solve | apply _root_.Real.hasDerivAt_inverse_of_injOn <;> assumption
  | solve | symm; apply _root_.Real.hasDerivAt_inverse_of_injOn <;> assumption

#print axioms recovered_8
alias «helperForTheorem_6_9_hasDerivAt_g_at_y0» := recovered_8

theorem recovered_9
    (f g : ℝ → ℝ) (I J : Set ℝ) (x0 : ℝ)
    (hinj : Set.InjOn f I)
    (hI_open : IsOpen I)
    (hI_interval : Convex ℝ I)
    (hx0 : x0 ∈ I)
    (hdiff : DifferentiableOn ℝ f I)
    (hderiv_ne : deriv f x0 ≠ 0)
    (hJ_open : IsOpen J)
    (hJ_interval : Convex ℝ J)
    (hy0 : f x0 ∈ J)
    (hMapsInv : Set.MapsTo g J I)
    (hleft : ∀ ⦃x⦄, x ∈ I → f x ∈ J → g (f x) = x)
    (hright : Set.RightInvOn g f J) :
    DifferentiableAt ℝ g (f x0) ∧ deriv g (f x0) = 1 / deriv f x0 := by
  first
  | exact _root_.Real.differentiableAt_inverse_and_deriv
  | exact _root_.Real.differentiableAt_inverse_and_deriv (f := f) (g := g) (I := I) (J := J) (x0 := x0) (hinj := hinj) (hI_open := hI_open) (hI_interval := hI_interval) (hx0 := hx0) (hdiff := hdiff) (hderiv_ne := hderiv_ne) (hJ_open := hJ_open) (hJ_interval := hJ_interval) (hy0 := hy0) (hMapsInv := hMapsInv) (hleft := hleft) (hright := hright)
  | solve | apply _root_.Real.differentiableAt_inverse_and_deriv <;> assumption
  | solve | symm; apply _root_.Real.differentiableAt_inverse_and_deriv <;> assumption

#print axioms recovered_9
alias «inverse_function_theorem_one_variable_6_9» := recovered_9

def recovered_10 (f : ℝ → ℝ) (x0 : ℝ) : Prop :=
  ∃ a b c d : ℝ,
    a < x0 ∧ x0 < b ∧ c < f x0 ∧ f x0 < d ∧
    Set.BijOn f (Set.Ioo a b) (Set.Ioo c d)

                                                                          
                                                                    
                                                                                       
                                                                             
                                                                        
                                                  
                                

example : @recovered_10 = (by first | exact @_root_.Real.LocallyInvertibleNear | (apply _root_.Real.LocallyInvertibleNear <;> assumption) | (intros; apply _root_.Real.LocallyInvertibleNear <;> assumption)) := rfl
#print axioms recovered_10
abbrev LocallyInvertibleNear (f : ℝ → ℝ) (x0 : ℝ) : Prop :=
  ∃ a b c d : ℝ,
    a < x0 ∧ x0 < b ∧ c < f x0 ∧ f x0 < d ∧
    Set.BijOn f (Set.Ioo a b) (Set.Ioo c d)

                                                                          
                                                                    
                                                                                       
                                                                             
                                                                        
                                                  
                                

theorem recovered_11
    {n : ℕ}
    {E : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {x0 : Fin n → ℝ}
    (hE_open : IsOpen E)
    (hcont : ContDiffOn ℝ 1 f E)
    (hx0 : x0 ∈ E)
    (f0 : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (hderiv : fderiv ℝ f x0 = (f0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) :
    ∃ U V : Set (Fin n → ℝ),
      IsOpen U ∧ IsOpen V ∧ x0 ∈ U ∧ U ⊆ E ∧ f x0 ∈ V ∧
      Set.BijOn f U V ∧
      ∃ g : (Fin n → ℝ) → (Fin n → ℝ),
        Set.MapsTo g V U ∧ Set.LeftInvOn g f U ∧ Set.RightInvOn g f V ∧
        DifferentiableAt ℝ g (f x0) ∧
        fderiv ℝ g (f x0) =
          ((f0.symm : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
            (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := by
  first
  | exact _root_.ContDiffOn.exists_local_inverse_of_fderiv_equiv
  | exact _root_.ContDiffOn.exists_local_inverse_of_fderiv_equiv (n := n) (E := E) (f := f) (x0 := x0) (hE_open := hE_open) (hcont := hcont) (hx0 := hx0) (f0 := f0) (hderiv := hderiv)
  | solve | apply _root_.ContDiffOn.exists_local_inverse_of_fderiv_equiv <;> assumption
  | solve | symm; apply _root_.ContDiffOn.exists_local_inverse_of_fderiv_equiv <;> assumption

#print axioms recovered_11
alias «inverse_function_theorem_several_variables_6_10» := recovered_11
end Section07
end Chap06



end Recovery_F_d630b69d9a66b0bfa6ba11ee
