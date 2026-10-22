import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Lemma_12_5
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_15
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_67
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_1
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_2
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Lemma_12_3
import ReasLib.Analysis.Optimization.DualProximalGradient
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_10a558c9ba3779829ff38e3a








                                                                               

noncomputable section

open scoped Gradient

universe u v

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

                                                               
                                                                                        
                                           

lemma recovered_0
    (σ : PosReal) (f : E → EReal) (A : E →ₗ[ℝ] V) (b : E)
    (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal))
    (v : V) :
    ∇ (fun z : V ↦ (((f∗) (A.adjoint z + b)).toReal)) v =
      A (∇ (fun x : E ↦ (((f∗) x).toReal)) (A.adjoint v + b)) := by
  let fStarReal : E → ℝ := fun x ↦ (((f∗) x).toReal)
  let AadjMap : V →L[ℝ] E := A.adjoint.toContinuousLinearMap
  have hdiffFStar : DifferentiableAt ℝ fStarReal (A.adjoint v + b) := by
                                                                                               
    simpa [fStarReal] using
      (conjugate_function_primal_is_l_smooth_on_of_proper_closed_strongConvexOn
        σ f hf_proper hf_closed hf_strong).1
        (A.adjoint v + b)
        (by simp)
  have hdiffShifted : DifferentiableAt ℝ (fun x : E ↦ fStarReal (x + b)) (A.adjoint v) := by
                                                                                       
    rw [differentiableAt_comp_add_right b]
    simpa [fStarReal] using hdiffFStar
  have hderiv :
      fderiv ℝ (fun z : V ↦ fStarReal (A.adjoint z + b)) v =
        (fderiv ℝ fStarReal (A.adjoint v + b)).comp AadjMap := by
                                                                                            
                                                     
    change fderiv ℝ (fun z : V ↦ (fun x : E ↦ fStarReal (x + b)) (A.adjoint z)) v =
      (fderiv ℝ fStarReal (A.adjoint v + b)).comp AadjMap
    have hcomp :
        fderiv ℝ (fun z : V ↦ (fun x : E ↦ fStarReal (x + b)) (A.adjoint z)) v =
          (fderiv ℝ (fun x : E ↦ fStarReal (x + b)) (A.adjoint v)).comp AadjMap := by
      simpa [AadjMap] using (hdiffShifted.hasFDerivAt.comp v AadjMap.hasFDerivAt).fderiv
    rw [hcomp, fderiv_comp_add_right b]
  have hgradMap :
      (fderiv ℝ fStarReal (A.adjoint v + b)).comp AadjMap =
        (InnerProductSpace.toDual ℝ V)
          (A (∇ (fun x : E ↦ (((f∗) x).toReal)) (A.adjoint v + b))) := by
                                                                                           
    have hgradAt := hdiffFStar.hasGradientAt
    have hFDerivAt := hgradAt.hasFDerivAt
    have hgradFStar :
        fderiv ℝ fStarReal (A.adjoint v + b) =
          (InnerProductSpace.toDual ℝ E)
            (∇ (fun x : E ↦ (((f∗) x).toReal)) (A.adjoint v + b)) := by
      simpa [fStarReal] using hFDerivAt.fderiv
    ext y
    calc
      ((fderiv ℝ fStarReal (A.adjoint v + b)).comp AadjMap) y
          = fderiv ℝ fStarReal (A.adjoint v + b) (AadjMap y) := by
              rfl
      _ = fderiv ℝ fStarReal (A.adjoint v + b) (A.adjoint y) := by
            simp [AadjMap]
      _ = inner ℝ (∇ (fun x : E ↦ (((f∗) x).toReal)) (A.adjoint v + b)) (A.adjoint y) := by
            rw [hgradFStar, InnerProductSpace.toDual_apply_apply]
      _ = inner ℝ (A (∇ (fun x : E ↦ (((f∗) x).toReal)) (A.adjoint v + b))) y := by
            rw [LinearMap.adjoint_inner_right]
      _ =
          (InnerProductSpace.toDual ℝ V)
            (A (∇ (fun x : E ↦ (((f∗) x).toReal)) (A.adjoint v + b))) y := by
            rfl
                                                                                
  simpa [gradient, fStarReal] using
    congrArg ((InnerProductSpace.toDual ℝ V).symm) (hderiv.trans hgradMap)
#print axioms recovered_0
alias «shiftedGradientConjugatePullback_eq» := recovered_0

lemma recovered_1
    (g : V → EReal) (hg_proper : IsProperExtendedRealFunction g)
    (hg_convex : is_convex_function g) (L : PosReal) (w : V) :
    prox[((((1 / L : PosReal) : EReal) • fun z : V ↦ (g∗) (-z)))] w =
      (fun u ↦ -u) '' prox[((((1 / L : PosReal) : EReal) • (g∗)))] (-w) := by
  let gScaled : V → EReal := (((1 / L : PosReal) : EReal) • (g∗))
  let φ : V →ᴬ[ℝ] V := (-ContinuousLinearMap.id ℝ V).toContinuousAffineMap
  have hgConjProper : IsProperExtendedRealFunction (g∗) :=
    conjugate_function_primal_proper_of_proper_convex g hg_proper hg_convex
  have hgScaledProper : IsProperExtendedRealFunction gScaled :=
    scaled_function_proper_of_pos (g∗) (1 / L : PosReal) hgConjProper
  have hφ :
      φ.contLinear ∘L ContinuousLinearMap.adjoint φ.contLinear = (1 : ℝ) • (1 : V →L[ℝ] V) := by
                                                                                            
    ext z
    simp [φ]
  calc
    prox[((((1 / L : PosReal) : EReal) • fun z : V ↦ (g∗) (-z)))] w
        = prox[gScaled ∘ φ] w := by
            congr 1
    _ =
        (fun z : V ↦ w + ((1 : ℝ)⁻¹ • ContinuousLinearMap.adjoint φ.contLinear) (z - φ w)) ''
          prox[((1 : EReal) • gScaled)] (φ w) := by
            simpa using
              proximal_mapping_precompose_continuousAffineMap
                gScaled hgScaledProper φ 1 zero_lt_one hφ w
    _ = (fun u ↦ -u) '' prox[((((1 / L : PosReal) : EReal) • (g∗)))] (-w) := by
                                                                             
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨z, ?_, ?_⟩
        · simpa [gScaled, φ] using hz
        · simp [φ]
      · rintro ⟨z, hz, hy⟩
        refine ⟨z, ?_, ?_⟩
        · simpa [gScaled, φ] using hz
        · simpa [φ] using hy
#print axioms recovered_1
alias «proxNegatedConjugate_eq_negImageScaledConjugateProx» := recovered_1

lemma recovered_2
    (g : V → EReal) (A : E →ₗ[ℝ] V) (x : E) (v yNext : V) (L : PosReal)
    (hg_proper : IsProperExtendedRealFunction g) (hg_closed : LowerSemicontinuous g)
    (hg_convex : is_convex_function g) :
    yNext ∈ (fun u ↦ -u) '' prox[((((1 / L : PosReal) : EReal) • (g∗)))] ((1 / L : ℝ) • A x - v) ↔
      yNext ∈ dual_proximal_gradient_primal_y_step g A x v L := by
  rcases scaled_function_proper_closed_convex_of_pos g hg_proper hg_closed hg_convex L with
    ⟨hgScaledProper, hgScaledClosed, hgScaledConvex⟩
  rcases prox_eq_singleton_of_proper_closed_convex
      (((L : EReal) • g)) hgScaledProper hgScaledClosed hgScaledConvex
      (A x - (L : ℝ) • v) with
    ⟨p, hpSingleton⟩
  have hdualSingleton :=
    dual_moreau_prox_eq_singleton
      g hg_proper hg_closed hg_convex L (A x - (L : ℝ) • v) p hpSingleton
  have hbase :
      ((L : ℝ)⁻¹ • (A x - (L : ℝ) • v)) = ((1 / L : ℝ) • A x - v) := by
                                                                         
    have hL : (L : ℝ) ≠ 0 := ne_of_gt L.2
    rw [smul_sub, smul_smul]
    simp [one_div, hL]
  have hdualSingletonBase :
      prox[((((1 / L : PosReal) : EReal) • (g∗)))] ((1 / L : ℝ) • A x - v) =
        {((L : ℝ)⁻¹ • ((A x - (L : ℝ) • v) - p))} := by
    simpa [hbase] using hdualSingleton
  have hnegResidual :
      -((L : ℝ)⁻¹ • ((A x - (L : ℝ) • v) - p)) =
        v - (1 / L : ℝ) • A x + (1 / L : ℝ) • p := by
                                                                                 
    have hL : (L : ℝ) ≠ 0 := ne_of_gt L.2
    calc
      -((L : ℝ)⁻¹ • ((A x - (L : ℝ) • v) - p))
          = (L : ℝ)⁻¹ • p - (L : ℝ)⁻¹ • (A x - (L : ℝ) • v) := by
              rw [smul_sub, neg_sub]
      _ = v - (1 / L : ℝ) • A x + (1 / L : ℝ) • p := by
            rw [smul_sub, smul_smul]
            simp [one_div, hL, sub_eq_add_neg, add_left_comm, add_comm]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have huSingleton :
        u = (L : ℝ)⁻¹ • ((A x - (L : ℝ) • v) - p) := by
      have : u ∈ ({((L : ℝ)⁻¹ • ((A x - (L : ℝ) • v) - p))} : Set V) := by
        rw [hdualSingletonBase] at hu
        exact hu
      simpa using this
                                                                                           
    rw [mem_dual_proximal_gradient_primal_y_step_iff]
    refine ⟨p, ?_, ?_⟩
    · have hpMem : p ∈ ({p} : Set V) := by simp
      simp [hpSingleton]
    · simp [huSingleton, hnegResidual]
  · intro hy
                                                                                         
                                   
    rw [mem_dual_proximal_gradient_primal_y_step_iff] at hy
    rcases hy with ⟨p', hp', hyEq⟩
    have hp'Eq : p' = p := by
      have : p' ∈ ({p} : Set V) := by
        simpa [hpSingleton] using hp'
      simpa using this
    refine ⟨(L : ℝ)⁻¹ • ((A x - (L : ℝ) • v) - p), ?_, ?_⟩
    · rw [hdualSingletonBase]
      simp
    · simp [hyEq, hp'Eq, hnegResidual]
#print axioms recovered_2
alias «negScaledConjugateProx_mem_iff_memDualPrimalYStep» := recovered_2

theorem recovered_3
    (σ : PosReal) (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) (b : E)
    (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal))
    (hg_proper : IsProperExtendedRealFunction g) (hg_closed : LowerSemicontinuous g)
    (hg_convex : is_convex_function g) (y v : V) (L : PosReal) :
    y ∈ dual_based_proximal_gradient_dual_step
      (fun z : V ↦ (g∗) (-z))
      (fun w ↦ ∇ (fun z : V ↦ (((f∗) (A.adjoint z + b)).toReal)) w)
      L
      v ↔
      y ∈ dual_proximal_gradient_primal_y_step
        g
        A
        (∇ (fun x : E ↦ (((f∗) x).toReal)) (A.adjoint v + b))
        v
        L := by
  rw [mem_dual_proximal_gradient_primal_y_step_iff]
  exact _root_.DualProximalGradient.mem_shiftedDualStep_iff σ f g A b hf_proper hf_closed hf_strong hg_proper hg_closed hg_convex y v L
#print axioms recovered_3
alias «dual_based_proximal_gradient_dual_step_iff_mem_dual_proximal_gradient_primal_y_step» := recovered_3
end


end


end Recovery_F_10a558c9ba3779829ff38e3a
