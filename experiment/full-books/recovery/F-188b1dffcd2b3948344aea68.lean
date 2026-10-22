import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_15
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import ReasLib.Analysis.Optimization.DualBlockProximalGradient
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_188b1dffcd2b3948344aea68







                                                                               

universe u

section

variable {E : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                              
                                                                                               
                                                              
                                                
                                                                               
                                       
                                                                                            
                                         
                                                                

                                                                                             
                                                                                               
                    

                                                                                           
                                                                                     
                                                                                           
                                             

class recovered_structure_0
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) (σ : PosReal) : Prop
    extends IsProperExtendedRealFunction f where
  f_closed : LowerSemicontinuous f
  f_strongly_convex :
    StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal)
  g_proper (i : Fin p) : IsProperExtendedRealFunction (g i)
  g_closed (i : Fin p) : LowerSemicontinuous (g i)
  g_convex (i : Fin p) : is_convex_function (g i)
  qualification :
    (intrinsicInterior ℝ (effective_domain f) ∩
      ⋂ i : Fin p, intrinsicInterior ℝ (effective_domain (g i))).Nonempty

                                                                                                 
                                                                        

theorem recovered_structure_equivalence_0 {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) (σ : PosReal) : recovered_structure_0 (p := p) (f := f) (g := g) (σ := σ) ↔ (_root_.IsDualBlockProximalGradientProblem f g σ) := by
  constructor
  · intro h; exact { toIsProperExtendedRealFunction := h.toIsProperExtendedRealFunction, f_closed := h.f_closed, f_strongly_convex := h.f_strongly_convex, g_proper := h.g_proper, g_closed := h.g_closed, g_convex := h.g_convex, qualification := h.qualification }
  · intro h; exact { toIsProperExtendedRealFunction := h.toIsProperExtendedRealFunction, f_closed := h.f_closed, f_strongly_convex := h.f_strongly_convex, g_proper := h.g_proper, g_closed := h.g_closed, g_convex := h.g_convex, qualification := h.qualification }
#print axioms recovered_structure_equivalence_0
abbrev IsDualBlockProximalGradientProblem := @recovered_structure_0

theorem recovered_1
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) :
    (intrinsicInterior ℝ (effective_domain f) ∩
      ⋂ i : Fin p, intrinsicInterior ℝ (effective_domain (g i))).Nonempty ↔
      ∃ xHat,
        xHat ∈ intrinsicInterior ℝ (effective_domain f) ∧
        ∀ i : Fin p, xHat ∈ intrinsicInterior ℝ (effective_domain (g i)) := by
  constructor
  · rintro ⟨xHat, hxHat⟩
    exact ⟨xHat, hxHat.1, by simpa [Set.mem_iInter] using hxHat.2⟩
  · rintro ⟨xHat, hxHat, hxHatBlocks⟩
    refine ⟨xHat, ?_⟩
    exact ⟨hxHat, by simpa [Set.mem_iInter] using hxHatBlocks⟩
#print axioms recovered_1
alias «qualification_nonempty_iff_exists_mem_intrinsicInterior» := recovered_1
namespace IsDualBlockProximalGradientProblem

                                                                               

instance recovered_2
    {p : ℕ} {f : E → EReal} {g : Fin p → E → EReal} {σ : PosReal}
    (h : IsDualBlockProximalGradientProblem f g σ) :
    IsProperExtendedRealFunction f :=
  h.toIsProperExtendedRealFunction

                                                                                                
                 

theorem recovered_owner_equation_2 {p : ℕ} {f : E → EReal} {g : Fin p → E → EReal} {σ : PosReal} (h : IsDualBlockProximalGradientProblem f g σ) : IsDualBlockProximalGradientProblem.recovered_2 (p := p) (f := f) (g := g) (σ := σ) (h := h) = (by
  letI : _root_.IsDualBlockProximalGradientProblem f g σ := (recovered_structure_equivalence_0 f g σ).mp h
  exact _root_.IsDualBlockProximalGradientProblem.toIsProperExtendedRealFunction g σ) := by exact Subsingleton.elim _ _
#print axioms recovered_owner_equation_2
#print axioms IsDualBlockProximalGradientProblem.recovered_2
noncomputable abbrev instIsProperExtendedRealFunctionOfIsDualBlockProximalGradientProblem := @IsDualBlockProximalGradientProblem.recovered_2

theorem recovered_3
    {p : ℕ} {f : E → EReal} {g : Fin p → E → EReal} {σ : PosReal}
    (h : IsDualBlockProximalGradientProblem f g σ) :
    ∃ xHat,
      xHat ∈ intrinsicInterior ℝ (effective_domain f) ∧
      ∀ i : Fin p, xHat ∈ intrinsicInterior ℝ (effective_domain (g i)) := by
  exact (qualification_nonempty_iff_exists_mem_intrinsicInterior f g).1 h.qualification
#print axioms IsDualBlockProximalGradientProblem.recovered_3
alias «exists_mem_intrinsicInterior» := IsDualBlockProximalGradientProblem.recovered_3
end IsDualBlockProximalGradientProblem

end



end Recovery_F_188b1dffcd2b3948344aea68
