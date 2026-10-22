import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import Mathlib.Analysis.Convex.Strong
import Mathlib.Data.EReal.Operations
import ReasLib.Analysis.Convex.StrongConvexity
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_4857b8006bdfbb175e74a1a0





                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                               
                                                                                                
                                                          

                                                                                               
                        
                                                                                              
                                                                                         

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
                                                                                                
                                                                              

private theorem recovered_1
    {f : E → EReal} {x y : E} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    (h_ne_bot : ∀ z, f z ≠ ⊥) {t : ℝ} :
    (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y =
      ((t * (f x).toReal + (1 - t) * (f y).toReal : ℝ) : EReal) := by
  have hx_top : f x ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hx)
  have hy_top : f y ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hy)
                                                                                                
  calc
    (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y =
        (t : EReal) * (((f x).toReal : ℝ) : EReal) +
          ((1 - t : ℝ) : EReal) * (((f y).toReal : ℝ) : EReal) := by
      rw [EReal.coe_toReal hx_top (h_ne_bot x), EReal.coe_toReal hy_top (h_ne_bot y)]
    _ = (((t * (f x).toReal : ℝ) : EReal) +
          (((1 - t) * (f y).toReal : ℝ) : EReal)) := by
      rw [EReal.coe_mul, EReal.coe_mul]
    _ = ((t * (f x).toReal + (1 - t) * (f y).toReal : ℝ) : EReal) := by
      rw [← EReal.coe_add]

#print axioms recovered_1
alias «weightedValue_eq_coe_toRealCombo» := recovered_1
omit [NormedSpace ℝ E] in
                                                                                                  
                                                                    

private theorem recovered_2
    {f : E → EReal} {σ : ℝ} {x y : E} (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f) {t : ℝ} :
    (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
        (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) =
      ((t * (f x).toReal + (1 - t) * (f y).toReal -
        ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : ℝ) : EReal) := by
                                                                                                   
  calc
    (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
        (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) =
      ((t * (f x).toReal + (1 - t) * (f y).toReal : ℝ) : EReal) -
        (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) := by
      rw [weightedValue_eq_coe_toRealCombo hx hy h_ne_bot]
    _ = ((t * (f x).toReal + (1 - t) * (f y).toReal -
        ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : ℝ) : EReal) := by
      rw [EReal.coe_sub]

#print axioms recovered_2
alias «strongConvexSegmentRhs_coe» := recovered_2

private theorem recovered_3
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    {x y : E} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • x + (1 - t) • y ∈ effective_domain f := by
  have hseg :
      f (t • x + (1 - t) • y) ≤
        (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
          (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) :=
    hf.segment_ineq hx hy ht
  have hweighted_top :
      (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
        (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) < ⊤ := by
    rw [strongConvexSegmentRhs_coe (f := f) (σ := σ) hf.ne_bot hx hy]
    exact EReal.coe_lt_top _
                                                                           
  exact mem_effective_domain.mpr (lt_of_le_of_lt hseg hweighted_top)

#print axioms recovered_3
alias «segment_mem_effectiveDomain_of_isStronglyConvex» := recovered_3

private theorem recovered_4
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    {x y : E} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (f (t • x + (1 - t) • y)).toReal ≤
      t * (f x).toReal + (1 - t) * (f y).toReal -
        ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) := by
  have hseg :
      f (t • x + (1 - t) • y) ≤
        (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
          (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) :=
    hf.segment_ineq hx hy ht
  have hweighted_ne_top :
      (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
        (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) ≠ ⊤ := by
    rw [strongConvexSegmentRhs_coe (f := f) (σ := σ) hf.ne_bot hx hy]
    exact (EReal.coe_lt_top _).ne
  have hweighted_toReal :
      ((t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
          (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal)).toReal =
        t * (f x).toReal + (1 - t) * (f y).toReal -
          ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) := by
    simpa using congrArg EReal.toReal
      (strongConvexSegmentRhs_coe (f := f) (σ := σ) hf.ne_bot hx hy (t := t))
                                                                                          
  have htoReal :=
    EReal.toReal_le_toReal hseg (hf.ne_bot _) hweighted_ne_top
  rw [hweighted_toReal] at htoReal
  simpa [mul_assoc, mul_left_comm, mul_comm] using htoReal

#print axioms recovered_4
alias «toReal_segmentIneq_of_isStronglyConvex» := recovered_4

private theorem recovered_5
    {f : E → EReal} {σ : ℝ}
    (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hsc : StrongConvexOn (effective_domain f) σ (fun z ↦ (f z).toReal))
    {x y : E} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f (t • x + (1 - t) • y) ≤
      (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
        (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  change
    UniformConvexOn (effective_domain f) (fun r ↦ σ / (2 : ℝ) * r ^ 2)
      (fun z ↦ (f z).toReal) at hsc
  have hsum : t + (1 - t) = 1 := by
    linarith
  have hz : t • x + (1 - t) • y ∈ effective_domain f :=
    hsc.1 hx hy ht.1 (sub_nonneg.mpr ht.2) hsum
  have htoReal :
      (f (t • x + (1 - t) • y)).toReal ≤
        t * (f x).toReal + (1 - t) * (f y).toReal -
          ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) := by
                                                                                               
    simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
      hsc.2 hx hy ht.1 (sub_nonneg.mpr ht.2) hsum
                                                                                          
  calc
    f (t • x + (1 - t) • y) =
        (((f (t • x + (1 - t) • y)).toReal : ℝ) : EReal) := by
      symm
      exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hz))
        (h_ne_bot _)
    _ ≤ ((t * (f x).toReal + (1 - t) * (f y).toReal -
        ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : ℝ) : EReal) :=
      EReal.coe_le_coe htoReal
    _ = (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
        (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) := by
      symm
      exact strongConvexSegmentRhs_coe (f := f) (σ := σ) h_ne_bot hx hy

#print axioms recovered_5
alias «segmentIneq_of_strongConvexOn_toReal» := recovered_5

theorem recovered_6
    {f : E → EReal} {σ : ℝ} :
    is_strongly_convex_function f σ ↔
      0 < σ ∧
        (∀ x, f x ≠ ⊥) ∧
        StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal) := by
  first
  | exact _root_.is_strongly_convex_function_iff_strongConvexOn_toReal
  | exact _root_.is_strongly_convex_function_iff_strongConvexOn_toReal (f := f) (σ := σ)
  | solve | apply _root_.is_strongly_convex_function_iff_strongConvexOn_toReal <;> assumption
  | solve | symm; apply _root_.is_strongly_convex_function_iff_strongConvexOn_toReal <;> assumption

#print axioms recovered_6
alias «is_strongly_convex_function_iff_strongConvexOn_toReal» := recovered_6

theorem recovered_7
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ) :
    StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal) := by
  first
  | exact _root_.strongConvexOn_toReal_of_is_strongly_convex_function
  | exact _root_.strongConvexOn_toReal_of_is_strongly_convex_function (f := f) (σ := σ) (hf := hf)
  | solve | apply _root_.strongConvexOn_toReal_of_is_strongly_convex_function <;> assumption
  | solve | symm; apply _root_.strongConvexOn_toReal_of_is_strongly_convex_function <;> assumption

#print axioms recovered_7
alias «strongConvexOn_toReal_of_is_strongly_convex_function» := recovered_7

theorem is_strongly_convex_function.recovered_8
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ) :
    Convex ℝ (effective_domain f) := by
  first
  | exact _root_.is_strongly_convex_function.convex_effective_domain
  | exact _root_.is_strongly_convex_function.convex_effective_domain (f := f) (σ := σ) (hf := hf)
  | solve | apply _root_.is_strongly_convex_function.convex_effective_domain <;> assumption
  | solve | symm; apply _root_.is_strongly_convex_function.convex_effective_domain <;> assumption

#print axioms is_strongly_convex_function.recovered_8
alias «is_strongly_convex_function».«convex_effective_domain» := is_strongly_convex_function.recovered_8
end



end Recovery_F_4857b8006bdfbb175e74a1a0
