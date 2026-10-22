import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap04.section01
import ReasLib.Analysis.Calculus.DifferenceQuotient
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c7f5473262569dc073623414



section Chap04
section Section01

open Filter Topology

                                                                          
                                                                              
                                                                        
                                                                          
                                                                        
                         

noncomputable def recovered_0 (f : ℝ → ℝ) (c x : ℝ) : ℝ :=
  (f x - f c) / (x - c)

                                                                              
                           

theorem recovered_owner_equation_0 (f : ℝ → ℝ) (c x : ℝ) : recovered_0 (f := f) (c := c) (x := x) = (_root_.slope f c x) := by
  simp [recovered_0, slope_def_field]

#print axioms recovered_owner_equation_0
#print axioms recovered_0
noncomputable abbrev differenceQuotient (f : ℝ → ℝ) (c x : ℝ) : ℝ :=
  (f x - f c) / (x - c)

                                                                              
                           

def recovered_1 (I : Set ℝ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  c ∈ I ∧
    ∃ L : ℝ,
      Tendsto (fun x => differenceQuotient f c x)
        (nhdsWithin c {x | x ≠ c}) (𝓝 L)

                                                                             
         

example : @recovered_1 = (by first | exact @_root_.Real.DifferentiableAtOn | (apply _root_.Real.DifferentiableAtOn <;> assumption) | (intros; apply _root_.Real.DifferentiableAtOn <;> assumption)) := rfl
#print axioms recovered_1
abbrev DifferentiableAtOn (I : Set ℝ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  c ∈ I ∧
    ∃ L : ℝ,
      Tendsto (fun x => differenceQuotient f c x)
        (nhdsWithin c {x | x ≠ c}) (𝓝 L)

                                                                             
         

noncomputable def recovered_2 (I : Set ℝ) (f : ℝ → ℝ) (c : ℝ)
    (h : DifferentiableAtOn I f c) : ℝ :=
  Classical.choose h.2

                                                                          
               

example : @recovered_2 = (by first | exact @_root_.Real.derivativeAtOn | (apply _root_.Real.derivativeAtOn <;> assumption) | (intros; apply _root_.Real.derivativeAtOn <;> assumption)) := rfl
#print axioms recovered_2
noncomputable abbrev derivativeAtOn (I : Set ℝ) (f : ℝ → ℝ) (c : ℝ)
    (h : DifferentiableAtOn I f c) : ℝ :=
  Classical.choose h.2

                                                                          
               

lemma recovered_3 {I : Set ℝ} {f : ℝ → ℝ} {c : ℝ} :
    DifferentiableAtOn I f c ↔ c ∈ I ∧ ∃ L : ℝ, HasDerivAt f L c := by
  constructor
  · rintro ⟨hcI, L, hL⟩
    refine ⟨hcI, L, ?_⟩
    apply (hasDerivAt_iff_tendsto_slope).2
    simpa [differenceQuotient, slope_fun_def_field] using hL
  · rintro ⟨hcI, L, hL⟩
    refine ⟨hcI, L, ?_⟩
    have hL' : Tendsto (slope f c) (𝓝[≠] c) (𝓝 L) :=
      (hasDerivAt_iff_tendsto_slope).1 hL
    simpa [differenceQuotient, slope_fun_def_field] using hL'

#print axioms recovered_3
alias «differentiableAtOn_iff_hasDerivAt» := recovered_3

noncomputable def recovered_4 (I : Set ℝ) (f : ℝ → ℝ)
    (h : ∀ c ∈ I, DifferentiableAtOn I f c) : I → ℝ :=
  fun x => derivativeAtOn I f x.1 (h x.1 x.property)

                                                                              
                                                                              
                      

example : @recovered_4 = (by first | exact @_root_.Real.derivativeOn | (apply _root_.Real.derivativeOn <;> assumption) | (intros; apply _root_.Real.derivativeOn <;> assumption)) := rfl
#print axioms recovered_4
noncomputable abbrev derivativeOn (I : Set ℝ) (f : ℝ → ℝ)
    (h : ∀ c ∈ I, DifferentiableAtOn I f c) : I → ℝ :=
  fun x => derivativeAtOn I f x.1 (h x.1 x.property)

                                                                              
                                                                              
                      

lemma recovered_5 (c : ℝ) : HasDerivAt (fun x => x ^ 2) (2 * c) c := by
                                                                                
  have h_id : HasDerivAt (fun x : ℝ => x) 1 c := by
    simpa using (hasDerivAt_id c)
  simpa [pow_two, two_mul] using h_id.mul h_id

#print axioms recovered_5
alias «hasDerivAt_sq» := recovered_5

lemma recovered_6 (a b c : ℝ) :
    HasDerivAt (fun x => a * x + b) a c := by
                                                             
  have h_linear : HasDerivAt (fun x => a * x) a c := by
    simpa [mul_one] using (hasDerivAt_id c).const_mul a
                                                      
  simpa using h_linear.add_const b

#print axioms recovered_6
alias «hasDerivAt_affine» := recovered_6

lemma recovered_7 {c : ℝ} (hc : 0 < c) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt c)) c := by
  have hc' : c ≠ 0 := ne_of_gt hc
  simpa using Real.hasDerivAt_sqrt hc'

#print axioms recovered_7
alias «hasDerivAt_sqrt_pos» := recovered_7

lemma recovered_8 {x : ℝ} (hx : 0 < x) :
    differenceQuotient (fun x : ℝ => |x|) 0 x = 1 := by
  have hx_ne : x ≠ 0 := ne_of_gt hx
  simp [differenceQuotient, abs_zero, abs_of_pos hx, hx_ne]

#print axioms recovered_8
alias «differenceQuotient_abs_pos» := recovered_8

lemma recovered_9 {x : ℝ} (hx : x < 0) :
    differenceQuotient (fun x : ℝ => |x|) 0 x = -1 := by
  have hx_ne : x ≠ 0 := ne_of_lt hx
  have hx_div : (-x) / x = -1 := by
    have hx_self : x / x = (1 : ℝ) := by simpa using div_self hx_ne
    simp [neg_div, hx_self]
  simp [differenceQuotient, abs_zero, abs_of_neg hx, hx_div]

#print axioms recovered_9
alias «differenceQuotient_abs_neg» := recovered_9

lemma recovered_10 :
    ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
  first
  | exact _root_.not_differentiableAt_abs_zero
  | solve | apply _root_.not_differentiableAt_abs_zero <;> assumption
  | solve | symm; apply _root_.not_differentiableAt_abs_zero <;> assumption

#print axioms recovered_10
alias «abs_not_differentiable_at_zero» := recovered_10

theorem recovered_11 {f : ℝ → ℝ} {c : ℝ}
 (h : DifferentiableAt ℝ f c) : ContinuousAt f c := by
  simpa using h.continuousAt

#print axioms recovered_11
alias «differentiableAt_real_continuousAt» := recovered_11

theorem recovered_12 {f : ℝ → ℝ} {c α : ℝ}
    (hf : DifferentiableAt ℝ f c) :
    DifferentiableAt ℝ (fun x => α * f x) c ∧
      deriv (fun x => α * f x) c = α * deriv f c := by
  classical
  have h :=
    (hf.hasDerivAt.const_mul α :
      HasDerivAt (fun x => α * f x) (α * deriv f c) c)
  exact ⟨h.differentiableAt, h.deriv⟩

#print axioms recovered_12
alias «deriv_const_mul_at» := recovered_12

theorem recovered_13 {f g : ℝ → ℝ} {c : ℝ}
    (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g c) :
    DifferentiableAt ℝ (fun x => f x + g x) c ∧
      deriv (fun x => f x + g x) c = deriv f c + deriv g c := by
  classical
  have h :=
    (hf.hasDerivAt.add hg.hasDerivAt :
      HasDerivAt (fun x => f x + g x) (deriv f c + deriv g c) c)
  exact ⟨h.differentiableAt, h.deriv⟩

#print axioms recovered_13
alias «deriv_add_at» := recovered_13

theorem recovered_14 {I : Set ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (_hc : c ∈ I) (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g c) :
    DifferentiableAt ℝ (fun x => f x * g x) c ∧
      deriv (fun x => f x * g x) c =
        f c * deriv g c + deriv f c * g c := by
  classical
  have h :=
    (hf.hasDerivAt.mul hg.hasDerivAt :
      HasDerivAt (fun x => f x * g x) (deriv f c * g c + f c * deriv g c) c)
  refine ⟨h.differentiableAt, ?_⟩
  simpa [add_comm] using h.deriv

#print axioms recovered_14
alias «deriv_mul_at» := recovered_14

theorem recovered_15 {I : Set ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (hc : c ∈ I) (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g c)
    (hgnz : ∀ x ∈ I, g x ≠ 0) :
    DifferentiableAt ℝ (fun x => f x / g x) c ∧
      deriv (fun x => f x / g x) c =
        (deriv f c * g c - f c * deriv g c) / (g c) ^ 2 := by
  classical
  have hgnz' : g c ≠ 0 := hgnz c hc
  have h :
      HasDerivAt (fun x => f x / g x)
        ((deriv f c * g c - f c * deriv g c) / (g c) ^ 2) c := by
    simpa using (hf.hasDerivAt.div hg.hasDerivAt hgnz')
  exact ⟨h.differentiableAt, h.deriv⟩

#print axioms recovered_15
alias «deriv_div_at» := recovered_15

lemma recovered_16 {f g : ℝ → ℝ} {c : ℝ}
    (hgd : DifferentiableAt ℝ g c) (hfd : DifferentiableAt ℝ f (g c)) :
    HasDerivAt (fun x => f (g x)) (deriv f (g c) * deriv g c) c := by
  classical
  simpa using (hfd.hasDerivAt.comp c hgd.hasDerivAt)

#print axioms recovered_16
alias «hasDerivAt_comp_at» := recovered_16

theorem recovered_17 {f g : ℝ → ℝ} {c : ℝ}
    (hgd : DifferentiableAt ℝ g c) (hfd : DifferentiableAt ℝ f (g c)) :
    DifferentiableAt ℝ (fun x => f (g x)) c ∧
      deriv (fun x => f (g x)) c = deriv f (g c) * deriv g c := by
  classical
  have h := hasDerivAt_comp_at hgd hfd
  exact ⟨h.differentiableAt, h.deriv⟩

#print axioms recovered_17
alias «deriv_comp_at» := recovered_17
end Section01
end Chap04



end Recovery_F_c7f5473262569dc073623414
