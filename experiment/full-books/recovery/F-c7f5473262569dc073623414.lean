import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap04.section01
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c7f5473262569dc073623414



section Chap04
section Section01

open Filter Topology

/-  Definition 4.1.1: For an interval `I ⊆ ℝ`, a function `f : ℝ → ℝ`, and
`c ∈ I`, if the limit `L = lim_{x → c} (f x - f c) / (x - c)` exists, then `f`
is differentiable at `c`, `L` is the derivative `f' c`, and the quotient
`(f x - f c) / (x - c)` is the difference quotient. If the limit exists at
every `c ∈ I`, then `f` is differentiable on `I` and yields a derivative
function `f' : I → ℝ`. -/

noncomputable def recovered_0 (f : ℝ → ℝ) (c x : ℝ) : ℝ :=
  (f x - f c) / (x - c)

/-  The book's notion of differentiability on a subset of `ℝ` via the limit of
the difference quotient. -/

example : @recovered_0 = @_root_.differenceQuotient := rfl
#print axioms recovered_0

def recovered_1 (I : Set ℝ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  c ∈ I ∧
    ∃ L : ℝ,
      Tendsto (fun x => differenceQuotient f c x)
        (nhdsWithin c {x | x ≠ c}) (𝓝 L)

/-  The derivative value provided by the existence of the difference-quotient
limit. -/

example : @recovered_1 = @_root_.DifferentiableAtOn := rfl
#print axioms recovered_1

noncomputable def recovered_2 (I : Set ℝ) (f : ℝ → ℝ) (c : ℝ)
    (h : DifferentiableAtOn I f c) : ℝ :=
  Classical.choose h.2

/-  The book's differentiability notion agrees with mathlib's `HasDerivAt`
formulation. -/

example : @recovered_2 = @_root_.derivativeAtOn := rfl
#print axioms recovered_2

lemma recovered_3 {I : Set ℝ} {f : ℝ → ℝ} {c : ℝ} :
    DifferentiableAtOn I f c ↔ c ∈ I ∧ ∃ L : ℝ, HasDerivAt f L c := by
  first
  | exact _root_.differentiableAtOn_iff_hasDerivAt
  | solve | apply _root_.differentiableAtOn_iff_hasDerivAt <;> assumption

#print axioms recovered_3

noncomputable def recovered_4 (I : Set ℝ) (f : ℝ → ℝ)
    (h : ∀ c ∈ I, DifferentiableAtOn I f c) : I → ℝ :=
  fun x => derivativeAtOn I f x.1 (h x.1 x.property)

/-  Example 4.1.2: For `f x = x^2` on `ℝ`, the derivative at any `c` satisfies
`f' c = 2c`, since the difference quotient simplifies to `x + c` and its limit
as `x → c` is `2c`. -/

example : @recovered_4 = @_root_.derivativeOn := rfl
#print axioms recovered_4

lemma recovered_5 (c : ℝ) : HasDerivAt (fun x => x ^ 2) (2 * c) c := by
  first
  | exact _root_.hasDerivAt_sq
  | solve | apply _root_.hasDerivAt_sq <;> assumption

#print axioms recovered_5

lemma recovered_6 (a b c : ℝ) :
    HasDerivAt (fun x => a * x + b) a c := by
  first
  | exact _root_.hasDerivAt_affine
  | solve | apply _root_.hasDerivAt_affine <;> assumption

#print axioms recovered_6

lemma recovered_7 {c : ℝ} (hc : 0 < c) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt c)) c := by
  first
  | exact _root_.hasDerivAt_sqrt_pos
  | solve | apply _root_.hasDerivAt_sqrt_pos <;> assumption

#print axioms recovered_7

lemma recovered_8 {x : ℝ} (hx : 0 < x) :
    differenceQuotient (fun x : ℝ => |x|) 0 x = 1 := by
  first
  | exact _root_.differenceQuotient_abs_pos
  | solve | apply _root_.differenceQuotient_abs_pos <;> assumption

#print axioms recovered_8

lemma recovered_9 {x : ℝ} (hx : x < 0) :
    differenceQuotient (fun x : ℝ => |x|) 0 x = -1 := by
  first
  | exact _root_.differenceQuotient_abs_neg
  | solve | apply _root_.differenceQuotient_abs_neg <;> assumption

#print axioms recovered_9

lemma recovered_10 :
    ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
  first
  | exact _root_.abs_not_differentiable_at_zero
  | solve | apply _root_.abs_not_differentiable_at_zero <;> assumption

#print axioms recovered_10

theorem recovered_11 {f : ℝ → ℝ} {c : ℝ}
 (h : DifferentiableAt ℝ f c) : ContinuousAt f c := by
  first
  | exact _root_.differentiableAt_real_continuousAt
  | solve | apply _root_.differentiableAt_real_continuousAt <;> assumption

#print axioms recovered_11

theorem recovered_12 {f : ℝ → ℝ} {c α : ℝ}
    (hf : DifferentiableAt ℝ f c) :
    DifferentiableAt ℝ (fun x => α * f x) c ∧
      deriv (fun x => α * f x) c = α * deriv f c := by
  first
  | exact _root_.deriv_const_mul_at
  | solve | apply _root_.deriv_const_mul_at <;> assumption

#print axioms recovered_12

theorem recovered_13 {f g : ℝ → ℝ} {c : ℝ}
    (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g c) :
    DifferentiableAt ℝ (fun x => f x + g x) c ∧
      deriv (fun x => f x + g x) c = deriv f c + deriv g c := by
  first
  | exact _root_.deriv_add_at
  | solve | apply _root_.deriv_add_at <;> assumption

#print axioms recovered_13

theorem recovered_14 {I : Set ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (_hc : c ∈ I) (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g c) :
    DifferentiableAt ℝ (fun x => f x * g x) c ∧
      deriv (fun x => f x * g x) c =
        f c * deriv g c + deriv f c * g c := by
  first
  | exact _root_.deriv_mul_at
  | solve | apply _root_.deriv_mul_at <;> assumption

#print axioms recovered_14

theorem recovered_15 {I : Set ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (hc : c ∈ I) (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g c)
    (hgnz : ∀ x ∈ I, g x ≠ 0) :
    DifferentiableAt ℝ (fun x => f x / g x) c ∧
      deriv (fun x => f x / g x) c =
        (deriv f c * g c - f c * deriv g c) / (g c) ^ 2 := by
  first
  | exact _root_.deriv_div_at
  | solve | apply _root_.deriv_div_at <;> assumption

#print axioms recovered_15

lemma recovered_16 {f g : ℝ → ℝ} {c : ℝ}
    (hgd : DifferentiableAt ℝ g c) (hfd : DifferentiableAt ℝ f (g c)) :
    HasDerivAt (fun x => f (g x)) (deriv f (g c) * deriv g c) c := by
  first
  | exact _root_.hasDerivAt_comp_at
  | solve | apply _root_.hasDerivAt_comp_at <;> assumption

#print axioms recovered_16

theorem recovered_17 {f g : ℝ → ℝ} {c : ℝ}
    (hgd : DifferentiableAt ℝ g c) (hfd : DifferentiableAt ℝ f (g c)) :
    DifferentiableAt ℝ (fun x => f (g x)) c ∧
      deriv (fun x => f (g x)) c = deriv f (g c) * deriv g c := by
  first
  | exact _root_.deriv_comp_at
  | solve | apply _root_.deriv_comp_at <;> assumption

#print axioms recovered_17
end Section01
end Chap04



end Recovery_F_c7f5473262569dc073623414
