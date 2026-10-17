import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_5
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c85b5d9f4ab521e7d9b816b3

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name





-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

section

variable {ι : Type*} [Fintype ι]

local notation "E" => PiLp 2 (fun _ : ι ↦ ℝ)

/-
Definition 6.5 is `source-facing` in the thresholding domain. Domain sampling against the scalar
owner `𝒯[·]` from Definition 6.2, the vector owner `T_[·]` from Definition 6.3, mathlib's scalar
interval projection owner `Set.projIcc`, and the coordinatewise `WithLp.map` lift shows that the
primitive data here are a nonnegative lower threshold and an extended nonnegative upper bound. As
in Definition 6.3, the public owner should live on the canonical `PiLp 2` finite product, while
the scalar clipping is derived from the canonical interval projection owner and the constant-
threshold unclipped specialization should bridge directly to `T_[·]`.
-/

/-  Definition 6.5: for a lower-threshold family `ω : ι → NNReal` and an upper-bound family
`α : ι → ENNReal`, the two-sided soft-thresholding operator acts coordinatewise on the canonical
`L²` product `PiLp 2 (fun _ : ι ↦ ℝ)`; its value at `i` is the truncated magnitude obtained from
`|x i|`, lower threshold `ω i`, and upper bound `α i`, multiplied by `Real.sign (x i)`.
Specializing to `EuclideanSpace ℝ ι`, and then to `ι = Fin n`, recovers the textbook operator on
`ℝ^n`, with `α i = ∞` allowed. -/

def recovered_0 (ω : ι → NNReal) (α : ι → ENNReal) : E → E :=
  WithLp.map 2 <|
    Pi.map fun i ↦
      fun t ↦
        (if hα : α i = ⊤ then
           |𝒯[(ω i : ℝ)] t|
         else
           Set.projIcc 0 (α i).toReal (by positivity) |𝒯[(ω i : ℝ)] t|) * Real.sign t



example : @recovered_0 = @_root_.twoSidedSoftThreshold := rfl
#print axioms recovered_0
open scoped SoftThreshold TwoSidedSoftThreshold

section

omit [Fintype ι]

/-  Helper for Definition 6.5: the `SignType.sign` coercion agrees with `Real.sign` on `ℝ`. -/

private theorem recovered_1 (t : ℝ) :
    (((SignType.sign t : SignType) : ℝ)) = Real.sign t := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_5.0.signType_sign_coe_eq_real_sign")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_5.0.signType_sign_coe_eq_real_sign") (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_5.0.signType_sign_coe_eq_real_sign") <;> assumption

#print axioms recovered_1

private theorem recovered_2
    (μ : NNReal) (t : ℝ) :
    |𝒯[(μ : ℝ)] t| = max (|t| - (μ : ℝ)) 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_5.0.abs_soft_thresholding_eq_posPart_sub")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_5.0.abs_soft_thresholding_eq_posPart_sub") (μ := μ) (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_5.0.abs_soft_thresholding_eq_posPart_sub") <;> assumption

#print axioms recovered_2

private theorem recovered_3
    (μ : NNReal) (t : ℝ) :
    |𝒯[(μ : ℝ)] t| * Real.sign t = 𝒯[(μ : ℝ)] t := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_5.0.abs_soft_thresholding_mul_real_sign_eq_soft_threshold")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_5.0.abs_soft_thresholding_mul_real_sign_eq_soft_threshold") (μ := μ) (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_5.0.abs_soft_thresholding_mul_real_sign_eq_soft_threshold") <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4
    (ω : ι → NNReal) (α : ι → ENNReal) (x : E) (i : ι) :
    𝓢[ω, α] x i =
      (if hα : α i = ⊤ then
         |𝒯[(ω i : ℝ)] (x i)|
       else
         Set.projIcc 0 (α i).toReal (by positivity) |𝒯[(ω i : ℝ)] (x i)|) *
        Real.sign (x i) := by
  first
  | exact _root_.twoSidedSoftThreshold_apply
  | exact _root_.twoSidedSoftThreshold_apply (ω := ω) (α := α) (x := x) (i := i)
  | solve | apply _root_.twoSidedSoftThreshold_apply <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5
    (ω : ι → NNReal) (x : E) :
    (fun i ↦ 𝓢[ω, fun _ ↦ (⊤ : ENNReal)] x i) =
      fun i ↦ 𝒯[(ω i : ℝ)] (x i) := by
  first
  | exact _root_.twoSidedSoftThreshold_top
  | exact _root_.twoSidedSoftThreshold_top (ω := ω) (x := x)
  | solve | apply _root_.twoSidedSoftThreshold_top <;> assumption

#print axioms recovered_5
end

section

omit [Fintype ι]

-- Proof sketch: extensionality in the coordinate `i`; combine
-- `twoSidedSoftThreshold_top` with the upstream owner evaluation formula
-- `softThreshold_apply`.
/-  The unclipped constant-threshold specialization of Definition 6.5 is exactly the vector
soft-thresholding owner `T_[·]` from Definition 6.3. -/

@[simp] theorem recovered_6
    (ω : NNReal) :
    𝓢[(fun _ : ι ↦ ω), fun _ ↦ (⊤ : ENNReal)] = T_[(ω : ℝ)] := by
  first
  | exact _root_.twoSidedSoftThreshold_top_const
  | exact _root_.twoSidedSoftThreshold_top_const (ω := ω)
  | solve | apply _root_.twoSidedSoftThreshold_top_const <;> assumption

#print axioms recovered_6
end

end


end


end Recovery_F_c85b5d9f4ab521e7d9b816b3
