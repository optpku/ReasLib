import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_57
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_60bd4490c8f0f6a00902792a




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open scoped Pointwise

section

variable {E : Type u} [NormedAddCommGroup E]

/- Lemma 6.57 is `source-facing` in the Moreau-envelope API. The chapter already owns
`M[μ, f]` and `ω(μ)` in Definition 6.7, and `M[μ, f] = f □ ω(μ)` is already the canonical
`core/canonical` owner-level abstraction. This file should therefore keep only the textbook
scaling identity on that owner surface, rather than introducing a parallel scaled-objective
wrapper or reducing the public statement to a pointwise evaluation. The primitive data are just
`f`, `μ`, and `λ`; the scaled function is derived by the canonical pointwise scalar action on
`E → EReal`. -/

-- Proof sketch: unfold `M[μ, f]` to `f □ ω(μ)`, pull the positive scalar `λ` through the
-- defining infimum, and rewrite the quadratic term by
-- `λ * ((1 / (2 * μ)) ‖x - u‖²) = (1 / (2 * (μ / λ))) ‖x - u‖²`. The resulting objective is
-- exactly the Moreau-envelope owner for the pointwise scaled function `λ • f` with parameter
-- `μ / λ`.
/-  Helper for Lemma 6.57: multiplying an `EReal` infimum by a positive finite scalar can be
done pointwise under the infimum sign. -/

lemma recovered_0 {ι : Sort*} (g : ι → EReal) (lam : PosReal) :
    ((lam : EReal) * (⨅ i, g i)) = ⨅ i, (lam : EReal) * g i := by
  first
  | exact _root_.smul_iInf_eq_iInf_smul_of_posreal
  | exact _root_.smul_iInf_eq_iInf_smul_of_posreal (ι := ι) (g := g) (lam := lam)
  | solve | apply _root_.smul_iInf_eq_iInf_smul_of_posreal <;> assumption

#print axioms recovered_0

lemma recovered_1
    (h1 h2 : E → EReal) (lam : PosReal) :
    (lam : EReal) • (h1 □ h2) = ((lam : EReal) • h1) □ ((lam : EReal) • h2) := by
  first
  | exact _root_.smul_infimal_convolution_eq_infimal_convolution_smul
  | exact _root_.smul_infimal_convolution_eq_infimal_convolution_smul (h1 := h1) (h2 := h2) (lam := lam)
  | solve | apply _root_.smul_infimal_convolution_eq_infimal_convolution_smul <;> assumption

#print axioms recovered_1

lemma recovered_2 (μ lam : PosReal) :
    (lam : EReal) • (ω(μ) : E → EReal) = ω(μ / lam) := by
  first
  | exact _root_.smul_moreau_quadratic_kernel_eq_moreau_quadratic_kernel_div
  | exact _root_.smul_moreau_quadratic_kernel_eq_moreau_quadratic_kernel_div (μ := μ) (lam := lam)
  | solve | apply _root_.smul_moreau_quadratic_kernel_eq_moreau_quadratic_kernel_div <;> assumption

#print axioms recovered_2

theorem recovered_3
    (f : E → EReal) (μ lam : PosReal) :
    (lam : EReal) • M[μ, f] =
      M[μ / lam, (lam : EReal) • f] := by
  first
  | exact _root_.smul_moreau_envelope_eq_moreau_envelope_scaled_function
  | exact _root_.smul_moreau_envelope_eq_moreau_envelope_scaled_function (f := f) (μ := μ) (lam := lam)
  | solve | apply _root_.smul_moreau_envelope_eq_moreau_envelope_scaled_function <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_60bd4490c8f0f6a00902792a
