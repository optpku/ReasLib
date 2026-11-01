import ReasLib.Optimization.Algorithms.ProximalGradient.Dual
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_2
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import Batteries.Tactic.Alias

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open scoped Gradient

universe u v

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Helper for Lemma 12.5: the gradient of the shifted pullback
`z ↦ ((f∗) (A.adjoint z + b)).toReal` is the pushforward by `A` of the ambient conjugate
gradient evaluated at `A.adjoint v + b`. -/
lemma shiftedGradientConjugatePullback_eq
    (σ : PosReal) (f : E → EReal) (A : E →ₗ[ℝ] V) (b : E)
    (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal))
    (v : V) :
    ∇ (fun z : V ↦ (((f∗) (A.adjoint z + b)).toReal)) v =
      A (∇ (fun x : E ↦ (((f∗) x).toReal)) (A.adjoint v + b)) := by
  exact DualProximalGradient.gradient_shiftedConjugate σ f A b hf_proper hf_closed hf_strong v

/-- Helper for Lemma 12.5: the proximal mapping of `z ↦ (g∗) (-z)` is the negated image of the
proximal mapping of the scaled conjugate `((1 / L) • (g∗))`. -/
lemma proxNegatedConjugate_eq_negImageScaledConjugateProx
    (g : V → EReal) (hg_proper : IsProperExtendedRealFunction g)
    (hg_convex : is_convex_function g) (L : PosReal) (w : V) :
    prox[((((1 / L : PosReal) : EReal) • fun z : V ↦ (g∗) (-z)))] w =
      (fun u ↦ -u) '' prox[((((1 / L : PosReal) : EReal) • (g∗)))] (-w) := by
  simpa only [PosReal.coe_div, PosReal.coe_one] using
    DualProximalGradient.prox_negConjugate g hg_proper hg_convex L w

/-- Helper for Lemma 12.5: the negated scaled-conjugate proximal point is equivalent to the
Chapter 12 primal `y`-step owner. -/
lemma negScaledConjugateProx_mem_iff_memDualPrimalYStep
    (g : V → EReal) (A : E →ₗ[ℝ] V) (x : E) (v yNext : V) (L : PosReal)
    (hg_proper : IsProperExtendedRealFunction g) (hg_closed : LowerSemicontinuous g)
    (hg_convex : is_convex_function g) :
    yNext ∈ (fun u ↦ -u) '' prox[((((1 / L : PosReal) : EReal) • (g∗)))] ((1 / L : ℝ) • A x - v) ↔
      yNext ∈ dual_proximal_gradient_primal_y_step g A x v L := by
  rw [mem_dual_proximal_gradient_primal_y_step_iff]
  simpa only [PosReal.coe_div, PosReal.coe_one] using
    DualProximalGradient.mem_negConjugateProx_iff g A x v yNext L hg_proper hg_closed hg_convex

/-- Lemma 12.5: the shifted dual proximal-gradient step for
`F(y) = f∗(A.adjoint y + b)` and `G(y) = g∗(-y)` is equivalent to the primal-representation
`y`-step at the canonical point `xTilde = ∇ (fun x ↦ (((f∗) x).toReal)) (A.adjoint v + b)`,
which is the source argmax point for `x ↦ ⟪x, A.adjoint v + b⟫ - f x`. -/
theorem DualProximalGradient.mem_primalYStep_iff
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
  exact DualProximalGradient.mem_shiftedDualStep_iff
    σ f g A b hf_proper hf_closed hf_strong hg_proper hg_closed hg_convex y v L

alias dual_based_proximal_gradient_dual_step_iff_mem_dual_proximal_gradient_primal_y_step := DualProximalGradient.mem_primalYStep_iff

end
