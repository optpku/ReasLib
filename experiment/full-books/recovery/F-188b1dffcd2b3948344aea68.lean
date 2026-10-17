import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_15
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_188b1dffcd2b3948344aea68







-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/- This item is `source-facing`: it packages the standing assumptions for the finite-sum model
`x ↦ f x + ∑ i, g i x` from the previous item. Domain sampling in the local convex-analysis API
shows that the correct owner abstractions are already present:
- `IsProperExtendedRealFunction` for properness,
- `PosReal` from Chapter 6 for the primitive positive strong-convexity modulus,
- `LowerSemicontinuous` for closedness,
- `StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal)` for strong convexity,
- `is_convex_function` for convexity, and
- `intrinsicInterior ℝ` for the relative-interior qualification.

The new public API should therefore be the assumption package itself. Derived API should stay
small: the qualification reformulation, not a surrogate conjunction or auxiliary wrapper around
different owners. -/

/-  Definition 12.15: Assumption 12.14 for the dual block proximal-gradient model says that
`f : E → (-∞, ∞]` is proper, closed, and `σ`-strongly convex for a positive parameter
`σ : PosReal`; each `gᵢ : E → (-∞, ∞]` is proper, closed, and convex; and the qualification
`ri (dom f) ∩ ⋂ i, ri (dom gᵢ) ≠ ∅` holds. -/


theorem recovered_1
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) :
    (intrinsicInterior ℝ (effective_domain f) ∩
      ⋂ i : Fin p, intrinsicInterior ℝ (effective_domain (g i))).Nonempty ↔
      ∃ xHat,
        xHat ∈ intrinsicInterior ℝ (effective_domain f) ∧
        ∀ i : Fin p, xHat ∈ intrinsicInterior ℝ (effective_domain (g i)) := by
  first
  | exact _root_.qualification_nonempty_iff_exists_mem_intrinsicInterior
  | exact _root_.qualification_nonempty_iff_exists_mem_intrinsicInterior (p := p) (f := f) (g := g)
  | solve | apply _root_.qualification_nonempty_iff_exists_mem_intrinsicInterior <;> assumption

#print axioms recovered_1
namespace IsDualBlockProximalGradientProblem

/-  Assumption 12.14 canonically provides properness of the primal term `f`. -/

instance recovered_2
    {p : ℕ} {f : E → EReal} {g : Fin p → E → EReal} {σ : PosReal}
    (h : IsDualBlockProximalGradientProblem f g σ) :
    IsProperExtendedRealFunction f :=
  h.toIsProperExtendedRealFunction

/-  Assumption 12.14 provides a point lying in `ri (dom f)` and in every block relative interior
`ri (dom gᵢ)`. -/

example : @IsDualBlockProximalGradientProblem.recovered_2 = @_root_.IsDualBlockProximalGradientProblem.instIsProperExtendedRealFunctionOfIsDualBlockProximalGradientProblem := rfl
#print axioms IsDualBlockProximalGradientProblem.recovered_2

theorem recovered_3
    {p : ℕ} {f : E → EReal} {g : Fin p → E → EReal} {σ : PosReal}
    (h : IsDualBlockProximalGradientProblem f g σ) :
    ∃ xHat,
      xHat ∈ intrinsicInterior ℝ (effective_domain f) ∧
      ∀ i : Fin p, xHat ∈ intrinsicInterior ℝ (effective_domain (g i)) := by
  first
  | exact _root_.IsDualBlockProximalGradientProblem.exists_mem_intrinsicInterior
  | exact _root_.IsDualBlockProximalGradientProblem.exists_mem_intrinsicInterior (p := p) (f := f) (g := g) (σ := σ) (h := h)
  | solve | apply _root_.IsDualBlockProximalGradientProblem.exists_mem_intrinsicInterior <;> assumption

#print axioms IsDualBlockProximalGradientProblem.recovered_3
end IsDualBlockProximalGradientProblem

end



end Recovery_F_188b1dffcd2b3948344aea68
