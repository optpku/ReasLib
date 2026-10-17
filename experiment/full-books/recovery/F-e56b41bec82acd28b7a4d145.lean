import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_1_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e56b41bec82acd28b7a4d145





-- Declarations for this item will be appended below by the statement pipeline.

universe u v

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/- Definition 12.1.1 is `source-facing`: it packages the standing assumptions for the Chapter 12
dual-based proximal-gradient model `min_x {f x + g (A x)}`. Domain sampling in the surrounding
project fixes the owner abstractions already in play:
- `PosReal` from Chapter 6 for the primitive positive strong-convexity modulus,
- `IsProperExtendedRealFunction` from Chapter 2 for extended-real properness,
- `StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal)` from Chapter 5 for strong
  convexity once the positive modulus is viewed in `ℝ`,
- `is_convex_function` from Chapter 2 for convexity, and
- `intrinsicInterior ℝ` for the relative-interior qualification.

Primitive data are therefore exactly the assumptions on `f`, `g`, and the qualification.
Derived API should stay small: the existential reformulation of the qualification, not an
auxiliary conjunction package or projection wrappers around fields that are already primitive. -/

-- Proof sketch: unpack the nonempty intersection as a point `x̂` lying in
-- `intrinsicInterior ℝ (effective_domain f)` whose image under `A` lies in
-- `intrinsicInterior ℝ (effective_domain g)`, and take `ẑ = A x̂`. The reverse direction rewrites
-- the image condition `A x̂ = ẑ` as membership in the preimage.
/-  The relative-interior qualification for the linear map `A` is equivalent to the source wording
that there exist `x̂ ∈ ri(dom f)` and `ẑ ∈ ri(dom g)` with `A x̂ = ẑ`. -/

theorem recovered_0
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) :
    (intrinsicInterior ℝ (effective_domain f) ∩
      A ⁻¹' intrinsicInterior ℝ (effective_domain g)).Nonempty ↔
      ∃ xHat ∈ intrinsicInterior ℝ (effective_domain f),
        ∃ zHat ∈ intrinsicInterior ℝ (effective_domain g), A xHat = zHat := by
  first
  | exact _root_.qualification_nonempty_iff_exists_ri_map_eq
  | exact _root_.qualification_nonempty_iff_exists_ri_map_eq (f := f) (g := g) (A := A)
  | solve | apply _root_.qualification_nonempty_iff_exists_ri_map_eq <;> assumption

#print axioms recovered_0

namespace IsDualBasedProximalGradientProblem

/-  Assumption 12.1 packages primal strong convexity together with the relative-interior
qualification used throughout the Chapter 12 duality arguments. -/

theorem recovered_2
    {f : E → EReal} {g : V → EReal} {A : E →ₗ[ℝ] V} {σ : PosReal}
    (h : IsDualBasedProximalGradientProblem f g A σ) :
    StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal) ∧
      (intrinsicInterior ℝ (effective_domain f) ∩
        A ⁻¹' intrinsicInterior ℝ (effective_domain g)).Nonempty := by
  first
  | exact _root_.IsDualBasedProximalGradientProblem.strongConvexOn_and_qualification
  | exact _root_.IsDualBasedProximalGradientProblem.strongConvexOn_and_qualification (f := f) (g := g) (A := A) (σ := σ) (h := h)
  | solve | apply _root_.IsDualBasedProximalGradientProblem.strongConvexOn_and_qualification <;> assumption

#print axioms IsDualBasedProximalGradientProblem.recovered_2

theorem recovered_3
    {f : E → EReal} {g : V → EReal} {A : E →ₗ[ℝ] V} {σ : PosReal}
    (h : IsDualBasedProximalGradientProblem f g A σ) :
    ∃ xHat ∈ intrinsicInterior ℝ (effective_domain f),
      ∃ zHat ∈ intrinsicInterior ℝ (effective_domain g), A xHat = zHat := by
  first
  | exact _root_.IsDualBasedProximalGradientProblem.exists_mem_intrinsicInterior_map_eq
  | exact _root_.IsDualBasedProximalGradientProblem.exists_mem_intrinsicInterior_map_eq (f := f) (g := g) (A := A) (σ := σ) (h := h)
  | solve | apply _root_.IsDualBasedProximalGradientProblem.exists_mem_intrinsicInterior_map_eq <;> assumption

#print axioms IsDualBasedProximalGradientProblem.recovered_3
end IsDualBasedProximalGradientProblem

end



end Recovery_F_e56b41bec82acd28b7a4d145
