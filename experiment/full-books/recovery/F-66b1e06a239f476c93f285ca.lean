import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_66b1e06a239f476c93f285ca








-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators

universe u v

section

variable {E : Type u}

/-  Helper for Theorem 2.6: the real epigraph of a pointwise supremum is an intersection. -/

lemma recovered_0 {ι : Type v} {f : ι → E → EReal} :
    {p : E × ℝ | (⨆ i : ι, f i p.1) ≤ (p.2 : EReal)} =
      ⋂ i : ι, {p : E × ℝ | f i p.1 ≤ (p.2 : EReal)} := by
  first
  | exact _root_.realEpigraph_iSup_eq_iInter
  | exact _root_.realEpigraph_iSup_eq_iInter (ι := ι) (f := f)
  | solve | apply _root_.realEpigraph_iSup_eq_iInter <;> assumption

#print axioms recovered_0
end

section

variable {E : Type u} {V : Type v}
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup V] [Module ℝ V]

/-  Helper for Theorem 2.6: the real epigraph of `f ∘ g` is the affine preimage of the real
epigraph of `f` under the product affine map on `E × ℝ`. -/

lemma recovered_1 {f : V → EReal} (g : E →ᵃ[ℝ] V) :
    {p : E × ℝ | (f ∘ g) p.1 ≤ (p.2 : EReal)} =
      (g.prodMap (AffineMap.id ℝ ℝ)) ⁻¹' {p : V × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  first
  | exact _root_.realEpigraph_precompose_affineMap_eq_preimage
  | exact _root_.realEpigraph_precompose_affineMap_eq_preimage (f := f) (g := g)
  | solve | apply _root_.realEpigraph_precompose_affineMap_eq_preimage <;> assumption

#print axioms recovered_1

theorem recovered_2 {f : V → EReal}
    (hf : is_convex_function f) (g : E →ᵃ[ℝ] V) :
    is_convex_function (f ∘ g) := by
  first
  | exact _root_.is_convex_function_precompose_affineMap
  | exact _root_.is_convex_function_precompose_affineMap (f := f) (hf := hf) (g := g)
  | solve | apply _root_.is_convex_function_precompose_affineMap <;> assumption

#print axioms recovered_2

theorem recovered_3 {f : V → EReal}
    (hf : is_convex_function f) (A : E →ₗ[ℝ] V) (b : V) :
    is_convex_function (fun x ↦ f (A x + b)) := by
  first
  | exact _root_.is_convex_function_precompose_linearMap_add
  | exact _root_.is_convex_function_precompose_linearMap_add (f := f) (hf := hf) (A := A) (b := b)
  | solve | apply _root_.is_convex_function_precompose_linearMap_add <;> assumption

#print axioms recovered_3
end

section

variable {E : Type u}
variable [AddCommMonoid E] [Module ℝ E]

-- Proof sketch: combine the epigraph inequalities for each `f i` using the nonnegativity of the
-- coefficients; equivalently, build the result by iterating the two basic closure operations of
-- nonnegative scalar multiplication and addition.
/-
LeanSearch/local API note: `ConvexOn.add` and `ConvexOn.map_sum_le` confirm that the intended
owner remains the finite weighted-sum closure statement; the needed repair is the chapter-level
codomain restriction to `(-∞, ∞]`, expressed here by explicit no-`⊥` hypotheses.
-/
/-  Theorem 2.6 (2): a finite nonnegative weighted sum of convex extended-real-valued functions is
convex, provided each summand never takes the value `⊥`. -/

theorem recovered_4 {ι : Type v} (s : Finset ι)
    {f : ι → E → EReal} (hf : ∀ i ∈ s, is_convex_function (f i))
    (h_ne_bot : ∀ i ∈ s, ∀ x, f i x ≠ ⊥) (α : ι → NNReal) :
    is_convex_function (fun x ↦ ∑ i ∈ s, (((α i : ℝ) : EReal) * f i x)) := by
  first
  | exact _root_.is_convex_function_finset_nonneg_weighted_sum
  | exact _root_.is_convex_function_finset_nonneg_weighted_sum (ι := ι) (s := s) (f := f) (hf := hf) (h_ne_bot := h_ne_bot) (α := α)
  | solve | apply _root_.is_convex_function_finset_nonneg_weighted_sum <;> assumption

#print axioms recovered_4

theorem recovered_5 {ι : Type v} [Fintype ι]
    {f : ι → E → EReal} (hf : ∀ i : ι, is_convex_function (f i))
    (h_ne_bot : ∀ i : ι, ∀ x, f i x ≠ ⊥) (α : ι → NNReal) :
    is_convex_function (fun x ↦ ∑ i : ι, (((α i : ℝ) : EReal) * f i x)) := by
  first
  | exact _root_.is_convex_function_fintype_nonneg_weighted_sum
  | exact _root_.is_convex_function_fintype_nonneg_weighted_sum (ι := ι) (f := f) (hf := hf) (h_ne_bot := h_ne_bot) (α := α)
  | solve | apply _root_.is_convex_function_fintype_nonneg_weighted_sum <;> assumption

#print axioms recovered_5

theorem recovered_6 {f g : E → EReal}
    (hf : is_convex_function f) (hg : is_convex_function g)
    (hf_ne_bot : ∀ x, f x ≠ ⊥) (hg_ne_bot : ∀ x, g x ≠ ⊥) :
    is_convex_function (f + g) := by
  first
  | exact _root_.is_convex_function_pointwise_add
  | exact _root_.is_convex_function_pointwise_add (f := f) (g := g) (hf := hf) (hg := hg) (hf_ne_bot := hf_ne_bot) (hg_ne_bot := hg_ne_bot)
  | solve | apply _root_.is_convex_function_pointwise_add <;> assumption

#print axioms recovered_6

theorem recovered_7 {ι : Type v} {f : ι → E → EReal}
    (hf : ∀ i : ι, is_convex_function (f i)) :
    is_convex_function (fun x ↦ ⨆ i : ι, f i x) := by
  first
  | exact _root_.is_convex_function_iSup
  | exact _root_.is_convex_function_iSup (ι := ι) (f := f) (hf := hf)
  | solve | apply _root_.is_convex_function_iSup <;> assumption

#print axioms recovered_7
end



end Recovery_F_66b1e06a239f476c93f285ca
