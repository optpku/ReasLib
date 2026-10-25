module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.NNReal.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
public import ReasLib.Analysis.Convex.Function

@[expose] public section

open scoped BigOperators

universe u v

section

variable {E : Type u}

/- Theorem 2.6: the real epigraph of a pointwise supremum is an intersection. -/
#check (realEpigraph_iSup_eq_iInter :
    ∀ {ι : Type v} {f : ι → E → EReal},
    {p : E × ℝ | (⨆ i : ι, f i p.1) ≤ (p.2 : EReal)} =
      ⋂ i : ι, {p : E × ℝ | f i p.1 ≤ (p.2 : EReal)})

end

section

variable {E : Type u} {V : Type v}
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup V] [Module ℝ V]

/- Theorem 2.6: the real epigraph of `f ∘ g` is the affine preimage of the real
epigraph of `f` under the product affine map on `E × ℝ`. -/
#check (realEpigraph_precompose_affineMap_eq_preimage :
    ∀ {f : V → EReal} (g : E →ᵃ[ℝ] V),
    {p : E × ℝ | (f ∘ g) p.1 ≤ (p.2 : EReal)} =
      (g.prodMap (AffineMap.id ℝ ℝ)) ⁻¹' {p : V × ℝ | f p.1 ≤ (p.2 : EReal)})

/- Theorem 2.6, precomposition clause: affine pullback preserves convexity of an
extended-real-valued function. -/
#check (is_convex_function_precompose_affineMap :
    ∀ {f : V → EReal}
    (hf : is_convex_function f) (g : E →ᵃ[ℝ] V),
    is_convex_function (f ∘ g))

/- Theorem 2.6 (1): specialization to affine maps written as `x ↦ A x + b`. -/
#check (is_convex_function_precompose_linearMap_add :
    ∀ {f : V → EReal}
    (hf : is_convex_function f) (A : E →ₗ[ℝ] V) (b : V),
    is_convex_function (fun x ↦ f (A x + b)))

end

section

variable {E : Type u}
variable [AddCommMonoid E] [Module ℝ E]

/- Theorem 2.6 (2): a finite nonnegative weighted sum of convex extended-real-valued
functions is convex, provided each summand never takes the value `⊥`. -/
#check (is_convex_function_finset_nonneg_weighted_sum :
    ∀ {ι : Type v} (s : Finset ι)
    {f : ι → E → EReal} (hf : ∀ i ∈ s, is_convex_function (f i))
    (h_ne_bot : ∀ i ∈ s, ∀ x, f i x ≠ ⊥) (α : ι → NNReal),
    is_convex_function (fun x ↦ ∑ i ∈ s, (((α i : ℝ) : EReal) * f i x)))

/- Theorem 2.6 (2): specialization from a `Finset`-indexed weighted sum to the
`Fintype` sum over `Finset.univ`. -/
#check (is_convex_function_fintype_nonneg_weighted_sum :
    ∀ {ι : Type v} [Fintype ι]
    {f : ι → E → EReal} (hf : ∀ i : ι, is_convex_function (f i))
    (h_ne_bot : ∀ i : ι, ∀ x, f i x ≠ ⊥) (α : ι → NNReal),
    is_convex_function (fun x ↦ ∑ i : ι, (((α i : ℝ) : EReal) * f i x)))

/- Theorem 2.6 (2): the pointwise sum of two convex extended-real-valued functions
is convex when neither summand ever takes the value `⊥`. -/
#check (is_convex_function_pointwise_add :
    ∀ {f g : E → EReal}
    (hf : is_convex_function f) (hg : is_convex_function g)
    (hf_ne_bot : ∀ x, f x ≠ ⊥) (hg_ne_bot : ∀ x, g x ≠ ⊥),
    is_convex_function (f + g))

/- Theorem 2.6, pointwise-supremum clause: the pointwise maximum over the index set
of convex extended-real-valued functions is convex. -/
#check (is_convex_function_iSup :
    ∀ {ι : Type v} {f : ι → E → EReal}
    (hf : ∀ i : ι, is_convex_function (f i)),
    is_convex_function (fun x ↦ ⨆ i : ι, f i x))

end
