import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16
import ReasLib.Analysis.Convex.EffectiveDomain
import ReasLib.Analysis.Convex.StrongConvexity

-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u}

/- Lemma 5.20 is `source-facing` for the Chapter 5 owner
`is_strongly_convex_function`. The perturbation hypothesis should reuse the Chapter 2 convexity
owner `is_convex_function`; the explicit source codomain condition `g : E → (-∞, ∞]` remains a
separate hypothesis `hg_ne_bot` because the ambient codomain is still `EReal`. The lower-level
`ConvexOn` formulation of `x ↦ (g x).toReal` on `effective_domain g` is a `bridge/view`
companion, not the main public entry. -/

-- Proof sketch: use `hf.ne_bot` together with `hg_ne_bot` to rule out `-∞` for `f + g`, read
-- convexity of `effective_domain g` from the set component of `hg`, combine it with
-- `hf.convex_effective_domain` to control the domain of `f + g`, and then add the strong-convex
-- Jensen inequality for `f` to the convex Jensen inequality for the real-valued restriction of
-- `g`, coercing back to `EReal`.
-- Bridge companion for Lemma 5.20: the perturbation term may be supplied through convexity of
-- the finite-valued restriction `x ↦ (g x).toReal` on `effective_domain g`, together with the
-- explicit hypothesis that `g` never takes the value `-∞`.
/- Lemma 5.20: domain companion. For two functions avoiding bottom, the effective domain of
their sum is the intersection of their effective domains. -/
#check (_root_.effective_domain_add_eq_inter :
    ∀ {f g : E → EReal} (hf_ne_bot : ∀ x, f x ≠ ⊥) (hg_ne_bot : ∀ x, g x ≠ ⊥),
    effective_domain (fun x ↦ f x + g x) = effective_domain f ∩ effective_domain g)

/- Lemma 5.20: domain computation companion. On the effective domain of the sum, `toReal`
splits the sum of two functions avoiding bottom. -/
#check (_root_.toReal_add_eq_of_mem_effective_domain_add :
    ∀ {f g : E → EReal} (hf_ne_bot : ∀ x, f x ≠ ⊥) (hg_ne_bot : ∀ x, g x ≠ ⊥)
    {x : E} (hx : x ∈ effective_domain (fun z ↦ f z + g z)),
    (f x + g x).toReal = (f x).toReal + (g x).toReal)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Lemma 5.20: restriction companion. A perturbation whose real-valued restriction is convex
on its effective domain preserves the strong-convexity modulus when it avoids bottom. -/
#check (_root_.is_strongly_convex_function_add_of_convexOn_toReal :
    ∀ {f g : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    (hg_ne_bot : ∀ x, g x ≠ ⊥)
    (hg : ConvexOn ℝ (effective_domain g) (fun x ↦ (g x).toReal)),
    is_strongly_convex_function (fun x ↦ f x + g x) σ)

/- Lemma 5.20: adding a convex extended-real-valued function that avoids bottom preserves
the strong-convexity modulus. -/
#check (_root_.is_strongly_convex_function_add_of_is_convex_function :
    ∀ {f g : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    (hg : is_convex_function g) (hg_ne_bot : ∀ x, g x ≠ ⊥),
    is_strongly_convex_function (fun x ↦ f x + g x) σ)

end
