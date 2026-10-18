import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_20
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_805e02598a4a94fd3b61201b

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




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
/-  Helper for Lemma 5.20: excluding `⊥` for both summands identifies the finite domain of
`x ↦ f x + g x` with the intersection of the finite domains of `f` and `g`. -/

private theorem recovered_0
    {f g : E → EReal} (hf_ne_bot : ∀ x, f x ≠ ⊥) (hg_ne_bot : ∀ x, g x ≠ ⊥) :
    effective_domain (fun x ↦ f x + g x) = effective_domain f ∩ effective_domain g := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_20.0.effective_domain_add_eq_inter")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_20.0.effective_domain_add_eq_inter") (f := f) (g := g) (hf_ne_bot := hf_ne_bot) (hg_ne_bot := hg_ne_bot)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_20.0.effective_domain_add_eq_inter") <;> assumption

#print axioms recovered_0

private theorem recovered_1
    {f g : E → EReal} (hf_ne_bot : ∀ x, f x ≠ ⊥) (hg_ne_bot : ∀ x, g x ≠ ⊥)
    {x : E} (hx : x ∈ effective_domain (fun z ↦ f z + g z)) :
    (f x + g x).toReal = (f x).toReal + (g x).toReal := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_20.0.toReal_add_eq_of_mem_effective_domain_add")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_20.0.toReal_add_eq_of_mem_effective_domain_add") (f := f) (g := g) (hf_ne_bot := hf_ne_bot) (hg_ne_bot := hg_ne_bot) (x := x) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_20.0.toReal_add_eq_of_mem_effective_domain_add") <;> assumption

#print axioms recovered_1
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-  Lemma 5.20: if `f` is `σ`-strongly convex and the finite-valued restriction
`x ↦ (g x).toReal` is convex on `effective_domain g`, with `g` never equal to `⊥`, then `f + g`
is `σ`-strongly convex. -/

theorem recovered_2
    {f g : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    (hg_ne_bot : ∀ x, g x ≠ ⊥)
    (hg : ConvexOn ℝ (effective_domain g) (fun x ↦ (g x).toReal)) :
    is_strongly_convex_function (fun x ↦ f x + g x) σ := by
  first
  | exact _root_.is_strongly_convex_function_add_of_convexOn_toReal
  | exact _root_.is_strongly_convex_function_add_of_convexOn_toReal (f := f) (g := g) (σ := σ) (hf := hf) (hg_ne_bot := hg_ne_bot) (hg := hg)
  | solve | apply _root_.is_strongly_convex_function_add_of_convexOn_toReal <;> assumption

#print axioms recovered_2

theorem recovered_3
    {f g : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    (hg : is_convex_function g) (hg_ne_bot : ∀ x, g x ≠ ⊥) :
    is_strongly_convex_function (fun x ↦ f x + g x) σ := by
  first
  | exact _root_.is_strongly_convex_function_add_of_is_convex_function
  | exact _root_.is_strongly_convex_function_add_of_is_convex_function (f := f) (g := g) (σ := σ) (hf := hf) (hg := hg) (hg_ne_bot := hg_ne_bot)
  | solve | apply _root_.is_strongly_convex_function_add_of_is_convex_function <;> assumption

#print axioms recovered_3
end



end Recovery_F_805e02598a4a94fd3b61201b
