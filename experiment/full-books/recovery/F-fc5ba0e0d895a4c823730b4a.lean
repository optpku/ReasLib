import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Proposition_14_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_fc5ba0e0d895a4c823730b4a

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

open Filter
open scoped Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Domain sampling for Proposition 14.3:
- `subdifferential` is the Chapter 3 `core/canonical` owner for the subgradient set `∂ h(x)`;
- `strongDualSubdifferential` is the topologized `bridge/view` needed only for the convergence of
  the sequence `a : ℕ → StrongDual ℝ E`;
- `is_subgradient_at_iff_forall_mem_effective_domain` is the primitive pointwise inequality API.

This proposition is `source-facing`: it says the graph of the subdifferential is sequentially
closed under strong-dual/space convergence. The public theorem surface should therefore use the
strong-dual bridge notation `∂ₛ h(x)` rather than the long raw owner name
`strongDualSubdifferential`, while the algebraic owner remains `∂ h(x)`. The textbook properness
and convexity hypotheses are redundant here: once `aₖ ∈ ∂ₛ h(bₖ)` is given,
lower semicontinuity is the only active assumption for passing to the limit. -/

recall subdifferential
recall strongDualSubdifferential

-- Proof sketch: fix any `z : E`. From `a k ∈ ∂ₛ h(b k)` we have
-- `h z ≥ h (b k) + a k (z - b k)` for every `k`. The map `(g, x) ↦ g x` is continuous on
-- `StrongDual ℝ E × E`, so `a k (z - b k) → aBar (z - bBar)`. Lower semicontinuity gives
-- `h bBar ≤ liminf h (b k)`, hence passing to the limit yields
-- `h z ≥ h bBar + aBar (z - bBar)` for all `z`, which is exactly `aBar ∈ ∂ₛ h(bBar)`.
/-  Helper for Proposition 14.3: lower semicontinuity bounds the value at the limit point by the
`liminf` along any convergent sequence. -/

private lemma recovered_0
    (h : E → EReal) (hclosed : LowerSemicontinuous h) {b : ℕ → E} {bBar : E}
    (hb : Tendsto b atTop (𝓝 bBar)) :
    h bBar ≤ Filter.liminf (fun k ↦ h (b k)) atTop := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Proposition_14_3.0.lowerSemicontinuous_value_le_liminf_along_sequence")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Proposition_14_3.0.lowerSemicontinuous_value_le_liminf_along_sequence") (h := h) (hclosed := hclosed) (b := b) (bBar := bBar) (hb := hb)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Proposition_14_3.0.lowerSemicontinuous_value_le_liminf_along_sequence") <;> assumption

#print axioms recovered_0

lemma recovered_1
    (a : ℕ → StrongDual ℝ E) (b : ℕ → E) {aBar : StrongDual ℝ E} {bBar z : E}
    (ha : Tendsto a atTop (𝓝 aBar)) (hb : Tendsto b atTop (𝓝 bBar)) :
    Tendsto (fun k ↦ (((a k) (z - b k) : ℝ) : EReal)) atTop
      (𝓝 (((aBar (z - bBar) : ℝ) : EReal))) := by
  first
  | exact _root_.tendsto_subgradient_pairing_ereal
  | exact _root_.tendsto_subgradient_pairing_ereal (a := a) (b := b) (aBar := aBar) (bBar := bBar) (z := z) (ha := ha) (hb := hb)
  | solve | apply _root_.tendsto_subgradient_pairing_ereal <;> assumption

#print axioms recovered_1

lemma recovered_2
    (h : E → EReal) {x z : E} {g : StrongDual ℝ E}
    (hg : g ∈ ∂ₛ h(x)) (hz : z ∈ effective_domain h) :
    h x + (((g (z - x) : ℝ) : EReal)) ≤ h z := by
  first
  | exact _root_.pointwise_subgradient_bound_on_effective_domain
  | exact _root_.pointwise_subgradient_bound_on_effective_domain (h := h) (x := x) (z := z) (g := g) (hg := hg) (hz := hz)
  | solve | apply _root_.pointwise_subgradient_bound_on_effective_domain <;> assumption

#print axioms recovered_2

private lemma recovered_3
    {u : ℕ → EReal} {c : EReal} (huc : ∀ᶠ k in atTop, u k ≤ c) :
    Filter.liminf u atTop ≤ c := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Proposition_14_3.0.liminf_le_constant_of_eventually_le_ereal")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Proposition_14_3.0.liminf_le_constant_of_eventually_le_ereal") (u := u) (c := c) (huc := huc)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Proposition_14_3.0.liminf_le_constant_of_eventually_le_ereal") <;> assumption

#print axioms recovered_3

lemma recovered_4
    (h : E → EReal) (hclosed : LowerSemicontinuous h) (a : ℕ → StrongDual ℝ E) (b : ℕ → E)
    {aBar : StrongDual ℝ E} {bBar z : E}
    (ha : Tendsto a atTop (𝓝 aBar))
    (hb : Tendsto b atTop (𝓝 bBar)) :
    h bBar + (((aBar (z - bBar) : ℝ) : EReal)) ≤
      Filter.liminf (fun k ↦ h (b k) + (((a k) (z - b k) : ℝ) : EReal)) atTop := by
  first
  | exact _root_.limit_support_liminf_lower_bound
  | exact _root_.limit_support_liminf_lower_bound (h := h) (hclosed := hclosed) (a := a) (b := b) (aBar := aBar) (bBar := bBar) (z := z) (ha := ha) (hb := hb)
  | solve | apply _root_.limit_support_liminf_lower_bound <;> assumption

#print axioms recovered_4

lemma recovered_5
    (h : E → EReal) (hclosed : LowerSemicontinuous h) (a : ℕ → StrongDual ℝ E) (b : ℕ → E)
    {aBar : StrongDual ℝ E} {bBar z : E}
    (hsub : ∀ k : ℕ, a k ∈ ∂ₛ h(b k))
    (ha : Tendsto a atTop (𝓝 aBar))
    (hb : Tendsto b atTop (𝓝 bBar))
    (hz : z ∈ effective_domain h) :
    h bBar + (((aBar (z - bBar) : ℝ) : EReal)) ≤ h z := by
  first
  | exact _root_.limit_subgradient_inequality_on_effective_domain
  | exact _root_.limit_subgradient_inequality_on_effective_domain (h := h) (hclosed := hclosed) (a := a) (b := b) (aBar := aBar) (bBar := bBar) (z := z) (hsub := hsub) (ha := ha) (hb := hb) (hz := hz)
  | solve | apply _root_.limit_subgradient_inequality_on_effective_domain <;> assumption

#print axioms recovered_5

lemma recovered_6
    (h : E → EReal) (hclosed : LowerSemicontinuous h) (a : ℕ → StrongDual ℝ E) (b : ℕ → E)
    {aBar : StrongDual ℝ E} {bBar : E}
    (hsub : ∀ k : ℕ, a k ∈ ∂ₛ h(b k))
    (ha : Tendsto a atTop (𝓝 aBar))
    (hb : Tendsto b atTop (𝓝 bBar)) :
    bBar ∈ effective_domain h := by
  first
  | exact _root_.limit_basepoint_mem_effective_domain
  | exact _root_.limit_basepoint_mem_effective_domain (h := h) (hclosed := hclosed) (a := a) (b := b) (aBar := aBar) (bBar := bBar) (hsub := hsub) (ha := ha) (hb := hb)
  | solve | apply _root_.limit_basepoint_mem_effective_domain <;> assumption

#print axioms recovered_6

theorem recovered_7
    (h : E → EReal) (hclosed : LowerSemicontinuous h) (a : ℕ → StrongDual ℝ E) (b : ℕ → E)
    {aBar : StrongDual ℝ E} {bBar : E}
    (hsub : ∀ k : ℕ, a k ∈ ∂ₛ h(b k))
    (ha : Tendsto a atTop (𝓝 aBar))
    (hb : Tendsto b atTop (𝓝 bBar)) :
    aBar ∈ ∂ₛ h(bBar) := by
  first
  | exact _root_.mem_strongDualSubdifferential_of_tendsto_subgradient_sequences
  | exact _root_.mem_strongDualSubdifferential_of_tendsto_subgradient_sequences (h := h) (hclosed := hclosed) (a := a) (b := b) (aBar := aBar) (bBar := bBar) (hsub := hsub) (ha := ha) (hb := hb)
  | solve | apply _root_.mem_strongDualSubdifferential_of_tendsto_subgradient_sequences <;> assumption

#print axioms recovered_7
end



end Recovery_F_fc5ba0e0d895a4c823730b4a
