import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_10
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3339ccd2fc1ae59be8f68e82

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




-- Declarations for this item will be appended below by the statement pipeline.

open scoped Topology

-- Semantic recall note: the source-facing statement is continuity of `f` on `effective_domain f`,
-- and the chapter owner `IsProperExtendedRealFunction` packages the source properness assumptions:
-- global exclusion of `⊥` together with nonempty `effective_domain f`. The finite-valued `toReal`
-- bridge only needs the local no-`⊥` hypothesis on `effective_domain f`.

-- Proof sketch: the convexity hypothesis makes the effective domain an interval in `ℝ`, hence its
-- interior is again an interval where the finite-valued restriction of `f` is a real-valued convex
-- function and therefore continuous. At an endpoint of the effective domain, use the one-sided
-- monotonicity of secant slopes for convex functions to show that the one-sided limit exists, then
-- combine this with lower semicontinuity to identify that limit with the endpoint value.
/-  Helper for Theorem 2.10: a point of a convex subset of `ℝ` that is not interior must be an
order endpoint of that set. -/

private lemma recovered_0
    {s : Set ℝ} (hs : Convex ℝ s) {x : ℝ} (_hx : x ∈ s) (hx_int : x ∉ interior s) :
    (∀ y ∈ s, x ≤ y) ∨ (∀ y ∈ s, y ≤ x) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_10.0.endpointOrder_of_mem_convex_not_mem_interior")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_10.0.endpointOrder_of_mem_convex_not_mem_interior") (s := s) (hs := hs) (x := x) (_hx := _hx) (hx_int := hx_int)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_10.0.endpointOrder_of_mem_convex_not_mem_interior") <;> assumption

#print axioms recovered_0

private lemma recovered_1
    {f : ℝ → EReal} (h_closed : LowerSemicontinuous f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) {a : ℝ}
    (ha : a ∈ effective_domain f) :
    LowerSemicontinuousWithinAt (fun x ↦ (f x).toReal) (effective_domain f) a := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_10.0.lowerSemicontinuousWithinAt_toReal_effectiveDomain")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_10.0.lowerSemicontinuousWithinAt_toReal_effectiveDomain") (f := f) (h_closed := h_closed) (h_ne_bot := h_ne_bot) (a := a) (ha := ha)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_10.0.lowerSemicontinuousWithinAt_toReal_effectiveDomain") <;> assumption

#print axioms recovered_1

private lemma recovered_2
    {f : ℝ → EReal} (h_closed : LowerSemicontinuous f) (h_convex : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) {a : ℝ} (ha : a ∈ effective_domain f)
    (hleft : ∀ y ∈ effective_domain f, a ≤ y) :
    ContinuousWithinAt (fun x ↦ (f x).toReal) (effective_domain f) a := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_10.0.continuousWithinAt_toReal_of_leftEndpoint")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_10.0.continuousWithinAt_toReal_of_leftEndpoint") (f := f) (h_closed := h_closed) (h_convex := h_convex) (h_ne_bot := h_ne_bot) (a := a) (ha := ha) (hleft := hleft)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_10.0.continuousWithinAt_toReal_of_leftEndpoint") <;> assumption

#print axioms recovered_2

private lemma recovered_3
    {f : ℝ → EReal} (h_closed : LowerSemicontinuous f) (h_convex : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) {a : ℝ} (ha : a ∈ effective_domain f)
    (hright : ∀ y ∈ effective_domain f, y ≤ a) :
    ContinuousWithinAt (fun x ↦ (f x).toReal) (effective_domain f) a := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_10.0.continuousWithinAt_toReal_of_rightEndpoint")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_10.0.continuousWithinAt_toReal_of_rightEndpoint") (f := f) (h_closed := h_closed) (h_convex := h_convex) (h_ne_bot := h_ne_bot) (a := a) (ha := ha) (hright := hright)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_10.0.continuousWithinAt_toReal_of_rightEndpoint") <;> assumption

#print axioms recovered_3

private theorem recovered_4
    {f : ℝ → EReal} (h_closed : LowerSemicontinuous f) (h_convex : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) :
    ContinuousOn (fun x ↦ (f x).toReal) (effective_domain f) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_10.0.continuousOnToRealEffectiveDomainCore")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_10.0.continuousOnToRealEffectiveDomainCore") (f := f) (h_closed := h_closed) (h_convex := h_convex) (h_ne_bot := h_ne_bot)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_10.0.continuousOnToRealEffectiveDomainCore") <;> assumption

#print axioms recovered_4

theorem recovered_5
    {f : ℝ → EReal} (hproper : IsProperExtendedRealFunction f) (h_closed : LowerSemicontinuous f)
    (h_convex : is_convex_function f) :
    ContinuousOn f (effective_domain f) := by
  first
  | exact _root_.continuousOn_effective_domain_of_lowerSemicontinuous_convex_univariate
  | exact _root_.continuousOn_effective_domain_of_lowerSemicontinuous_convex_univariate (f := f) (hproper := hproper) (h_closed := h_closed) (h_convex := h_convex)
  | solve | apply _root_.continuousOn_effective_domain_of_lowerSemicontinuous_convex_univariate <;> assumption

#print axioms recovered_5

theorem recovered_6
    {f : ℝ → EReal} (h_closed : LowerSemicontinuous f) (h_convex : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) :
    ContinuousOn (fun x ↦ (f x).toReal) (effective_domain f) := by
  first
  | exact _root_.continuousOn_toReal_effective_domain
  | exact _root_.continuousOn_toReal_effective_domain (f := f) (h_closed := h_closed) (h_convex := h_convex) (h_ne_bot := h_ne_bot)
  | solve | apply _root_.continuousOn_toReal_effective_domain <;> assumption

#print axioms recovered_6

theorem recovered_7
    {f : ℝ → EReal} [IsProperExtendedRealFunction f] (h_closed : LowerSemicontinuous f)
    (h_convex : is_convex_function f) :
    ContinuousOn (fun x ↦ (f x).toReal) (effective_domain f) := by
  first
  | exact _root_.continuousOn_toReal_effective_domain_of_proper
  | exact _root_.continuousOn_toReal_effective_domain_of_proper (f := f) (h_closed := h_closed) (h_convex := h_convex)
  | solve | apply _root_.continuousOn_toReal_effective_domain_of_proper <;> assumption

#print axioms recovered_7



end Recovery_F_3339ccd2fc1ae59be8f68e82
