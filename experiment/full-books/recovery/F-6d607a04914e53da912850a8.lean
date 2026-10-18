import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6d607a04914e53da912850a8

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name





-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Definition 9.2 has two layers in the local API.
- `bregmanDistance` is a `bridge/view` owner in the Hilbert-space gradient setting, since its
  formula uses both `∇` and `inner`.
- The standing assumptions on `ω` over `C` are a `source-facing` Chapter 9 owner recorded below as
  `IsBregmanPotentialOn`; that owner itself lives in the weaker normed-space convex-analysis
  setting and the constrained-potential statement for `ω + δ_C` is derived from it. -/

/-  The Bregman-distance component of Definition 9.2: the Bregman distance associated with a
proper closed convex potential `ω`,
viewed as a totalized real-valued function with intended source domain
`dom(ω) × dom(∂ ω)`, is
`B_ω(x, y) = ω(x) - ω(y) - ⟪∇ω(y), x - y⟫` on finite points. -/

def recovered_0 (ω : E → EReal) (x y : E) : ℝ :=
  (ω x).toReal - (ω y).toReal - inner ℝ (∇ (fun z ↦ (ω z).toReal) y) (x - y)


example : @recovered_0 = @_root_.bregmanDistance := rfl
#print axioms recovered_0

-- Proof sketch: unfold `bregmanDistance`; evaluating the definition at `(x, y)` gives the
-- displayed totalized real-valued expression.
/-  The defining formula for `bregmanDistance` at `(x, y)` is
`ω(x) - ω(y) - ⟪∇ω(y), x - y⟫` on finite points. -/

@[simp] theorem recovered_1 (ω : E → EReal) (x y : E) :
    B[ω] x y =
      (ω x).toReal - (ω y).toReal - inner ℝ (∇ (fun z ↦ (ω z).toReal) y) (x - y) := by
  first
  | exact _root_.bregmanDistance_def
  | exact _root_.bregmanDistance_def (ω := ω) (x := x) (y := y)
  | solve | apply _root_.bregmanDistance_def <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2 (ω : E → EReal) (x : E) :
    B[ω] x x = 0 := by
  first
  | exact _root_.bregmanDistance_self_eq_zero
  | exact _root_.bregmanDistance_self_eq_zero (ω := ω) (x := x)
  | solve | apply _root_.bregmanDistance_self_eq_zero <;> assumption

#print axioms recovered_2

theorem recovered_3 (ω : E → EReal) {x y : E} (hxy : x = y) :
    B[ω] x y = 0 := by
  first
  | exact _root_.bregmanDistance_eq_zero_of_eq
  | exact _root_.bregmanDistance_eq_zero_of_eq (ω := ω) (x := x) (y := y) (hxy := hxy)
  | solve | apply _root_.bregmanDistance_eq_zero_of_eq <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4 (ω : E → ℝ) (x y : E) :
    B[ω] x y = ω x - ω y - inner ℝ (∇ ω y) (x - y) := by
  first
  | exact _root_.bregmanDistance_apply_real
  | exact _root_.bregmanDistance_apply_real (ω := ω) (x := x) (y := y)
  | solve | apply _root_.bregmanDistance_apply_real <;> assumption

#print axioms recovered_4
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-  A Bregman potential on `C` with modulus `σ` is proper, closed, convex, differentiable on
`dom(∂ ω)`, contains `C` in `dom(ω)`, and has `ω.toReal` `σ`-strongly convex on `C`. The
equivalent constrained-potential formulation for `ω + δ_C` is derived below. -/


private theorem recovered_6
    {ω : E → EReal} {C : Set E} {σ : ℝ} (hω : IsBregmanPotentialOn ω C σ) :
    effective_domain (ω + δ_ C) = C := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_2.0.effectiveDomainAddIndicator_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_2.0.effectiveDomainAddIndicator_eq") (ω := ω) (C := C) (σ := σ) (hω := hω)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_2.0.effectiveDomainAddIndicator_eq") <;> assumption

#print axioms recovered_6
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-  Helper for Definition 9.2: on feasible points, the constrained potential `ω + δ_ C` has the
same real value as `ω`. -/

private theorem recovered_7
    {ω : E → EReal} {C : Set E} :
    Set.EqOn (fun x ↦ ((ω + δ_ C) x).toReal) (fun x ↦ (ω x).toReal) C := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_2.0.toRealAddIndicator_eqOn")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_2.0.toRealAddIndicator_eqOn") (ω := ω) (C := C)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_2.0.toRealAddIndicator_eqOn") <;> assumption

#print axioms recovered_7

theorem IsBregmanPotentialOn.recovered_8
    {ω : E → EReal} {C : Set E} {σ : ℝ} (hω : IsBregmanPotentialOn ω C σ) :
    StrongConvexOn (effective_domain (ω + δ_ C)) σ
      (fun x ↦ ((ω + δ_ C) x).toReal) := by
  first
  | exact _root_.IsBregmanPotentialOn.strongConvexOn_add_indicator
  | exact _root_.IsBregmanPotentialOn.strongConvexOn_add_indicator (ω := ω) (C := C) (σ := σ) (hω := hω)
  | solve | apply _root_.IsBregmanPotentialOn.strongConvexOn_add_indicator <;> assumption

#print axioms IsBregmanPotentialOn.recovered_8
end


end


end Recovery_F_6d607a04914e53da912850a8
