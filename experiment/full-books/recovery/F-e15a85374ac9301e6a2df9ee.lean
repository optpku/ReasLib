import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_34
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e15a85374ac9301e6a2df9ee

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name






-- Declarations for this item will be appended below by the statement pipeline.

section

variable {n : ℕ}
variable {xStar g : Fin n → ℝ}

local notation "Δ" => stdSimplex ℝ (Fin n)

/- Proposition 3.34 is a `bridge/view` item in the simplex-constrained optimality API. The
chapter owner abstraction for feasible-displacement inequalities is the normal cone
`N[Δ](xStar)`; at a feasible point this is Definition 3.3's source-facing cone, built from the
translated-set polar cone `polar_cone (Δ -ᵥ {xStar})`. The primitive data are only the simplex
point `xStar`, the coordinate vector `g`, and the scalar `μ`; the raw inequality
`∀ x ∈ Δ_n, 0 ≤ gᵀ (x - xStar)` is derived from this owner cone-membership condition rather than
treated as a second root notion. -/
-- Semantic recall note: `lean_leansearch` returned only generic convex-analysis hits, so this
-- simplex multiplier criterion remains a chapter-local normal-cone bridge.

recall normal_cone

/-  The simplex multiplier condition says that a coordinate vector `g` is constant on the positive
support of `xStar` with common value `μ`, and that the remaining coordinates are bounded below by
`μ`. -/

def recovered_0
    (xStar g : Fin n → ℝ) (μ : ℝ) : Prop :=
  (∀ i : Fin n, 0 < xStar i → g i = μ) ∧
    ∀ i : Fin n, xStar i = 0 → μ ≤ g i


example : @recovered_0 = @_root_.IsStdSimplexMultiplier := rfl
#print axioms recovered_0
namespace IsStdSimplexMultiplier


lemma recovered_1 {μ : ℝ} (h : IsStdSimplexMultiplier xStar g μ) (i : Fin n)
    (hi : 0 < xStar i) :
    g i = μ := by
  first
  | exact _root_.IsStdSimplexMultiplier.eq_of_pos
  | exact _root_.IsStdSimplexMultiplier.eq_of_pos (μ := μ) (h := h) (i := i) (hi := hi)
  | solve | apply _root_.IsStdSimplexMultiplier.eq_of_pos <;> assumption

#print axioms IsStdSimplexMultiplier.recovered_1

lemma recovered_2 {μ : ℝ} (h : IsStdSimplexMultiplier xStar g μ) (i : Fin n)
    (hi : xStar i = 0) :
    μ ≤ g i := by
  first
  | exact _root_.IsStdSimplexMultiplier.le_of_eq_zero
  | exact _root_.IsStdSimplexMultiplier.le_of_eq_zero (μ := μ) (h := h) (i := i) (hi := hi)
  | solve | apply _root_.IsStdSimplexMultiplier.le_of_eq_zero <;> assumption

#print axioms IsStdSimplexMultiplier.recovered_2
end IsStdSimplexMultiplier

/-  Helper for Proposition 3.34: normal-cone membership for `-dotProductEquiv ℝ (Fin n) g` is the
same as the source variational inequality on the simplex. -/

private lemma recovered_3
    (hxStar : xStar ∈ Δ) :
    -dotProductEquiv ℝ (Fin n) g ∈ N[Δ](xStar) ↔
      ∀ x ∈ Δ, 0 ≤ dotProduct g (x - xStar) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_34.0.neg_mem_normal_cone_iff_forall_dotProduct_sub_nonneg")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_34.0.neg_mem_normal_cone_iff_forall_dotProduct_sub_nonneg") (hxStar := hxStar)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_34.0.neg_mem_normal_cone_iff_forall_dotProduct_sub_nonneg") <;> assumption

#print axioms recovered_3

lemma recovered_4 (hxStar : xStar ∈ Δ) :
    ∃ i : Fin n, 0 < xStar i := by
  first
  | exact _root_.exists_pos_of_mem_stdSimplex
  | exact _root_.exists_pos_of_mem_stdSimplex (hxStar := hxStar)
  | solve | apply _root_.exists_pos_of_mem_stdSimplex <;> assumption

#print axioms recovered_4

lemma recovered_5 (hxStar : xStar ∈ Δ) (i j : Fin n) {ε : ℝ}
    (hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ xStar i) :
    xStar + ε • (Pi.single j 1 - Pi.single i 1) ∈ Δ := by
  first
  | exact _root_.shiftMass_mem_stdSimplex
  | exact _root_.shiftMass_mem_stdSimplex (hxStar := hxStar) (i := i) (j := j) (ε := ε) (hε_nonneg := hε_nonneg) (hε_le := hε_le)
  | solve | apply _root_.shiftMass_mem_stdSimplex <;> assumption

#print axioms recovered_5

lemma recovered_6 (i j : Fin n) (ε : ℝ) :
    dotProduct g ((xStar + ε • (Pi.single j 1 - Pi.single i 1)) - xStar) =
      ε * (g j - g i) := by
  first
  | exact _root_.dotProduct_shiftMass_sub
  | exact _root_.dotProduct_shiftMass_sub (i := i) (j := j) (ε := ε)
  | solve | apply _root_.dotProduct_shiftMass_sub <;> assumption

#print axioms recovered_6

theorem recovered_7
    (hxStar : xStar ∈ Δ) :
    -dotProductEquiv ℝ (Fin n) g ∈ N[Δ](xStar) ↔
      ∃ μ : ℝ, IsStdSimplexMultiplier xStar g μ := by
  first
  | exact _root_.neg_dotProductEquiv_mem_normal_cone_stdSimplex_iff_exists_multiplier
  | exact _root_.neg_dotProductEquiv_mem_normal_cone_stdSimplex_iff_exists_multiplier (hxStar := hxStar)
  | solve | apply _root_.neg_dotProductEquiv_mem_normal_cone_stdSimplex_iff_exists_multiplier <;> assumption

#print axioms recovered_7

theorem recovered_8
    (hxStar : xStar ∈ Δ) :
    (∀ x ∈ Δ, 0 ≤ dotProduct g (x - xStar)) ↔
      ∃ μ : ℝ, IsStdSimplexMultiplier xStar g μ := by
  first
  | exact _root_.dotProduct_sub_nonneg_on_stdSimplex_iff_exists_multiplier
  | exact _root_.dotProduct_sub_nonneg_on_stdSimplex_iff_exists_multiplier (hxStar := hxStar)
  | solve | apply _root_.dotProduct_sub_nonneg_on_stdSimplex_iff_exists_multiplier <;> assumption

#print axioms recovered_8
end



end Recovery_F_e15a85374ac9301e6a2df9ee
