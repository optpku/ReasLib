/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.Period48.Definiteness
public import ReasLib.Optimization.Algorithms.ADMM.Period48.Realization
import Mathlib.Tactic.NormNum

/-!
# The quadratic form of the period-48 Gram matrix

The Gram matrix defines a positive quadratic form on the two blocks of
48 coefficients. Cyclic shifts preserve the form, so it takes the same
value on the residual at every phase. A Gram factor realizes the form as
a squared Euclidean norm and maps the first-block phase vectors injectively.
-/

@[expose] public section

namespace ConsensusADMM.Period48

noncomputable section

/-- The quadratic form of the coefficient space defined by the Gram matrix. -/
def coefficientQuadratic (u : (Fin 2 × Fin 48) → ℝ) : ℝ :=
  dotProduct u (gramMatrix.mulVec u)

/-- The coefficient quadratic form is strictly positive on nonzero vectors. -/
lemma coefficientQuadratic_pos {u : (Fin 2 × Fin 48) → ℝ} (hu : u ≠ 0) :
    0 < coefficientQuadratic u := by
  -- Positive definiteness of `H` makes the vector ``star u ⬝ᵥ (H *ᵥ u)`` positive,
  -- and over `ℝ` the star on the left factor is the identity.
  simpa only [coefficientQuadratic, dotProduct, Pi.star_apply, star_trivial] using
    gramMatrix_posDef.dotProduct_mulVec_pos hu

/-- The coefficient quadratic form is invariant under precomposition with a cyclic
phase shift. -/
lemma coefficientQuadratic_comp_phaseShift (m : ZMod 48) (u : (Fin 2 × Fin 48) → ℝ) :
    coefficientQuadratic (fun p => u (Coefficient.phaseShift m p)) =
      coefficientQuadratic u := by
  rw [coefficientQuadratic, coefficientQuadratic, Coefficient.gramMatrix_mulVec_phaseShift]
  exact comp_equiv_dotProduct_comp_equiv u (gramMatrix.mulVec u) (Coefficient.phaseShift m)

/-- The coefficient residual has a phase-independent quadratic form value. -/
lemma coefficientQuadratic_rho_eq (i : ZMod 48) :
    coefficientQuadratic (Coefficient.rho i) = coefficientQuadratic (Coefficient.rho 0) := by
  -- Write `ρᵢ` as the phase shift of `ρ₀` and use phase invariance of the form.
  have hrho : Coefficient.rho i =
      fun p => Coefficient.rho (0 : ZMod 48) (Coefficient.phaseShift (-i) p) := by
    funext p
    rw [Coefficient.rho_phaseShift (0 : ZMod 48) (-i) p]
    simp
  rw [hrho, coefficientQuadratic_comp_phaseShift]

end

end ConsensusADMM.Period48

namespace ConsensusADMM.Period48.Realization

noncomputable section

/-- For a Gram factor `S` with `Sᵀ S = H`, the squared norm of the `S`-image of
a coefficient vector is its Gram quadratic form. -/
lemma norm_sq_toLp_mulVec (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = gramMatrix) (u : (Fin 2 × Fin 48) → ℝ) :
    ‖WithLp.toLp 2 (S.mulVec u)‖ ^ 2 = coefficientQuadratic u := by
  rw [← real_inner_self_eq_norm_sq (WithLp.toLp 2 (S.mulVec u)),
    Realization.inner_mulVec S factor, coefficientQuadratic]

/-- For a Gram factor `S` with `Sᵀ S = H`, the realized first-block family is
injective in the cyclic phase. -/
lemma eta_injective (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = gramMatrix) :
    Function.Injective (eta S) := by
  -- Positivity of `Sᵀ S = H` forces the coefficient difference to vanish, and the
  -- basis family `GramCycle.standardEta` then forces the phases to agree.
  intro i j hij
  have hmv : S.mulVec (GramCycle.standardEta i - GramCycle.standardEta j) = 0 := by
    have h1 : S.mulVec (GramCycle.standardEta i) = S.mulVec (GramCycle.standardEta j) := by
      refine WithLp.toLp_injective 2 ?_
      simpa only [Realization.eta_apply] using hij
    rw [Matrix.mulVec_sub, h1, sub_self]
  have hdot : coefficientQuadratic (GramCycle.standardEta i - GramCycle.standardEta j) = 0 := by
    rw [← norm_sq_toLp_mulVec S factor, hmv]
    simp
  have hzero : GramCycle.standardEta i - GramCycle.standardEta j = 0 := by
    by_contra hne
    exact absurd hdot (ne_of_gt (coefficientQuadratic_pos hne))
  have heta : GramCycle.standardEta i = GramCycle.standardEta j := sub_eq_zero.mp hzero
  -- Evaluating `ηᵢ = ηⱼ` at the phase-`i` first-block coordinate forces the phases to
  -- agree.
  have hcoord : Coefficient.blockCoord 0 i = Coefficient.blockCoord 0 j := by
    have hval := congrFun heta (Coefficient.blockCoord 0 i)
    simp only [Coefficient.eta_eq_single, Pi.single_eq_same, Pi.single_apply] at hval
    by_cases h : Coefficient.blockCoord 0 i = Coefficient.blockCoord 0 j
    · exact h
    · rw [ite_eq_right h] at hval
      exact absurd hval (by norm_num)
  exact (Coefficient.blockCoord_eq_iff 0 i j).mp hcoord

end

end ConsensusADMM.Period48.Realization
