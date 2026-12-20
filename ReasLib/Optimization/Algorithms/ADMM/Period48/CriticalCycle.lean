/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.Period48.Threshold
public import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycle.Isometry
public import Mathlib.Analysis.InnerProductSpace.PiL2
import ReasLib.Optimization.Algorithms.ADMM.Period48.Quadratic
import ReasLib.Optimization.Algorithms.ADMM.Period48.Trajectory
import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycle.Strictification
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A strict period-48 projection cycle at the critical factor

The cyclic shift on the coefficient vectors preserves the period-48
Gram quadratic form. Conjugating the shift by a Gram factor gives an
orthogonal symmetry that advances both phase families.

At the critical multiplier factor, the Gram realization has a nonzero
residual and strict support in the second block. Strictifying the first
block and embedding the resulting cycle isometrically gives a strict
cycle with nonzero residual and cyclic symmetry in dimension 96.
-/

public section

namespace ConsensusADMM.Period48

open scoped MatrixOrder

/-- The critical multiplier factor lies below the strictification endpoint `2`. -/
private lemma criticalFactor_lt_two : criticalFactor < 2 := by
  -- The explicit rational formula makes the strict bound a numerical check.
  rw [criticalFactor_eq]
  norm_num

/-- The coordinate inclusion from `Fin d` to `Fin n` sends each standard
Euclidean basis vector to the corresponding standard basis vector. -/
private noncomputable def euclideanFinInclusionLinearMap {d n : ℕ} (hdn : d ≤ n) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.constr ℝ
    (fun i ↦ EuclideanSpace.basisFun (Fin n) ℝ (Fin.castLE hdn i))

/-- The coordinate-inclusion linear map sends standard basis vectors to their
images under `Fin.castLE`. -/
private lemma euclideanFinInclusionLinearMap_basis {d n : ℕ} (hdn : d ≤ n)
    (i : Fin d) :
    euclideanFinInclusionLinearMap hdn (EuclideanSpace.basisFun (Fin d) ℝ i) =
      EuclideanSpace.basisFun (Fin n) ℝ (Fin.castLE hdn i) := by
  -- The map was constructed by prescribing precisely these basis values.
  exact (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.constr_basis ℝ _ i

/-- The images of the standard basis under coordinate inclusion form an
orthonormal family. -/
private lemma euclideanFinInclusionLinearMap_orthonormal {d n : ℕ} (hdn : d ≤ n) :
    Orthonormal ℝ
      (euclideanFinInclusionLinearMap hdn ∘ EuclideanSpace.basisFun (Fin d) ℝ) := by
  -- Identify the image family with a subfamily of the ambient standard basis.
  have image_eq :
      euclideanFinInclusionLinearMap hdn ∘ EuclideanSpace.basisFun (Fin d) ℝ =
        EuclideanSpace.basisFun (Fin n) ℝ ∘ Fin.castLE hdn := by
    funext i
    exact euclideanFinInclusionLinearMap_basis hdn i
  rw [image_eq]
  exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.comp _
    (Fin.castLE_injective hdn)

/-- Zero-padding the final coordinates gives a linear isometric embedding
`EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)` whenever `d ≤ n`. -/
private noncomputable def euclideanFinInclusion {d n : ℕ} (hdn : d ≤ n) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (euclideanFinInclusionLinearMap hdn).isometryOfOrthonormal
    (v := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)
    (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal
    (euclideanFinInclusionLinearMap_orthonormal hdn)

/-- The coordinate isometry agrees with its prescribed underlying linear map. -/
private lemma euclideanFinInclusion_apply {d n : ℕ} (hdn : d ≤ n)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanFinInclusion hdn x = euclideanFinInclusionLinearMap hdn x := by
  -- `isometryOfOrthonormal` changes only the bundled norm-preservation field.
  rfl

/-- A square Gram factor of the positive-definite period-48 matrix acts
injectively on its Euclidean coefficient space. -/
private lemma gramFactorEuclidean_injective
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = Period48.gramMatrix) :
    Function.Injective (Matrix.toEuclideanLin S) := by
  -- A nonzero coefficient difference has positive Gram quadratic form, whereas
  -- equality of its two images would force that quadratic form to vanish.
  intro u v huv
  have image_zero : Matrix.toEuclideanLin S (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have quadratic_zero : Period48.coefficientQuadratic
      (WithLp.ofLp (u - v)) = 0 := by
    calc
      Period48.coefficientQuadratic (WithLp.ofLp (u - v)) =
          ‖WithLp.toLp 2 (S.mulVec (WithLp.ofLp (u - v)))‖ ^ 2 :=
        (Period48.Realization.norm_sq_toLp_mulVec S factor _).symm
      _ = ‖Matrix.toEuclideanLin S (u - v)‖ ^ 2 := by
        rw [Matrix.toLpLin_apply]
      _ = 0 := by rw [image_zero, norm_zero]; norm_num
  have coefficient_zero : WithLp.ofLp (u - v) = 0 := by
    by_contra coefficient_ne
    have quadratic_pos :=
      Period48.coefficientQuadratic_pos coefficient_ne
    linarith
  exact sub_eq_zero.mp (WithLp.ofLp_injective 2 coefficient_zero)

/-- The Gram factor is a linear equivalence of its square Euclidean coefficient
space. -/
private noncomputable def gramFactorLinearEquiv
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = Period48.gramMatrix) :
    EuclideanSpace ℝ (Fin 2 × Fin 48) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2 × Fin 48) :=
  LinearEquiv.ofInjectiveEndo (Matrix.toEuclideanLin S)
    (gramFactorEuclidean_injective S factor)

/-- The linear equivalence induced by a Gram factor acts by matrix-vector
multiplication. -/
private lemma gramFactorLinearEquiv_apply
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = Period48.gramMatrix)
    (u : EuclideanSpace ℝ (Fin 2 × Fin 48)) :
    gramFactorLinearEquiv S factor u = Matrix.toEuclideanLin S u := by
  -- The finite-dimensional upgrade retains the original linear map.
  rfl

/-- The coefficient-space isometry induced by one forward cyclic phase shift. -/
private noncomputable def coefficientPhaseShift :
    EuclideanSpace ℝ (Fin 2 × Fin 48) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 2 × Fin 48) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Period48.Coefficient.phaseShift (-1)).symm

/-- The forward coefficient phase shift advances the first-block basis family. -/
private lemma coefficientPhaseShift_eta (i : ZMod 48) :
    coefficientPhaseShift (WithLp.toLp 2 (GramCycle.standardEta i)) =
      WithLp.toLp 2 (GramCycle.standardEta (i + 1)) := by
  -- Precomposition by the inverse coordinate permutation advances the phase.
  apply WithLp.ofLp_injective
  funext p
  simp only [coefficientPhaseShift, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.symm_symm]
  rw [Period48.Coefficient.eta_phaseShift]
  congr 1
  abel

/-- The forward coefficient phase shift advances the second-block basis family. -/
private lemma coefficientPhaseShift_nu (i : ZMod 48) :
    coefficientPhaseShift (WithLp.toLp 2 (GramCycle.standardNu i)) =
      WithLp.toLp 2 (GramCycle.standardNu (i + 1)) := by
  -- The same coordinate permutation advances the multiplier coefficient phase.
  apply WithLp.ofLp_injective
  funext p
  simp only [coefficientPhaseShift, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.symm_symm]
  rw [Period48.Coefficient.nu_phaseShift]
  congr 1
  abel

/-- The forward coefficient phase shift preserves the period-48 Gram quadratic
form. -/
private lemma coefficientQuadratic_phaseShift
    (u : EuclideanSpace ℝ (Fin 2 × Fin 48)) :
    Period48.coefficientQuadratic
        (WithLp.ofLp (coefficientPhaseShift u)) =
      Period48.coefficientQuadratic (WithLp.ofLp u) := by
  -- Normalize the reindexed coefficient function and apply Gram invariance.
  have shifted : WithLp.ofLp (coefficientPhaseShift u) =
      fun p ↦ WithLp.ofLp u (Period48.Coefficient.phaseShift (-1) p) := by
    funext p
    rfl
  rw [shifted]
  exact Period48.coefficientQuadratic_comp_phaseShift (-1) _

/-- Conjugating the coefficient phase shift through a Gram factor preserves
the ambient Euclidean norm. -/
private lemma gramConjugatedPhaseShift_norm
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = Period48.gramMatrix)
    (x : EuclideanSpace ℝ (Fin 2 × Fin 48)) :
    ‖gramFactorLinearEquiv S factor
        (coefficientPhaseShift ((gramFactorLinearEquiv S factor).symm x))‖ = ‖x‖ := by
  -- Compare squared norms through the common Gram quadratic form, then use
  -- nonnegativity of norms to remove the squares.
  let u := (gramFactorLinearEquiv S factor).symm x
  have source_eq : gramFactorLinearEquiv S factor u = x := by
    exact (gramFactorLinearEquiv S factor).apply_symm_apply x
  have square_eq :
      ‖gramFactorLinearEquiv S factor (coefficientPhaseShift u)‖ ^ 2 =
        ‖gramFactorLinearEquiv S factor u‖ ^ 2 := by
    calc
      ‖gramFactorLinearEquiv S factor (coefficientPhaseShift u)‖ ^ 2 =
          Period48.coefficientQuadratic
            (WithLp.ofLp (coefficientPhaseShift u)) := by
        rw [gramFactorLinearEquiv_apply, Matrix.toLpLin_apply,
          Period48.Realization.norm_sq_toLp_mulVec S factor]
      _ = Period48.coefficientQuadratic (WithLp.ofLp u) :=
        coefficientQuadratic_phaseShift u
      _ = ‖gramFactorLinearEquiv S factor u‖ ^ 2 := by
        rw [gramFactorLinearEquiv_apply, Matrix.toLpLin_apply,
          Period48.Realization.norm_sq_toLp_mulVec S factor]
  rw [source_eq] at square_eq
  change ‖gramFactorLinearEquiv S factor (coefficientPhaseShift u)‖ = ‖x‖
  nlinarith [norm_nonneg
    (gramFactorLinearEquiv S factor (coefficientPhaseShift u)), norm_nonneg x]

/-- The orthogonal phase map obtained by conjugating coefficient rotation
through a Gram factor. -/
private noncomputable def gramPhaseShiftIsometry
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = Period48.gramMatrix) :
    EuclideanSpace ℝ (Fin 2 × Fin 48) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 2 × Fin 48) :=
  { toLinearEquiv := (gramFactorLinearEquiv S factor).symm.trans
      (coefficientPhaseShift.toLinearEquiv.trans (gramFactorLinearEquiv S factor))
    norm_map' := gramConjugatedPhaseShift_norm S factor }

/-- The realized critical cycle has an orthogonal symmetry advancing both
phase families. -/
private lemma criticalCycle_hasOrthogonalCyclicSymmetry
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = Period48.gramMatrix) :
    ProjectionCycle.HasOrthogonalCyclicSymmetry
      (Period48.Realization.eta S)
      (Period48.Realization.nu S criticalFactor) := by
  -- The conjugated coefficient shift advances the realized `eta` and `nu`
  -- families, while its norm law supplies orthogonality.
  refine ⟨gramPhaseShiftIsometry S factor, ?_⟩
  intro i
  constructor
  · change gramFactorLinearEquiv S factor
        (coefficientPhaseShift ((gramFactorLinearEquiv S factor).symm
          (gramFactorLinearEquiv S factor (WithLp.toLp 2 (GramCycle.standardEta i))))) =
      gramFactorLinearEquiv S factor (WithLp.toLp 2 (GramCycle.standardEta (i + 1)))
    rw [LinearEquiv.symm_apply_apply, coefficientPhaseShift_eta]
  · rw [Period48.Realization.nu_apply, Period48.Realization.nu_apply,
      Period48.Realization.w_apply, Period48.Realization.w_apply, map_smul, map_smul]
    congr 2
    change gramFactorLinearEquiv S factor
        (coefficientPhaseShift ((gramFactorLinearEquiv S factor).symm
          (gramFactorLinearEquiv S factor (WithLp.toLp 2 (GramCycle.standardNu i))))) =
      gramFactorLinearEquiv S factor (WithLp.toLp 2 (GramCycle.standardNu (i + 1)))
    rw [LinearEquiv.symm_apply_apply, coefficientPhaseShift_nu]

/-- The critical Gram cycle has an admissible multiplier factor, a nonzero
residual, and a strict second support block. -/
private lemma criticalCycle_strictificationInput
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = Period48.gramMatrix) :
    0 < criticalFactor ∧ criticalFactor < 2 ∧
      IsProjectionCycle criticalFactor (Period48.Realization.eta S)
        (Period48.Realization.nu S criticalFactor) ∧
      (∃ i, ProjectionCycle.residual criticalFactor
          (Period48.Realization.nu S criticalFactor) i ≠ 0) ∧
      HasStrictBlock criticalFactor (Period48.Realization.eta S)
        (Period48.Realization.nu S criticalFactor) := by
  -- The threshold lemmas provide the scalar side conditions independently of
  -- the geometric certificate.
  have hγ : 0 < criticalFactor := criticalFactor_pos
  have hγtwo : criticalFactor < 2 := criticalFactor_lt_two
  -- The Gram realization supplies the cycle and its phase-independent
  -- positive residual at the endpoint.
  have hcycle := Period48.Realization.isProjectionCycle S factor
    criticalFactor le_rfl
  obtain ⟨c_r, hc_r, hresidual⟩ :=
    Period48.Realization.constantPositiveResidual S factor
      criticalFactor le_rfl
  have hnonzero : ∃ i, ProjectionCycle.residual criticalFactor
      (Period48.Realization.nu S criticalFactor) i ≠ 0 := by
    refine ⟨0, ?_⟩
    intro hzero
    have hnorm := hresidual 0
    rw [hzero, norm_zero] at hnorm
    linarith
  -- The second support table is strict at the critical factor, so it is a
  -- valid `HasStrictBlock` witness without any first-block strictness claim.
  have hstrict : HasStrictBlock criticalFactor
      (Period48.Realization.eta S)
      (Period48.Realization.nu S criticalFactor) := by
    right
    exact Period48.Realization.secondSupports_strict S factor
  exact ⟨hγ, hγtwo, hcycle, hnonzero, hstrict⟩

/-- Strictification of the critical Gram cycle yields a nontrivial strict,
cyclically symmetric cycle in `EuclideanSpace ℝ (Fin 96)`. -/
theorem exists_criticalStrictCycle :
    ∃ eta nu : ZMod 48 → EuclideanSpace ℝ (Fin 96),
      IsStrictProjectionCycle criticalFactor eta nu ∧
        (∃ i, ProjectionCycle.residual criticalFactor nu i ≠ 0) ∧
        ProjectionCycle.HasOrthogonalCyclicSymmetry eta nu := by
  -- Factor the positive Gram matrix and feed its endpoint certificate and
  -- cyclic symmetry to the generic strictification interface.
  obtain ⟨S, factor_source⟩ := (CStarAlgebra.nonneg_iff_eq_star_mul_self (a := Period48.gramMatrix)).mp
    Period48.gramMatrix_posDef.posSemidef.nonneg
  have factor : S.transpose * S = Period48.gramMatrix := by
    simpa only [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using factor_source.symm
  obtain ⟨hγ, hγtwo, hcycle, hnonzero, hstrict⟩ :=
    criticalCycle_strictificationInput S factor
  obtain ⟨d, hd, eta, nu, hstrictCycle, hresidual, symmetry_preserved⟩ :=
    IsProjectionCycle.strictifyOneBlock criticalFactor
      (Period48.Realization.eta S)
      (Period48.Realization.nu S criticalFactor) (by norm_num) hγ hγtwo
      hcycle hnonzero hstrict
  have hd96 : d ≤ 96 := by
    simpa using hd
  have strict_symmetry : ProjectionCycle.HasOrthogonalCyclicSymmetry eta nu := by
    exact symmetry_preserved (criticalCycle_hasOrthogonalCyclicSymmetry S factor)
  let e := euclideanFinInclusion hd96
  let eta' : ZMod 48 → EuclideanSpace ℝ (Fin 96) := fun i ↦ e (eta i)
  let nu' : ZMod 48 → EuclideanSpace ℝ (Fin 96) := fun i ↦ e (nu i)
  have strict_cycle' : IsStrictProjectionCycle criticalFactor eta' nu' := by
    exact IsStrictProjectionCycle.comp_linearIsometry e criticalFactor eta nu hstrictCycle
  have residual' : ∃ i, ProjectionCycle.residual criticalFactor nu' i ≠ 0 := by
    obtain ⟨i, hi⟩ := hresidual
    refine ⟨i, ?_⟩
    rw [ProjectionCycle.residual_comp_linearIsometry]
    simpa only [map_zero] using e.injective.ne hi
  have symmetry' : ProjectionCycle.HasOrthogonalCyclicSymmetry eta' nu' := by
    exact ProjectionCycle.HasOrthogonalCyclicSymmetry.comp_linearIsometry e strict_symmetry
  exact ⟨eta', nu', strict_cycle', residual', symmetry'⟩

end ConsensusADMM.Period48
