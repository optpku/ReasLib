/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.ThirdOrderTensor.Interpolation
public import ReasLib.LinearAlgebra.ThirdOrderTensor.Symmetry
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Symmetric third-order tensor interpolation

A symmetric tensor interpolates vector data `a i` at sites `s i` when contraction against
`s i` in both of its last two indices gives `a i`. The module constructs symmetric tensors
by summing rank-one products with a coefficient vector in each of the three slots in turn
and the site vector in the other two slots.

For linearly independent sites, evaluating these combinations at the sites gives a linear
equivalence from coefficient families to data families. Applying its inverse yields the
unique symmetric interpolant of least full Frobenius norm. The minimizing property follows
from orthogonality to symmetric tensors with zero data.
-/

public section

noncomputable section

open scoped BigOperators ThirdOrderTensor

namespace ThirdOrderTensor.SymmetricInterpolation

variable {n p : ℕ}

/-- The symmetrized third-order tensor
`∑ k, (b k ⊗ s k ⊗ s k + s k ⊗ b k ⊗ s k + s k ⊗ s k ⊗ b k)`. -/
@[expose] def combination (s b : Fin p → EuclideanSpace ℝ (Fin n)) : ThirdOrderTensor n :=
  ∑ k, (⟪b k, s k, s k⟫₃ + ⟪s k, b k, s k⟫₃ + ⟪s k, s k, b k⟫₃)

/-- The tensor `combination s b` is symmetric in its three indices. -/
theorem combination_isSymmetric
    (s b : Fin p → EuclideanSpace ℝ (Fin n)) :
    (combination s b).IsSymmetric := by
  -- Check symmetry on the two adjacent transpositions and reduce each coordinate identity to
  -- commutativity of scalar multiplication.
  rw [ThirdOrderTensor.isSymmetric_iff_adjacent_transpositions]
  refine ⟨?_, ?_⟩
  · intro i j k
    simp [combination, ThirdOrderTensor.rankOne_apply, mul_assoc, mul_left_comm,
      mul_comm]
    refine Finset.sum_congr rfl ?_
    intro x hx
    ring
  · intro i j k
    simp [combination, ThirdOrderTensor.rankOne_apply, mul_assoc, mul_left_comm,
      mul_comm]
    refine Finset.sum_congr rfl ?_
    intro x hx
    ring

/-- The interpolation condition `Tc (s i) (s i) = a i` for the symmetrized coefficient family
`b`. -/
@[expose] def CombinationInterpolates
    (s a b : Fin p → EuclideanSpace ℝ (Fin n)) : Prop :=
  ThirdOrderTensor.Interpolates s a (combination s b)

/-- The feasible set of symmetric third-order tensors interpolating `a` on the data sites `s`. -/
@[expose] def feasibleSet (s a : Fin p → EuclideanSpace ℝ (Fin n)) : Set (ThirdOrderTensor n) :=
  {T | T.IsSymmetric ∧ T ∈ ThirdOrderTensor.interpolationFeasibleSet s a}

/-- Unfolding `feasibleSet s a` gives symmetry together with the interpolation
conditions on the data sites `s`. -/
theorem mem_feasibleSet_iff
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (T : ThirdOrderTensor n) :
    T ∈ feasibleSet s a ↔
      T.IsSymmetric ∧ ThirdOrderTensor.Interpolates s a T :=
  Iff.rfl

/-- For a symmetrized tensor combination, feasibility is equivalent to the interpolation
conditions because symmetry is automatic. -/
theorem combination_mem_feasibleSet_iff
    (s a b : Fin p → EuclideanSpace ℝ (Fin n)) :
    combination s b ∈ feasibleSet s a ↔
      CombinationInterpolates s a b := by
  simp [feasibleSet, CombinationInterpolates,
    combination_isSymmetric, ThirdOrderTensor.interpolationFeasibleSet]

/-- `T` is a least-norm symmetric interpolant if it is symmetric, matches `a` at the
diagonal samples `(s i, s i)`, and minimizes the full Frobenius norm among such tensors. -/
@[expose] def IsLeastNormSolution
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (T : ThirdOrderTensor n) : Prop :=
  T ∈ feasibleSet s a ∧
    IsMinOn (fun U ↦ U.fullFrobeniusNorm) (feasibleSet s a) T

namespace IsLeastNormSolution

/-- A symmetric least-norm solution is feasible for the symmetric interpolation problem. -/
theorem mem_feasibleSet
    {s a : Fin p → EuclideanSpace ℝ (Fin n)} {T : ThirdOrderTensor n}
    (hT : IsLeastNormSolution s a T) :
    T ∈ feasibleSet s a :=
  hT.1

/-- A symmetric least-norm solution minimizes the full Frobenius norm on the symmetric feasible set. -/
theorem isMinOn
    {s a : Fin p → EuclideanSpace ℝ (Fin n)} {T : ThirdOrderTensor n}
    (hT : IsLeastNormSolution s a T) :
    IsMinOn (fun U ↦ U.fullFrobeniusNorm) (feasibleSet s a) T :=
  hT.2

end IsLeastNormSolution

/-- Adding coefficient families commutes with the
symmetrized tensor combination. -/
private lemma combination_add
    (s b c : Fin p → EuclideanSpace ℝ (Fin n)) :
    combination s (b + c) =
      combination s b + combination s c := by
  -- Extensionality on tensor coordinates reduces the claim to distributivity inside the finite
  -- sum defining the combination.
  ext i j k
  simp [combination, ThirdOrderTensor.rankOne_apply, add_mul, mul_add,
    Finset.sum_add_distrib]
  abel

/-- Scaling the coefficient family scales the symmetrized
tensor combination. -/
private lemma combination_smul
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (r : ℝ) (b : Fin p → EuclideanSpace ℝ (Fin n)) :
    combination s (r • b) =
      r • combination s b := by
  -- Extensionality on tensor coordinates reduces the statement to pulling one scalar factor
  -- through each finite sum.
  ext i j k
  simp [combination, ThirdOrderTensor.rankOne_apply, Finset.mul_sum,
    mul_assoc]
  ring

/-- The symmetrized tensor combination is linear in its
coefficient family. -/
@[expose] def combinationLinearMap
    (s : Fin p → EuclideanSpace ℝ (Fin n)) :
    (Fin p → EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] ThirdOrderTensor n :=
  { toFun := combination s
    map_add' := by exact combination_add s
    map_smul' := by exact combination_smul s }

/-- The Gram-inverse family combines the sites using the rows of the total inverse of their
Gram matrix. -/
private def gramDualFamily
    (s : Fin p → EuclideanSpace ℝ (Fin n)) : Fin p → EuclideanSpace ℝ (Fin n) :=
  fun i ↦ ∑ k, ((Matrix.gram ℝ s)⁻¹ i k) • s k

/-- The Gram-inverse family is dual to the sample family
with respect to the Euclidean dot product. -/
private theorem dotProduct_gramDualFamily
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) (i j : Fin p) :
    dotProduct (gramDualFamily s i) (s j) = if i = j then 1 else 0 :=
  by
  have hGramUnit : IsUnit (Matrix.gram ℝ s) :=
    (Matrix.posDef_gram_of_linearIndependent hlin).isUnit
  have hGramDetUnit : IsUnit (Matrix.gram ℝ s).det :=
    (Matrix.isUnit_iff_isUnit_det (Matrix.gram ℝ s)).mp hGramUnit
  -- Expand the dual family into a Gram-inverse weighted sum and rewrite the result as one matrix
  -- entry of `(Matrix.gram ℝ s)⁻¹ * Matrix.gram ℝ s`.
  calc
    dotProduct (gramDualFamily s i) (s j)
        = ∑ k, dotProduct (((Matrix.gram ℝ s)⁻¹ i k) • s k) (s j) := by
            simpa [gramDualFamily] using
              sum_dotProduct (Finset.univ)
                (fun k : Fin p ↦ ((Matrix.gram ℝ s)⁻¹ i k) • s k) (s j)
    _ = ∑ k, ((Matrix.gram ℝ s)⁻¹ i k) * dotProduct (s k) (s j) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          simp [dotProduct, Finset.mul_sum, mul_assoc]
    _ = ∑ k, ((Matrix.gram ℝ s)⁻¹ i k) * (Matrix.gram ℝ s) k j := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          calc
            ((Matrix.gram ℝ s)⁻¹ i k) * dotProduct (s k) (s j)
                = ((Matrix.gram ℝ s)⁻¹ i k) * inner ℝ (s k) (s j) := by
                    congr 1
                    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
            _ = ((Matrix.gram ℝ s)⁻¹ i k) * (Matrix.gram ℝ s) k j := by
                    rw [Matrix.gram_apply]
    _ = (((Matrix.gram ℝ s)⁻¹ * Matrix.gram ℝ s) i j) := by
          rw [Matrix.mul_apply]
    _ = (1 : Matrix (Fin p) (Fin p) ℝ) i j := by
          rw [Matrix.nonsing_inv_mul _ hGramDetUnit]
    _ = if i = j then 1 else 0 := by
          rw [Matrix.one_apply]

/-- Flattening the symmetrized tensor combination distributes over its three rank-one
terms at each site and over the finite sum of sites. -/
private lemma flatten_combination
    (s b : Fin p → EuclideanSpace ℝ (Fin n)) :
    ThirdOrderTensor.flatten (combination s b) =
      ∑ k, (ThirdOrderTensor.flatten (⟪b k, s k, s k⟫₃ : ThirdOrderTensor n) +
        ThirdOrderTensor.flatten (⟪s k, b k, s k⟫₃ : ThirdOrderTensor n) +
        ThirdOrderTensor.flatten (⟪s k, s k, b k⟫₃ : ThirdOrderTensor n)) := by
  -- Extensionality on the nested `PiLp` coordinates reduces flattening to tensor coordinates.
  ext i j k
  simp [combination, ThirdOrderTensor.flatten]

/-- The flattened inner product with a symmetric tensor equals three times the sum
of the Euclidean pairings of the coefficients with that tensor's diagonal samples. -/
lemma flatten_combination_inner
    (s b : Fin p → EuclideanSpace ℝ (Fin n)) {R : ThirdOrderTensor n} (hR : R.IsSymmetric) :
    inner ℝ (ThirdOrderTensor.flatten (combination s b))
      (ThirdOrderTensor.flatten R) =
      3 * ∑ k, dotProduct (b k) (R.mulVecVec (s k) (s k)) := by
  -- Rewrite the flattened combination as a finite sum and collapse the three symmetric
  -- contributions at each sample site.
  rw [flatten_combination, sum_inner]
  calc
    ∑ k,
        inner ℝ
          (ThirdOrderTensor.flatten (⟪b k, s k, s k⟫₃ : ThirdOrderTensor n) +
            ThirdOrderTensor.flatten (⟪s k, b k, s k⟫₃ : ThirdOrderTensor n) +
            ThirdOrderTensor.flatten (⟪s k, s k, b k⟫₃ : ThirdOrderTensor n))
          (ThirdOrderTensor.flatten R)
        =
        ∑ k,
          (dotProduct (b k) (R.mulVecVec (s k) (s k)) +
            dotProduct (s k) (R.mulVecVec (b k) (s k)) +
            dotProduct (s k) (R.mulVecVec (s k) (b k))) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [inner_add_left, inner_add_left, ThirdOrderTensor.flatten_rankOne_inner, ThirdOrderTensor.flatten_rankOne_inner,
        ThirdOrderTensor.flatten_rankOne_inner]
    _ =
        ∑ k, (3 : ℝ) * dotProduct (b k) (R.mulVecVec (s k) (s k)) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [ThirdOrderTensor.IsSymmetric.dot_mulVecVec_eq hR (s k) (b k) (s k),
        ThirdOrderTensor.IsSymmetric.mulVecVec_comm hR (s k) (b k),
        ThirdOrderTensor.IsSymmetric.dot_mulVecVec_eq hR (s k) (b k) (s k)]
      ring
    _ = 3 * ∑ k, dotProduct (b k) (R.mulVecVec (s k) (s k)) := by
      rw [Finset.mul_sum]

/-- The coefficient-to-data linear map evaluates the symmetrized tensor combination at
the diagonal samples `(s i, s i)`. -/
@[expose] def interpolationLinearMap
    (s : Fin p → EuclideanSpace ℝ (Fin n)) :
    (Fin p → EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (Fin p → EuclideanSpace ℝ (Fin n)) where
  toFun := fun b i ↦ (combination s b).mulVecVec (s i) (s i)
  map_add' b c := by
    -- First rewrite coefficient addition through the tensor combination, then distribute the
    -- contraction over tensor addition.
    funext i
    have hcomb :
        combination s (b + c) =
          combination s b + combination s c :=
      (combinationLinearMap s).map_add b c
    rw [hcomb]
    exact ThirdOrderTensor.add_mulVecVec
      (combination s b) (combination s c) (s i) (s i)
  map_smul' r b := by
    -- Rewrite coefficient scaling through the tensor combination, then pull the scalar through
    -- the tensor contraction.
    funext i
    have hcomb :
        combination s (r • b) = r • combination s b :=
      (combinationLinearMap s).map_smul r b
    rw [hcomb]
    exact ThirdOrderTensor.smul_mulVecVec r (combination s b) (s i) (s i)

/-- Unfolding `CombinationInterpolates s a b` is the same as evaluating the
coefficient-to-data linear map at `b`. -/
theorem combinationInterpolates_iff
    (s a b : Fin p → EuclideanSpace ℝ (Fin n)) :
    CombinationInterpolates s a b ↔
      interpolationLinearMap s b = a := by
  constructor
  · intro h
    funext i
    exact h i
  · intro h i
    exact congrArg (fun f : Fin p → EuclideanSpace ℝ (Fin n) ↦ f i) h

/-- If the symmetrized tensor combination interpolates the
zero data, then the tensor itself vanishes. -/
private lemma combination_eq_zero_of_interpolates_zero
    (s b : Fin p → EuclideanSpace ℝ (Fin n))
    (hzero : CombinationInterpolates s 0 b) :
    combination s b = 0 := by
  let T := combination s b
  have hinner :
      inner ℝ (ThirdOrderTensor.flatten T) (ThirdOrderTensor.flatten T) = 0 := by
    -- Pair the tensor against itself and use the zero interpolation equations to kill each
    -- sample contribution.
    simpa [T] using
      calc
        inner ℝ (ThirdOrderTensor.flatten (combination s b))
            (ThirdOrderTensor.flatten T)
            =
            3 * ∑ k, dotProduct (b k) (T.mulVecVec (s k) (s k)) := by
              exact flatten_combination_inner s b
                (combination_isSymmetric s b)
        _ = 0 := by
          rw [show ∑ k, dotProduct (b k) (T.mulVecVec (s k) (s k)) = 0 by
            refine Finset.sum_eq_zero ?_
            intro k hk
            simp [T, hzero k]]
          ring
  have hflat : ThirdOrderTensor.flatten T = 0 := by
    exact (inner_self_eq_zero.mp hinner)
  exact ThirdOrderTensor.eq_zero_of_flatten_eq_zero hflat

/-- Evaluating the symmetrized tensor combination on the
Gram-inverse dual vectors recovers a single coefficient plus its scalar component along `s i`. -/
private lemma combination_mulVecVec_gramDualFamily
    (s b : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) (i : Fin p) :
    (combination s b).mulVecVec
        (gramDualFamily s i) (gramDualFamily s i) =
      b i + (2 * dotProduct (gramDualFamily s i) (b i)) • s i :=
  by
  let d : EuclideanSpace ℝ (Fin n) := gramDualFamily s i
  let F : Fin p → EuclideanSpace ℝ (Fin n) := fun k ↦
    (if i = k then 1 else 0) • b k +
      (dotProduct d (b k) * (if i = k then 1 else 0)) • s k +
      ((if i = k then 1 else 0) * dotProduct d (b k)) • s k
  have hdual : ∀ k : Fin p, dotProduct d (s k) = if i = k then 1 else 0 := by
    intro k
    simpa [d] using dotProduct_gramDualFamily s hlin i k
  -- Distribute the contraction across the finite sum and evaluate each rank-one summand at the
  -- Gram-inverse dual vector.
  calc
    (combination s b).mulVecVec d d
        =
        ∑ k, ((⟪b k, s k, s k⟫₃ : ThirdOrderTensor n).mulVecVec d d +
          (⟪s k, b k, s k⟫₃ : ThirdOrderTensor n).mulVecVec d d +
          (⟪s k, s k, b k⟫₃ : ThirdOrderTensor n).mulVecVec d d) := by
            simpa [combination, ThirdOrderTensor.add_mulVecVec] using
              (ThirdOrderTensor.sum_mulVecVec (Finset.univ : Finset (Fin p))
                (fun k : Fin p ↦
                  (⟪b k, s k, s k⟫₃ : ThirdOrderTensor n) +
                    ⟪s k, b k, s k⟫₃ + ⟪s k, s k, b k⟫₃)
                d d)
    _ = ∑ k, F k := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          rw [ThirdOrderTensor.rankOne_mulVecVec, ThirdOrderTensor.rankOne_mulVecVec, ThirdOrderTensor.rankOne_mulVecVec]
          rw [hdual k]
          by_cases hik : i = k
          · simp [F, hik]
          · simp [F, hik]
    _ = F i := by
          refine Finset.sum_eq_single i ?_ ?_
          · intro k hk hki
            dsimp [F]
            split_ifs with hik
            · exact (hki hik.symm).elim
            · simp
          · simp [F]
    _ = b i + dotProduct d (b i) • s i + dotProduct d (b i) • s i := by
          simp [F]
    _ = b i + (2 * dotProduct d (b i)) • s i := by
          rw [add_assoc, ← two_smul ℝ (dotProduct d (b i) • s i)]
          simp [smul_smul]

/-- A zero symmetrized tensor combination has zero
coefficients, recovered from the Gram-inverse dual family. -/
private lemma coeff_eq_zero_of_combination_eq_zero
    (s b : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s)
    (hT : combination s b = 0) :
    b = 0 :=
  by
  funext i
  let d : EuclideanSpace ℝ (Fin n) := gramDualFamily s i
  let β : ℝ := dotProduct d (b i)
  have hEvalZero :
      (combination s b).mulVecVec d d = 0 := by
    -- Evaluating the zero tensor at the dual pair shows that the explicit combination vanishes
    -- there as well.
    have hZeroTensorEval : (0 : ThirdOrderTensor n).mulVecVec d d = 0 := by
      ext l
      simp [ThirdOrderTensor.mulVecVec_apply_eq_sum]
    calc
      (combination s b).mulVecVec d d = (0 : ThirdOrderTensor n).mulVecVec d d := by
        exact congrArg (fun T : ThirdOrderTensor n ↦ T.mulVecVec d d) hT
      _ = 0 := hZeroTensorEval
  have hMain : b i + (2 * β) • s i = 0 := by
    -- The dual-family evaluation formula isolates the `i`-th coefficient up to its scalar
    -- component along `s i`.
    calc
      b i + (2 * β) • s i =
          (combination s b).mulVecVec d d := by
            symm
            simpa [d, β] using combination_mulVecVec_gramDualFamily s b hlin i
      _ = 0 := hEvalZero
  have hβEq : β + 2 * β = 0 := by
    -- Pairing the previous identity with the same dual vector turns the vector equation into a
    -- scalar equation for the remaining component `β`.
    simpa [β, d, dotProduct_add, dotProduct_smul, dotProduct_gramDualFamily, hlin,
      mul_assoc, mul_left_comm, mul_comm] using
      congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ dotProduct d x) hMain
  have hβZero : β = 0 := by linarith
  -- Once the scalar component vanishes, the recovered coefficient itself must be zero.
  simp [hβZero] at hMain
  simpa using hMain

/-- The coefficient-to-data linear map is injective for a
linearly independent sample family. -/
lemma interpolationLinearMap_injective
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) :
    Function.Injective (interpolationLinearMap s) := by
  intro b c hbc
  have hsub :
      interpolationLinearMap s (b - c) = 0 := by
    rw [LinearMap.map_sub, hbc, sub_self]
  have hzeroInterp : CombinationInterpolates s 0 (b - c) :=
    (combinationInterpolates_iff s 0 (b - c)).2 hsub
  have hcombZero :
      combination s (b - c) = 0 :=
    combination_eq_zero_of_interpolates_zero s (b - c) hzeroInterp
  have hcoeffZero :
      b - c = 0 :=
    coeff_eq_zero_of_combination_eq_zero s (b - c) hlin hcombZero
  exact sub_eq_zero.mp hcoeffZero

/-- Under linear independence, the interpolation linear map
is a linear equivalence, so the coefficient family is determined explicitly by the data `a`. -/
@[expose] def interpolationLinearEquiv
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) :
    (Fin p → EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] (Fin p → EuclideanSpace ℝ (Fin n)) :=
  (interpolationLinearMap s).linearEquivOfInjective
    (interpolationLinearMap_injective s hlin) rfl

/-- Under linear independence, the symmetric coefficient
family satisfying the interpolation equations is unique. -/
theorem existsUnique_combinationInterpolates
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) :
    ∃! b : Fin p → EuclideanSpace ℝ (Fin n), CombinationInterpolates s a b := by
  let e : (Fin p → EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] (Fin p → EuclideanSpace ℝ (Fin n)) :=
    interpolationLinearEquiv s hlin
  refine ⟨e.symm a, ?_, ?_⟩
  · -- The chosen coefficients interpolate `a` because the linear equivalence is inverse to `L`.
    exact (combinationInterpolates_iff s a (e.symm a)).2 (e.apply_symm_apply a)
  · intro b hb
    -- Any other interpolating family has the same image under the linear equivalence, hence it
    -- must coincide with the chosen one.
    have hb' : e b = a := by
      change interpolationLinearMap s b = a
      exact (combinationInterpolates_iff s a b).1 hb
    exact e.injective (hb'.trans (e.apply_symm_apply a).symm)

/-- For linearly independent sites, synthesizing the unique interpolating coefficients
minimizes the full Frobenius norm over the symmetric feasible set. -/
theorem combination_isMinOnFeasibleSet
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) :
    let b := Classical.choose (existsUnique_combinationInterpolates s a hlin)
    IsMinOn (fun T ↦ T.fullFrobeniusNorm) (feasibleSet s a)
      (combination s b) := by
  let b : Fin p → EuclideanSpace ℝ (Fin n) :=
    Classical.choose (existsUnique_combinationInterpolates s a hlin)
  let Tc : ThirdOrderTensor n := combination s b
  have hTcInterp : CombinationInterpolates s a b :=
    (Classical.choose_spec (existsUnique_combinationInterpolates s a hlin)).1
  have hTcFeasible : Tc ∈ feasibleSet s a := by
    -- The canonical coefficient family is feasible because its symmetrized tensor interpolates `a`
    -- and symmetry is automatic.
    exact (combination_mem_feasibleSet_iff s a b).2 hTcInterp
  rw [isMinOn_iff]
  intro T hT
  let R : ThirdOrderTensor n := T - Tc
  have hTsymm : T.IsSymmetric := (mem_feasibleSet_iff s a T).1 hT |>.1
  have hTInterp : ThirdOrderTensor.Interpolates s a T :=
    (mem_feasibleSet_iff s a T).1 hT |>.2
  have hRsymm : R.IsSymmetric := by
    -- Subtract the canonical feasible tensor from a symmetric feasible tensor so
    -- the residual remains in the symmetric subspace where the orthogonality identity applies.
    rcases (ThirdOrderTensor.isSymmetric_iff_adjacent_transpositions T).1 hTsymm with ⟨hT01, hT12⟩
    rcases (ThirdOrderTensor.isSymmetric_iff_adjacent_transpositions Tc).1
      (combination_isSymmetric s b) with ⟨hTc01, hTc12⟩
    rw [ThirdOrderTensor.isSymmetric_iff_adjacent_transpositions]
    refine ⟨?_, ?_⟩
    · intro i j k
      simp [R, hT01 i j k, hTc01 i j k]
    · intro i j k
      simp [R, hT12 i j k, hTc12 i j k]
  have horth :
      inner ℝ (ThirdOrderTensor.flatten Tc) (ThirdOrderTensor.flatten R) = 0 := by
    -- The residual interpolation values vanish, so the symmetric inner-product identity collapses
    -- to zero.
    calc
      inner ℝ (ThirdOrderTensor.flatten Tc) (ThirdOrderTensor.flatten R)
          = 3 * ∑ k, dotProduct (b k) (R.mulVecVec (s k) (s k)) := by
              simpa [Tc] using
                flatten_combination_inner s b hRsymm
      _ = 0 := by
        rw [show ∑ k, dotProduct (b k) (R.mulVecVec (s k) (s k)) = 0 by
          refine Finset.sum_eq_zero ?_
          intro k hk
          have hResidual :
              R.mulVecVec (s k) (s k) = 0 := by
            calc
              R.mulVecVec (s k) (s k) = T.mulVecVec (s k) (s k) - Tc.mulVecVec (s k) (s k) := by
                simpa [R] using ThirdOrderTensor.sub_mulVecVec T Tc (s k) (s k)
              _ = a k - a k := by
                rw [hTInterp k, hTcInterp k]
              _ = 0 := sub_self _
          simp [hResidual]]
        ring
  have hflatten_add :
      ThirdOrderTensor.flatten T = ThirdOrderTensor.flatten Tc + ThirdOrderTensor.flatten R := by
    -- Rewrite flattening through `R = T - Tc` before invoking Pythagoras.
    have hflatten_sub' :
        ThirdOrderTensor.flatten R =
          ThirdOrderTensor.flatten T - ThirdOrderTensor.flatten Tc := by
      simpa [R] using ThirdOrderTensor.flatten_sub T Tc
    calc
      ThirdOrderTensor.flatten T =
          ThirdOrderTensor.flatten Tc +
            (ThirdOrderTensor.flatten T - ThirdOrderTensor.flatten Tc) := by
        simp [sub_eq_add_neg, add_left_comm]
      _ = ThirdOrderTensor.flatten Tc + ThirdOrderTensor.flatten R := by
        rw [hflatten_sub'.symm]
  have hpyth :
      ‖ThirdOrderTensor.flatten Tc + ThirdOrderTensor.flatten R‖ *
          ‖ThirdOrderTensor.flatten Tc + ThirdOrderTensor.flatten R‖ =
        ‖ThirdOrderTensor.flatten Tc‖ * ‖ThirdOrderTensor.flatten Tc‖ +
          ‖ThirdOrderTensor.flatten R‖ * ‖ThirdOrderTensor.flatten R‖ := by
    -- Orthogonality gives the Pythagorean identity in the flattened Hilbert space.
    exact norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have hmul_le :
      ‖ThirdOrderTensor.flatten Tc‖ * ‖ThirdOrderTensor.flatten Tc‖ ≤
        ‖ThirdOrderTensor.flatten T‖ * ‖ThirdOrderTensor.flatten T‖ := by
    -- The residual norm contributes a nonnegative term, so the candidate norm square is minimal.
    calc
      ‖ThirdOrderTensor.flatten Tc‖ * ‖ThirdOrderTensor.flatten Tc‖ ≤
          ‖ThirdOrderTensor.flatten Tc‖ * ‖ThirdOrderTensor.flatten Tc‖ +
            ‖ThirdOrderTensor.flatten R‖ * ‖ThirdOrderTensor.flatten R‖ := by
        exact le_add_of_nonneg_right (mul_self_nonneg ‖ThirdOrderTensor.flatten R‖)
      _ = ‖ThirdOrderTensor.flatten Tc + ThirdOrderTensor.flatten R‖ *
            ‖ThirdOrderTensor.flatten Tc + ThirdOrderTensor.flatten R‖ := by
        symm
        exact hpyth
      _ = ‖ThirdOrderTensor.flatten T‖ * ‖ThirdOrderTensor.flatten T‖ := by
        rw [← hflatten_add]
  have hnorm_flat :
      ‖ThirdOrderTensor.flatten Tc‖ ≤ ‖ThirdOrderTensor.flatten T‖ := by
    -- Since both norms are nonnegative reals, the squared inequality descends to the norms.
    have habs :
        |‖ThirdOrderTensor.flatten Tc‖| ≤ |‖ThirdOrderTensor.flatten T‖| :=
      (abs_le_iff_mul_self_le).2 hmul_le
    simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using habs
  -- Rewrite the flattened Hilbert-space inequality back to the stated Frobenius norm objective.
  calc
    Tc.fullFrobeniusNorm = ‖ThirdOrderTensor.flatten Tc‖ :=
      ThirdOrderTensor.fullFrobeniusNorm_eq_flatten_norm Tc
    _ ≤ ‖ThirdOrderTensor.flatten T‖ := hnorm_flat
    _ = T.fullFrobeniusNorm := by
      symm
      exact ThirdOrderTensor.fullFrobeniusNorm_eq_flatten_norm T

/-- For linearly independent sites, there is a unique symmetric interpolant of the
data with minimum full Frobenius norm. -/
theorem existsUnique_isLeastNormSolution
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) :
    ∃! T : ThirdOrderTensor n, IsLeastNormSolution s a T := by
  let b : Fin p → EuclideanSpace ℝ (Fin n) :=
    Classical.choose (existsUnique_combinationInterpolates s a hlin)
  let Tc : ThirdOrderTensor n := combination s b
  have hTcInterp : CombinationInterpolates s a b :=
    (Classical.choose_spec (existsUnique_combinationInterpolates s a hlin)).1
  have hTcSol : IsLeastNormSolution s a Tc := by
    -- The canonical coefficient family is feasible, and the orthogonality/Pythagoras argument
    -- already proves that its symmetrized tensor is least norm on the feasible set.
    refine ⟨(combination_mem_feasibleSet_iff s a b).2 hTcInterp, ?_⟩
    simpa [b, Tc] using combination_isMinOnFeasibleSet s a hlin
  refine ⟨Tc, hTcSol, ?_⟩
  intro T hT
  let R : ThirdOrderTensor n := T - Tc
  have hTsymm : T.IsSymmetric :=
    (mem_feasibleSet_iff s a T).1 hT.mem_feasibleSet |>.1
  have hTInterp : ThirdOrderTensor.Interpolates s a T :=
    (mem_feasibleSet_iff s a T).1 hT.mem_feasibleSet |>.2
  have hRsymm : R.IsSymmetric := by
    -- Compare an arbitrary minimizer to the canonical one by working with their
    -- symmetric residual `R = T - Tc`.
    rcases (ThirdOrderTensor.isSymmetric_iff_adjacent_transpositions T).1 hTsymm with ⟨hT01, hT12⟩
    rcases (ThirdOrderTensor.isSymmetric_iff_adjacent_transpositions Tc).1
      ((mem_feasibleSet_iff s a Tc).1 hTcSol.mem_feasibleSet |>.1) with
      ⟨hTc01, hTc12⟩
    rw [ThirdOrderTensor.isSymmetric_iff_adjacent_transpositions]
    refine ⟨?_, ?_⟩
    · intro i j k
      simp [R, hT01 i j k, hTc01 i j k]
    · intro i j k
      simp [R, hT12 i j k, hTc12 i j k]
  have horth :
      inner ℝ (ThirdOrderTensor.flatten Tc) (ThirdOrderTensor.flatten R) = 0 := by
    -- Both tensors interpolate the same data, so the symmetric residual contributes zero at every
    -- sample site in the orthogonality identity.
    calc
      inner ℝ (ThirdOrderTensor.flatten Tc) (ThirdOrderTensor.flatten R)
          = 3 * ∑ k, dotProduct (b k) (R.mulVecVec (s k) (s k)) := by
              simpa [Tc] using
                flatten_combination_inner s b hRsymm
      _ = 0 := by
        rw [show ∑ k, dotProduct (b k) (R.mulVecVec (s k) (s k)) = 0 by
          refine Finset.sum_eq_zero ?_
          intro k hk
          have hResidual :
              R.mulVecVec (s k) (s k) = 0 := by
            calc
              R.mulVecVec (s k) (s k) = T.mulVecVec (s k) (s k) - Tc.mulVecVec (s k) (s k) := by
                simpa [R] using ThirdOrderTensor.sub_mulVecVec T Tc (s k) (s k)
              _ = a k - a k := by
                rw [hTInterp k, hTcInterp k]
              _ = 0 := sub_self _
          simp [hResidual]]
        ring
  have hflatten_add :
      ThirdOrderTensor.flatten T = ThirdOrderTensor.flatten Tc + ThirdOrderTensor.flatten R := by
    -- Rewrite flattening through subtraction before applying the Hilbert-space Pythagoras identity.
    have hflatten_sub' :
        ThirdOrderTensor.flatten R =
          ThirdOrderTensor.flatten T - ThirdOrderTensor.flatten Tc := by
      simpa [R] using ThirdOrderTensor.flatten_sub T Tc
    calc
      ThirdOrderTensor.flatten T =
          ThirdOrderTensor.flatten Tc +
            (ThirdOrderTensor.flatten T - ThirdOrderTensor.flatten Tc) := by
        simp [sub_eq_add_neg, add_left_comm]
      _ = ThirdOrderTensor.flatten Tc + ThirdOrderTensor.flatten R := by
        rw [hflatten_sub'.symm]
  have hpyth :
      ‖ThirdOrderTensor.flatten Tc + ThirdOrderTensor.flatten R‖ *
          ‖ThirdOrderTensor.flatten Tc + ThirdOrderTensor.flatten R‖ =
        ‖ThirdOrderTensor.flatten Tc‖ * ‖ThirdOrderTensor.flatten Tc‖ +
          ‖ThirdOrderTensor.flatten R‖ * ‖ThirdOrderTensor.flatten R‖ := by
    -- Orthogonality upgrades the residual decomposition to a Pythagoras identity.
    exact norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have hnormEq :
      Tc.fullFrobeniusNorm = T.fullFrobeniusNorm := by
    have hTcMin := hTcSol.isMinOn
    have hTMin := hT.isMinOn
    rw [isMinOn_iff] at hTcMin hTMin
    apply le_antisymm
    · exact hTcMin T hT.mem_feasibleSet
    · exact hTMin Tc hTcSol.mem_feasibleSet
  have hnormFlatEq :
      ‖ThirdOrderTensor.flatten Tc‖ = ‖ThirdOrderTensor.flatten T‖ := by
    simpa [ThirdOrderTensor.fullFrobeniusNorm_eq_flatten_norm] using hnormEq
  have hpyth' :
      ‖ThirdOrderTensor.flatten T‖ * ‖ThirdOrderTensor.flatten T‖ =
        ‖ThirdOrderTensor.flatten Tc‖ * ‖ThirdOrderTensor.flatten Tc‖ +
          ‖ThirdOrderTensor.flatten R‖ * ‖ThirdOrderTensor.flatten R‖ := by
    simpa [hflatten_add] using hpyth
  have hRnormSq :
      ‖ThirdOrderTensor.flatten R‖ * ‖ThirdOrderTensor.flatten R‖ = 0 := by
    have hEq :
        ‖ThirdOrderTensor.flatten Tc‖ * ‖ThirdOrderTensor.flatten Tc‖ +
          ‖ThirdOrderTensor.flatten R‖ * ‖ThirdOrderTensor.flatten R‖ =
        ‖ThirdOrderTensor.flatten Tc‖ * ‖ThirdOrderTensor.flatten Tc‖ := by
      simpa [hnormFlatEq] using hpyth'.symm
    exact add_eq_left.mp hEq
  have hRflatZero : ThirdOrderTensor.flatten R = 0 := by
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hRnormSq)
  have hRzero : R = 0 := ThirdOrderTensor.eq_zero_of_flatten_eq_zero hRflatZero
  exact sub_eq_zero.mp (by simpa [R] using hRzero)

/-- Under `LinearIndependent ℝ s`, there exists a symmetric least-Frobenius-norm solution of the
interpolation problem. -/
theorem exists_isLeastNormSolution
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) :
    ∃ T : ThirdOrderTensor n, IsLeastNormSolution s a T :=
  ExistsUnique.exists <| existsUnique_isLeastNormSolution s a hlin

/-- The canonical symmetrized coefficient family, recovered explicitly from the interpolation
linear equivalence under `LinearIndependent ℝ s`. -/
@[expose] def leastNormCoefficients
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) :
    Fin p → EuclideanSpace ℝ (Fin n) :=
  (interpolationLinearEquiv s hlin).symm a

/-- The explicit symmetric tensor built from
`leastNormCoefficients s a hlin`. -/
@[expose] def leastNormSolution
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) : ThirdOrderTensor n :=
  combination s (leastNormCoefficients s a hlin)

/-- The canonical least-norm tensor is the symmetrized combination of the inverse
interpolation coefficients. -/
theorem leastNormSolution_eq_combination
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) :
    leastNormSolution s a hlin =
      combination s (leastNormCoefficients s a hlin) :=
  rfl

/-- For linearly independent sites `s` and data `a`, the explicit tensor is the
symmetrized combination of the inverse interpolation coefficients. It interpolates `a`
at the diagonal samples and minimizes the full Frobenius norm among symmetric interpolants. -/
theorem leastNormSolution_spec
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) :
    leastNormSolution s a hlin =
        combination s (leastNormCoefficients s a hlin) ∧
      IsLeastNormSolution s a
        (leastNormSolution s a hlin) :=
  by
  let b : Fin p → EuclideanSpace ℝ (Fin n) := leastNormCoefficients s a hlin
  let bChoice : Fin p → EuclideanSpace ℝ (Fin n) :=
    Classical.choose (existsUnique_combinationInterpolates s a hlin)
  have hbInterp : CombinationInterpolates s a b := by
    -- The explicit coefficients are the inverse image of the data under the interpolation linear
    -- equivalence.
    exact (combinationInterpolates_iff s a b).2 <|
      by
        change (interpolationLinearEquiv s hlin) b = a
        exact
          (interpolationLinearEquiv s hlin).apply_symm_apply a
  have hbChoiceInterp : CombinationInterpolates s a bChoice :=
    (Classical.choose_spec (existsUnique_combinationInterpolates s a hlin)).1
  have hbChoiceEq : bChoice = b := by
    -- The interpolation equations determine the coefficient family uniquely, so the choose-based
    -- witness agrees with the explicit linear-equivalence coefficients.
    exact ExistsUnique.unique
      (existsUnique_combinationInterpolates s a hlin)
      hbChoiceInterp hbInterp
  have hMinChoice :
      IsMinOn (fun T ↦ T.fullFrobeniusNorm) (feasibleSet s a)
        (combination s bChoice) := by
    -- The earlier least-norm theorem already proves minimality for the unique interpolating
    -- coefficient family returned by `Classical.choose`.
    simpa [bChoice] using combination_isMinOnFeasibleSet s a hlin
  have hMin :
      IsMinOn (fun T ↦ T.fullFrobeniusNorm) (feasibleSet s a)
        (combination s b) := by
    -- Rewriting by coefficient uniqueness transports the choose-based minimality statement to the
    -- explicit coefficient family.
    simpa [hbChoiceEq] using hMinChoice
  have hFeasible :
      combination s b ∈ feasibleSet s a := by
    -- The explicit coefficients interpolate the data, and symmetry of the tensor combination is
    -- automatic.
    exact (combination_mem_feasibleSet_iff s a b).2 hbInterp
  refine ⟨leastNormSolution_eq_combination s a hlin, ?_⟩
  -- Assemble feasibility and minimality for the explicit tensor built from the explicit
  -- coefficient family.
  simpa [leastNormSolution, b] using
    (show IsLeastNormSolution s a (combination s b) from
      ⟨hFeasible, hMin⟩)

/-- The canonical symmetric least-Frobenius-norm solution is feasible for the symmetric
interpolation problem. -/
theorem leastNormSolution_mem_feasibleSet
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) :
    leastNormSolution s a hlin ∈ feasibleSet s a :=
  (leastNormSolution_spec s a hlin).2.mem_feasibleSet

/-- The canonical symmetric least-Frobenius-norm solution minimizes the Frobenius norm on the
symmetric feasible set. -/
theorem leastNormSolution_isMinOn
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) :
    IsMinOn (fun U ↦ U.fullFrobeniusNorm) (feasibleSet s a)
      (leastNormSolution s a hlin) :=
  (leastNormSolution_spec s a hlin).2.isMinOn

/-- The canonical symmetric least-Frobenius-norm solution is symmetric. -/
theorem leastNormSolution_isSymmetric
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) :
    (leastNormSolution s a hlin).IsSymmetric :=
  ((mem_feasibleSet_iff s a _).1 <|
    leastNormSolution_mem_feasibleSet s a hlin).1

/-- The canonical symmetric least-Frobenius-norm solution interpolates the prescribed data on the
sites `s`. -/
theorem leastNormSolution_interpolates
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) :
    ThirdOrderTensor.Interpolates s a (leastNormSolution s a hlin) :=
  ((mem_feasibleSet_iff s a _).1 <|
    leastNormSolution_mem_feasibleSet s a hlin).2

/-- For linearly independent sites, two symmetric interpolants minimizing the full
Frobenius norm coincide. -/
theorem eq_of_isLeastNormSolution
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s)
    {T U : ThirdOrderTensor n}
    (hT : IsLeastNormSolution s a T)
    (hU : IsLeastNormSolution s a U) :
    T = U :=
  (existsUnique_isLeastNormSolution s a hlin).unique hT hU

namespace IsLeastNormSolution

/-- For linearly independent sites, any symmetric least-Frobenius-norm interpolant
agrees with the tensor synthesized from the inverse interpolation coefficients. -/
theorem eq_solution
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s)
    {T : ThirdOrderTensor n} (hT : IsLeastNormSolution s a T) :
    T = leastNormSolution s a hlin :=
  (existsUnique_isLeastNormSolution s a hlin).unique hT
    (leastNormSolution_spec s a hlin).2

end IsLeastNormSolution

/-- The canonical symmetric least-Frobenius-norm solution has a unique symmetrized coefficient
family satisfying the interpolation conditions. -/
theorem existsUnique_leastNormCoefficients
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) :
    ∃! b : Fin p → EuclideanSpace ℝ (Fin n),
      leastNormSolution s a hlin = combination s b ∧
        CombinationInterpolates s a b :=
  by
    refine ⟨leastNormCoefficients s a hlin, ?_, ?_⟩
    · refine ⟨leastNormSolution_eq_combination s a hlin, ?_⟩
      exact
        (combinationInterpolates_iff s a
          (leastNormCoefficients s a hlin)).2
          (by
            change
              (interpolationLinearEquiv s hlin)
                  (leastNormCoefficients s a hlin) = a
            exact
              (interpolationLinearEquiv s hlin).apply_symm_apply a)
    intro b hb
    exact (existsUnique_combinationInterpolates s a hlin).unique hb.2
      (by
        exact
          (combinationInterpolates_iff s a
            (leastNormCoefficients s a hlin)).2
            (by
              change
                (interpolationLinearEquiv s hlin)
                    (leastNormCoefficients s a hlin) = a
              exact
                (interpolationLinearEquiv s hlin).apply_symm_apply a))

/-- The inverse interpolation coefficients represent the canonical least-norm tensor
and satisfy the diagonal interpolation equations. -/
theorem leastNormCoefficients_spec
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) :
    leastNormSolution s a hlin =
        combination s (leastNormCoefficients s a hlin) ∧
      CombinationInterpolates s a
        (leastNormCoefficients s a hlin) := by
  refine ⟨leastNormSolution_eq_combination s a hlin, ?_⟩
  exact
    (combinationInterpolates_iff s a
      (leastNormCoefficients s a hlin)).2
      (by
        change
          (interpolationLinearEquiv s hlin)
              (leastNormCoefficients s a hlin) = a
        exact
          (interpolationLinearEquiv s hlin).apply_symm_apply a)

/-- The canonical symmetric coefficient family satisfies the interpolation conditions
`Tc (s i) (s i) = a i`. -/
theorem leastNormCoefficients_interpolates
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) :
    CombinationInterpolates s a
      (leastNormCoefficients s a hlin) :=
  (leastNormCoefficients_spec s a hlin).2

namespace leastNormCoefficients

/-- Any symmetrized coefficient family representing the canonical least-norm tensor and
satisfying the interpolation conditions coincides with the canonical coefficient family. -/
theorem eq_of_eq_combination_and_interpolates
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s)
    {b : Fin p → EuclideanSpace ℝ (Fin n)}
    (hb₁ :
      leastNormSolution s a hlin = combination s b)
    (hb₂ : CombinationInterpolates s a b) :
    b = leastNormCoefficients s a hlin :=
  (existsUnique_leastNormCoefficients s a hlin).unique
    ⟨hb₁, hb₂⟩ (leastNormCoefficients_spec s a hlin)

end leastNormCoefficients

namespace IsLeastNormSolution

/-- Under `LinearIndependent ℝ s`, a symmetric least-norm solution has a unique symmetrized
coefficient family satisfying the interpolation conditions. -/
theorem existsUnique_coefficients
    {s a : Fin p → EuclideanSpace ℝ (Fin n)} (hlin : LinearIndependent ℝ s)
    {T : ThirdOrderTensor n} (hT : IsLeastNormSolution s a T) :
    ∃! b : Fin p → EuclideanSpace ℝ (Fin n),
      T = combination s b ∧
        CombinationInterpolates s a b := by
  refine ⟨leastNormCoefficients s a hlin, ?_, ?_⟩
  · refine ⟨?_, leastNormCoefficients_interpolates s a hlin⟩
    rw [IsLeastNormSolution.eq_solution s a hlin hT]
    exact leastNormSolution_eq_combination s a hlin
  · intro b hb
    apply leastNormCoefficients.eq_of_eq_combination_and_interpolates
      s a hlin
    · calc
        leastNormSolution s a hlin = T :=
          (IsLeastNormSolution.eq_solution s a hlin hT).symm
        _ = combination s b := hb.1
    · exact hb.2

end IsLeastNormSolution

end ThirdOrderTensor.SymmetricInterpolation
