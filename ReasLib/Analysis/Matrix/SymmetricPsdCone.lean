/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.SymmetricFrobenius
public import ReasLib.Analysis.Matrix.PosSemidefCone
public import ReasLib.LinearAlgebra.Matrix.PosSemidef.Trace
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Positive semidefinite cones in the Frobenius space of real symmetric matrices -/

@[expose] public section

open scoped BigOperators Matrix MatrixOrder

namespace RealSymmetricMatrixSpace

variable {n : ℕ}

/-- The real symmetric matrices, with the identity-induced Frobenius geometry. -/
abbrev Space (n : ℕ) : Type :=
  ↥(selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))

/-- The rank-one matrix `u uᵀ` is symmetric. -/
lemma isSymm_vecMulVec_self (u : Fin n → ℝ) :
    (Matrix.vecMulVec u u).IsSymm := by
  -- Each entry is `u i * u j`, so commutativity swaps the indices.
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- The canonical symmetric rank-one generator `u uᵀ`. -/
def rankOne (u : Fin n → ℝ) : Space n :=
  ⟨Matrix.vecMulVec u u, mem_iff_isSymm.mpr (isSymm_vecMulVec_self u)⟩

/-- Multiplying by the rank-one matrix `u uᵀ` and taking the trace
recovers the quadratic form `uᵀ X u`. -/
lemma trace_mul_rankOne
    (u : Fin n → ℝ) (X : Space n) :
    Matrix.trace (X.1 * Matrix.vecMulVec u u) = u ⬝ᵥ (X.1 *ᵥ u) := by
  -- Push the rank-one factor through the matrix product so `trace_vecMulVec` applies directly.
  calc
    Matrix.trace (X.1 * Matrix.vecMulVec u u)
        = Matrix.trace (Matrix.vecMulVec (X.1 *ᵥ u) u) := by
            rw [Matrix.mul_vecMulVec]
    _ = (X.1 *ᵥ u) ⬝ᵥ u := by
          rw [Matrix.trace_vecMulVec]
    _ = u ⬝ᵥ (X.1 *ᵥ u) := by
          rw [dotProduct_comm]

/-- The inherited Frobenius inner product on `Space n` evaluates
against a rank-one generator as the corresponding quadratic form. -/
lemma inner_rankOne
    (u : Fin n → ℝ) (X : Space n) :
    inner ℝ (rankOne u) X = u ⬝ᵥ (X.1 *ᵥ u) := by
  -- Move from the subtype inner product to the ambient matrix pairing, then collapse the
  -- Frobenius trace formula against the symmetric rank-one matrix.
  change Matrix.trace (X.1 * 1 * (Matrix.vecMulVec u u)ᴴ) = _
  calc
    Matrix.trace ((X : Matrix (Fin n) (Fin n) ℝ) * 1 * (Matrix.vecMulVec u u)ᴴ)
        = Matrix.trace (X.1 * Matrix.vecMulVec u u) := by
            rw [Matrix.mul_one, Matrix.conjTranspose_vecMulVec]
            simp
    _ = u ⬝ᵥ (X.1 *ᵥ u) := trace_mul_rankOne u X

/-- The PSD cone on symmetric matrices packaged as the inner dual of the
rank-one generators. -/
noncomputable def psdCone (n : ℕ) :
    ProperCone ℝ (Space n) :=
  ProperCone.innerDual (Set.range rankOne)

/-- Membership in the symmetric inner-dual cone is exactly positive
semidefiniteness of the underlying symmetric matrix. -/
lemma mem_psdCone_iff
    (X : Space n) :
    X ∈ psdCone n ↔ X.1.PosSemidef := by
  constructor
  · intro hX
    -- Rewrite inner-dual membership into quadratic-form nonnegativity on all rank-one generators.
    have hsymm : X.1.IsSymm := mem_iff_isSymm.mp X.2
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · exact Matrix.IsHermitian.ext fun i j => by simpa using hsymm.apply i j
    · intro u
      have hmem : rankOne u ∈ (Set.range rankOne : Set (Space n)) :=
        ⟨u, rfl⟩
      have hu :
          0 ≤ inner ℝ (rankOne u) X := by
        exact (ProperCone.mem_innerDual.mp (by simpa [psdCone] using hX)) hmem
      rw [inner_rankOne] at hu
      exact hu
  · intro hX
    -- Positive semidefiniteness gives nonnegative pairing with each rank-one generator.
    rw [psdCone, ProperCone.mem_innerDual]
    intro Y hY
    rcases hY with ⟨u, rfl⟩
    rw [inner_rankOne]
    exact hX.dotProduct_mulVec_nonneg u

/-- The homogenized domain cone combines symmetric PSD matrices with a
nonnegative scalar coordinate. -/
noncomputable def psdScalarCone (n : ℕ) : ProperCone ℝ (Space n × ℝ) :=
  { toSubmodule :=
      { carrier := {p | p.1.1.PosSemidef ∧ 0 ≤ p.2}
        zero_mem' := by
          constructor
          · simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin n) (Fin n) ℝ).PosSemidef)
          · simp
        add_mem' := by
          intro x y hx hy
          constructor
          · exact hx.1.add hy.1
          · simpa using add_nonneg hx.2 hy.2
        smul_mem' := by
          intro a x hx
          constructor
          · exact hx.1.smul a.2
          · exact smul_nonneg a.2 hx.2 }
    isClosed' := by
      have hMatrix : IsClosed {X : Space n | X.1.PosSemidef} := by
        -- The symmetric PSD cone is already closed; this line just rewrites its carrier set.
        have hEq : ({X : Space n | X.1.PosSemidef} : Set (Space n)) = psdCone n := by
          ext X
          exact (mem_psdCone_iff X).symm
        rw [hEq]
        exact (psdCone n).isClosed
      have hScalar : IsClosed {τ : ℝ | 0 ≤ τ} := isClosed_Ici
      simpa [Set.preimage, Set.ofPred_and]
        using (hMatrix.preimage continuous_fst).inter (hScalar.preimage continuous_snd) }

/-- Membership in the homogenized cone is exactly PSD together with a
nonnegative scale. -/
lemma mem_psdScalarCone_iff
    (X : Space n) (τ : ℝ) :
    (X, τ) ∈ psdScalarCone n ↔ X.1.PosSemidef ∧ 0 ≤ τ := by
  -- The product-cone packaging is only a thin wrapper around the two component memberships.
  rfl

/-- The inherited Frobenius inner product on `Space n` is the trace
pairing of the underlying symmetric matrices. -/
lemma inner_eq_trace_mul
    (X Y : Space n) :
    inner ℝ X Y = Matrix.trace (Y.1 * X.1) := by
  -- Rewrite the subtype inner product back to the ambient Frobenius pairing.
  have hconj : ((X : Matrix (Fin n) (Fin n) ℝ)ᴴ) = X.1 := by
    ext i j
    simpa using ((mem_iff_isSymm.mp X.2).apply j i).symm
  change Matrix.trace (Y.1 * 1 * X.1ᴴ) = _
  calc
    Matrix.trace ((Y : Matrix (Fin n) (Fin n) ℝ) * 1 * (X : Matrix (Fin n) (Fin n) ℝ)ᴴ)
        = Matrix.trace (Y.1 * X.1) := by
            rw [Matrix.mul_one, hconj]

/-- Two symmetric PSD matrices have nonnegative Frobenius pairing. -/
lemma inner_nonneg_of_posSemidef
    {X Y : Space n} (hX : X.1.PosSemidef) (hY : Y.1.PosSemidef) :
    0 ≤ inner ℝ X Y := by
  -- Reduce the subtype inner product to the ambient trace pairing and reuse the PSD trace lemma.
  rw [inner_eq_trace_mul]
  exact Matrix.PosSemidef.trace_mul_nonneg hY hX

/-- Each symmetric rank-one generator lies in the PSD cone. -/
lemma rankOne_mem_psdCone
    (u : Fin n → ℝ) :
    rankOne u ∈ psdCone n := by
  -- The rank-one generator is PSD because it is `u uᵀ`.
  rw [mem_psdCone_iff]
  simpa [rankOne] using Matrix.posSemidef_vecMulVec_self_star u

/-- The homogenized PSD-and-scale cone on the `WithLp 2` product space
used by cone separation. -/
noncomputable def psdScalarConeL2 (n : ℕ) :
    ProperCone ℝ (WithLp 2 (Space n × ℝ)) :=
  { toSubmodule :=
      { carrier := {p | p.fst.1.PosSemidef ∧ 0 ≤ p.snd}
        zero_mem' := by
          constructor
          · simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin n) (Fin n) ℝ).PosSemidef)
          · simp
        add_mem' := by
          intro x y hx hy
          constructor
          · exact hx.1.add hy.1
          · simpa using add_nonneg hx.2 hy.2
        smul_mem' := by
          intro a x hx
          constructor
          · exact hx.1.smul a.2
          · exact smul_nonneg a.2 hx.2 }
    isClosed' := by
      have hMatrix : IsClosed {X : Space n | X.1.PosSemidef} := by
        -- The symmetric PSD cone is already closed; this line only rewrites its carrier set.
        have hEq : ({X : Space n | X.1.PosSemidef} : Set (Space n)) = psdCone n := by
          ext X
          exact (mem_psdCone_iff X).symm
        rw [hEq]
        exact (psdCone n).isClosed
      have hScalar : IsClosed {τ : ℝ | 0 ≤ τ} := isClosed_Ici
      simpa [Set.preimage, Set.ofPred_and]
        using (hMatrix.preimage (WithLp.fstL 2 ℝ (Space n) ℝ).continuous).inter
          (hScalar.preimage (WithLp.sndL 2 ℝ (Space n) ℝ).continuous) }

/-- `WithLp 2` cone membership is exactly PSD in the matrix coordinate
together with a nonnegative scale. -/
lemma mem_psdScalarConeL2_iff
    (X : Space n) (τ : ℝ) :
    WithLp.toLp 2 (X, τ) ∈ psdScalarConeL2 n ↔ X.1.PosSemidef ∧ 0 ≤ τ := by
  -- The `WithLp 2` wrapper keeps the same coordinate-level cone condition.
  rfl

/-- The `WithLp 2` homogenized cone is self-dual in the coordinates
needed by the separator normalization step. -/
lemma mem_innerDual_psdScalarConeL2_iff
    (p : WithLp 2 (Space n × ℝ)) :
    p ∈ ProperCone.innerDual (psdScalarConeL2 n : Set (WithLp 2 (Space n × ℝ))) ↔
      p.fst.1.PosSemidef ∧ 0 ≤ p.snd := by
  constructor
  · intro hp
    have hMatrix : p.fst ∈ psdCone n := by
      -- Test the separator against the rank-one generators in the matrix coordinate.
      rw [psdCone, ProperCone.mem_innerDual]
      intro X hX
      rcases hX with ⟨u, rfl⟩
      have hmem :
          WithLp.toLp 2 (rankOne u, (0 : ℝ)) ∈ psdScalarConeL2 n := by
        have hpsd : (rankOne u).1.PosSemidef := by
          simpa [rankOne] using Matrix.posSemidef_vecMulVec_self_star u
        exact ((mem_psdScalarConeL2_iff (n := n) (rankOne u) 0).2
          ⟨hpsd, le_rfl⟩)
      have hinner : 0 ≤ inner ℝ (WithLp.toLp 2 (rankOne u, (0 : ℝ))) p :=
        (ProperCone.mem_innerDual.mp hp) hmem
      simpa [WithLp.prod_inner_apply] using hinner
    have hScalar : 0 ≤ p.snd := by
      -- Testing against the pure-scale direction isolates the scalar coordinate.
      have hmem :
          WithLp.toLp 2 ((0 : Space n), (1 : ℝ)) ∈ psdScalarConeL2 n := by
        have hpsd : (0 : Space n).1.PosSemidef := by
          simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin n) (Fin n) ℝ).PosSemidef)
        exact ((mem_psdScalarConeL2_iff (n := n) 0 1).2
          ⟨hpsd, zero_le_one⟩)
      have hinner : 0 ≤ inner ℝ (WithLp.toLp 2 ((0 : Space n), (1 : ℝ))) p :=
        (ProperCone.mem_innerDual.mp hp) hmem
      simpa [WithLp.prod_inner_apply] using hinner
    exact ⟨(mem_psdCone_iff p.fst).1 hMatrix, hScalar⟩
  · rintro ⟨hpMatrix, hpScalar⟩
    -- Split the `WithLp 2` inner product into its matrix and scalar contributions.
    rw [ProperCone.mem_innerDual]
    intro z hz
    have hz' : z.fst.1.PosSemidef ∧ 0 ≤ z.snd := by
      simpa [WithLp.toLp_ofLp] using
        (mem_psdScalarConeL2_iff (n := n) z.fst z.snd).1 hz
    have hMatrix : 0 ≤ inner ℝ z.fst p.fst :=
      inner_nonneg_of_posSemidef hz'.1 hpMatrix
    have hScalar : 0 ≤ p.snd * z.snd := by
      simpa [mul_comm] using mul_nonneg hz'.2 hpScalar
    simpa [WithLp.prod_inner_apply] using add_nonneg hMatrix hScalar

/-- The symmetrized outer product as a raw matrix-valued bilinear map. -/
def symmetrizedVecMulVecRawBilin (n : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  vecMulVecBilin ℝ ℝ + LinearMap.flip (vecMulVecBilin ℝ ℝ)

/-- Every value of the symmetrized outer-product bilinear map is
symmetric. -/
lemma symmetrizedVecMulVecRawBilin_isSymm
    (u v : Fin n → ℝ) :
    (symmetrizedVecMulVecRawBilin n u v).IsSymm := by
  -- Swapping the matrix indices exchanges the two summands.
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp [symmetrizedVecMulVecRawBilin, Matrix.vecMulVec_apply, add_comm, mul_comm]

/-- Fixing the first vector in the symmetrized outer product gives a
linear map into symmetric matrices. -/
def symmetrizedVecMulVecRight (u : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] Space n :=
  (symmetrizedVecMulVecRawBilin n u).codRestrict
    (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))
    (fun v => mem_iff_isSymm.mpr (symmetrizedVecMulVecRawBilin_isSymm u v))

/-- The symmetric outer-product linear maps add in their first
argument. -/
lemma symmetrizedVecMulVecRight_add
    (u v : Fin n → ℝ) :
    symmetrizedVecMulVecRight (u + v) =
      symmetrizedVecMulVecRight u + symmetrizedVecMulVecRight v := by
  -- Equality follows after forgetting the symmetric-subtype wrapper.
  ext w i j
  simp [symmetrizedVecMulVecRight, symmetrizedVecMulVecRawBilin]
  ring

/-- The symmetric outer-product linear maps scale in their first
argument. -/
lemma symmetrizedVecMulVecRight_smul
    (a : ℝ) (u : Fin n → ℝ) :
    symmetrizedVecMulVecRight (a • u) = a • symmetrizedVecMulVecRight u := by
  -- Equality follows after forgetting the symmetric-subtype wrapper.
  ext v i j
  simp [symmetrizedVecMulVecRight, symmetrizedVecMulVecRawBilin]
  ring

/-- The symmetrized outer product as a bilinear map valued in
`Space n`. -/
def symmetrizedVecMulVecBilin (n : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Space n where
  toFun := symmetrizedVecMulVecRight
  map_add' := symmetrizedVecMulVecRight_add
  map_smul' := symmetrizedVecMulVecRight_smul

/-- On the diagonal, half the symmetrized outer product is the canonical
rank-one symmetric generator. -/
lemma half_symmetrizedVecMulVecBilin_self
    (u : Fin n → ℝ) :
    (2 : ℝ)⁻¹ • symmetrizedVecMulVecBilin n u u = rankOne u := by
  -- Both summands coincide on the diagonal, so the factor `2⁻¹` cancels their sum.
  ext i j
  simp [symmetrizedVecMulVecBilin, symmetrizedVecMulVecRight,
    symmetrizedVecMulVecRawBilin, rankOne, Matrix.vecMulVec_apply]
  ring

/-- A positive-definite symmetric matrix has a norm neighborhood
contained in the positive-semidefinite cone. -/
lemma exists_posSemidef_perturbation_radius
    (X₀ : Space n) (hX₀ : X₀.1.PosDef) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ Δ : Space n, ‖Δ‖ ≤ ε → (X₀ + Δ).1.PosSemidef := by
  classical
  let q : (Fin n → ℝ) → ℝ := fun u ↦ u ⬝ᵥ (X₀.1 *ᵥ u)
  have hqContinuous : Continuous q := by
    -- The quadratic form is a finite sum of products of coordinate maps.
    fun_prop
  have hqPositive :
      ∀ u ∈ Metric.sphere (0 : Fin n → ℝ) 1, 0 < q u := by
    intro u hu
    have huNorm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
    have huNe : u ≠ 0 := by
      intro huZero
      simp [huZero] at huNorm
    simpa [q] using hX₀.dotProduct_mulVec_pos huNe
  obtain ⟨δ, hδ, hδLower⟩ :=
    (isCompact_sphere (0 : Fin n → ℝ) 1).exists_forall_le'
      hqContinuous.continuousOn hqPositive
  let g : (Fin n → ℝ) → ℝ := fun u ↦ ‖rankOne u‖
  have hgContinuous : Continuous g := by
    -- The rank-one generator and its norm vary continuously with the vector.
    let B₀ : (Fin n → ℝ) →ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] Space n) :=
      (LinearMap.toContinuousLinearMap :
          ((Fin n → ℝ) →ₗ[ℝ] Space n) ≃ₗ[ℝ]
            ((Fin n → ℝ) →L[ℝ] Space n)).toLinearMap.comp
        (symmetrizedVecMulVecBilin n)
    let B : (Fin n → ℝ) →L[ℝ]
        ((Fin n → ℝ) →L[ℝ] Space n) :=
      LinearMap.toContinuousLinearMap B₀
    have hdiag : Continuous (fun u : Fin n → ℝ ↦ B u u) := by
      exact isBoundedBilinearMap_apply.continuous.comp
        (B.continuous.prodMk continuous_id)
    have hscaled : Continuous (fun u : Fin n → ℝ ↦ (2 : ℝ)⁻¹ • B u u) :=
      (continuous_const_smul _).comp hdiag
    have hgenerator : (fun u : Fin n → ℝ ↦ (2 : ℝ)⁻¹ • B u u) =
        rankOne := by
      funext u
      exact half_symmetrizedVecMulVecBilin_self u
    rw [hgenerator] at hscaled
    exact hscaled.norm
  obtain ⟨B₀, hB₀⟩ :=
    (isCompact_sphere (0 : Fin n → ℝ) 1).bddAbove_image hgContinuous.continuousOn
  let B : ℝ := |B₀| + 1
  have hB : 0 < B := by
    dsimp [B]
    positivity
  refine ⟨δ / B, div_pos hδ hB, ?_⟩
  intro Δ hΔ
  have hunitNonneg :
      ∀ u ∈ Metric.sphere (0 : Fin n → ℝ) 1,
        0 ≤ u ⬝ᵥ ((X₀ + Δ).1 *ᵥ u) := by
    intro u hu
    have huRank : ‖rankOne u‖ ≤ B := by
      have hle : g u ≤ B₀ := hB₀ (Set.mem_image_of_mem g hu)
      have hB₀abs : B₀ ≤ |B₀| := le_abs_self B₀
      dsimp [B, g] at hle ⊢
      linarith
    have hinnerAbs :
        |inner ℝ (rankOne u) Δ| ≤ B * ‖Δ‖ := by
      calc
        |inner ℝ (rankOne u) Δ|
            ≤ ‖rankOne u‖ * ‖Δ‖ := abs_real_inner_le_norm _ _
        _ ≤ B * ‖Δ‖ := by
              exact mul_le_mul_of_nonneg_right huRank (norm_nonneg Δ)
    have hinnerLower : -δ ≤ inner ℝ (rankOne u) Δ := by
      have hBΔ : B * ‖Δ‖ ≤ δ := by
        calc
          B * ‖Δ‖ ≤ B * (δ / B) :=
            mul_le_mul_of_nonneg_left hΔ hB.le
          _ = δ := by field_simp
      exact le_trans (neg_le_neg hBΔ) (neg_le_of_abs_le hinnerAbs)
    have hqLower : δ ≤ q u := hδLower u hu
    have hsum :
        0 ≤ q u + inner ℝ (rankOne u) Δ := by
      linarith
    rw [inner_rankOne] at hsum
    calc
      0 ≤ q u + u ⬝ᵥ (Δ.1 *ᵥ u) := hsum
      _ = u ⬝ᵥ ((X₀ + Δ).1 *ᵥ u) := by
        simp [q, Matrix.add_mulVec, dotProduct_add]
  -- Normalize an arbitrary nonzero vector to the unit sphere and rescale its quadratic form.
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact Matrix.IsHermitian.ext fun i j ↦ by
      simpa using ((mem_iff_isSymm.mp (X₀ + Δ).2).apply i j)
  · intro u
    suffices 0 ≤ u ⬝ᵥ ((X₀ + Δ).1 *ᵥ u) by simpa using this
    by_cases hu : u = 0
    · simp [hu]
    · let w : Fin n → ℝ := ‖u‖⁻¹ • u
      have huNormPos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hwNorm : ‖w‖ = 1 := by
        simp [w, norm_smul, huNormPos.ne']
      have hwSphere : w ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
        simpa [Metric.mem_sphere] using hwNorm
      have hwNonneg := hunitNonneg w hwSphere
      have huEq : u = ‖u‖ • w := by
        ext i
        simp [w, huNormPos.ne']
      rw [huEq]
      simpa [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        pow_two, mul_assoc] using mul_nonneg (sq_nonneg ‖u‖) hwNonneg

/-- A sufficiently large norm-scaled positive-definite witness absorbs
the image of any continuous linear map into symmetric matrices. -/
lemma exists_scaled_posSemidef_correction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E →L[ℝ] Space n) (X₀ : Space n) (hX₀ : X₀.1.PosDef) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ e : E, (((κ * ‖e‖) • X₀) - R e).1.PosSemidef := by
  obtain ⟨ε, hε, hball⟩ := exists_posSemidef_perturbation_radius X₀ hX₀
  let κ : ℝ := (‖R‖ + 1) / ε
  have hκ : 0 < κ := by
    exact div_pos (by positivity) hε
  refine ⟨κ, hκ, ?_⟩
  intro e
  by_cases he : e = 0
  · subst he
    simpa using (Matrix.PosSemidef.zero :
      (0 : Matrix (Fin n) (Fin n) ℝ).PosSemidef)
  · have heNorm : 0 < ‖e‖ := norm_pos_iff.mpr he
    let a : ℝ := κ * ‖e‖
    have ha : 0 < a := mul_pos hκ heNorm
    let Δ : Space n := -(a⁻¹) • R e
    have hRe : ‖R e‖ ≤ ‖R‖ * ‖e‖ := R.le_opNorm e
    have hΔ : ‖Δ‖ ≤ ε := by
      have hRnonneg : 0 ≤ ‖R‖ := norm_nonneg R
      have hnum : ‖R‖ ≤ ‖R‖ + 1 := by linarith
      have hscale : a = ((‖R‖ + 1) / ε) * ‖e‖ := by rfl
      calc
        ‖Δ‖ = a⁻¹ * ‖R e‖ := by
          simp [Δ, norm_smul, abs_of_pos ha]
        _ ≤ a⁻¹ * (‖R‖ * ‖e‖) :=
          mul_le_mul_of_nonneg_left hRe (inv_nonneg.mpr ha.le)
        _ ≤ a⁻¹ * ((‖R‖ + 1) * ‖e‖) := by
          gcongr
        _ = ε := by
          rw [hscale]
          field_simp
    have hperturbed : (X₀ + Δ).1.PosSemidef := hball Δ hΔ
    have hscaled := hperturbed.smul ha.le
    -- Scaling the normalized perturbation back gives exactly the required correction.
    have hcorrection : a • (X₀ + Δ).1 = (a • X₀ - R e).1 := by
      simp [Δ, smul_add, smul_smul, ha.ne', sub_eq_add_neg]
    rw [hcorrection] at hscaled
    simpa [a] using hscaled

end RealSymmetricMatrixSpace
