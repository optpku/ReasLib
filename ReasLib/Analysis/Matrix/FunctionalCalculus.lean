/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import ReasLib.Analysis.Matrix.PosDef
public import ReasLib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order

/-!
# Functional calculus of real symmetric matrices

Complexification transports matrix positivity, order and logarithms. Spectral formulas
give the trace of the functional calculus and order comparisons from scalar inequalities.
-/

public section

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open NormedSpace

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The entrywise inclusion from real matrices to complex matrices as a star algebra homomorphism. -/
@[expose] def realMatrixToComplexMatrixStarAlgHom :
    Matrix n n ℝ →⋆ₐ[ℝ] Matrix n n ℂ :=
  { (RCLike.ofRealStarAlgHom ℂ).toAlgHom.mapMatrix with
    map_star' := by
      intro A
      ext i j
      simp }

/--
The entrywise inclusion from real matrices to complex `CStarMatrix` as a star algebra
homomorphism.

The target type carries the CStar-algebra structure needed by Mathlib's operator-monotone
functional-calculus theorem for logarithm.
-/
@[expose] def realMatrixToCStarMatrixStarAlgHom :
    Matrix n n ℝ →⋆ₐ[ℝ] CStarMatrix n n ℂ :=
  ((CStarMatrix.ofMatrixStarAlgEquiv (n := n) (A := ℂ)).toStarAlgHom.restrictScalars ℝ).comp
    (realMatrixToComplexMatrixStarAlgHom (n := n))

/-- Positive semidefiniteness reflects from the complexification back to the real matrix. -/
theorem realMatrix_posSemidef_of_complexification_posSemidef {A : Matrix n n ℝ}
    (hA : (realMatrixToComplexMatrixStarAlgHom (n := n) A).PosSemidef) :
    A.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec] at hA ⊢
  constructor
  · refine IsHermitian.ext fun i j => ?_
    have hij := hA.1.apply i j
    exact Complex.ofReal_injective (by simpa [realMatrixToComplexMatrixStarAlgHom] using hij)
  · intro x
    let z : n → ℂ := fun i => (x i : ℂ)
    have hz := hA.2 z
    have hquad :
        star z ⬝ᵥ ((realMatrixToComplexMatrixStarAlgHom (n := n) A) *ᵥ z) =
          ((star x ⬝ᵥ (A *ᵥ x) : ℝ) : ℂ) := by
      simp [z, realMatrixToComplexMatrixStarAlgHom, dotProduct, Matrix.mulVec,
        Finset.mul_sum]
    rw [hquad] at hz
    exact Complex.zero_le_real.mp hz

omit [DecidableEq n] in
/-- The `CStarMatrix` spectral order agrees with the ordinary complex matrix order. -/
theorem cstarMatrix_nonneg_iff_matrix_nonneg (M : Matrix n n ℂ) :
    (0 : CStarMatrix n n ℂ) ≤ CStarMatrix.ofMatrix M ↔ (0 : Matrix n n ℂ) ≤ M := by
  rw [StarOrderedRing.nonneg_iff, StarOrderedRing.nonneg_iff]
  rfl

omit [DecidableEq n] in
/-- The `CStarMatrix` spectral order is the usual matrix positive-semidefinite cone. -/
theorem cstarMatrix_nonneg_iff_matrix_posSemidef (M : Matrix n n ℂ) :
    (0 : CStarMatrix n n ℂ) ≤ CStarMatrix.ofMatrix M ↔ M.PosSemidef := by
  rw [cstarMatrix_nonneg_iff_matrix_nonneg M]
  exact Matrix.nonneg_iff_posSemidef

/-- The real-to-`CStarMatrix` inclusion reflects and preserves nonnegativity. -/
theorem realToCStarMatrixStarAlgHom_nonneg_iff {A : Matrix n n ℝ} :
    0 ≤ realMatrixToCStarMatrixStarAlgHom (n := n) A ↔ 0 ≤ A := by
  constructor
  · intro hA
    rw [Matrix.nonneg_iff_posSemidef]
    apply realMatrix_posSemidef_of_complexification_posSemidef (n := n)
    rw [← cstarMatrix_nonneg_iff_matrix_posSemidef]
    rw [CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv]
    simpa [realMatrixToCStarMatrixStarAlgHom] using hA
  · intro hA
    exact map_nonneg (realMatrixToCStarMatrixStarAlgHom (n := n)) hA

/-- The real-to-`CStarMatrix` inclusion reflects and preserves the Loewner order. -/
theorem realToCStarMatrixStarAlgHom_le_iff {A B : Matrix n n ℝ} :
    realMatrixToCStarMatrixStarAlgHom (n := n) A ≤
      realMatrixToCStarMatrixStarAlgHom (n := n) B ↔ A ≤ B := by
  constructor
  · intro hAB
    have hsub :
        0 ≤ realMatrixToCStarMatrixStarAlgHom (n := n) (B - A) := by
      simpa [map_sub] using sub_nonneg.mpr hAB
    exact sub_nonneg.mp ((realToCStarMatrixStarAlgHom_nonneg_iff (n := n)).mp hsub)
  · intro hAB
    have hsub : 0 ≤ realMatrixToCStarMatrixStarAlgHom (n := n) (B - A) :=
      (realToCStarMatrixStarAlgHom_nonneg_iff (n := n)).mpr (sub_nonneg.mpr hAB)
    exact sub_nonneg.mp (by simpa [map_sub] using hsub)

/-- The real-to-`CStarMatrix` inclusion commutes with logarithm on positive-definite matrices. -/
theorem realToCStarMatrixStarAlgHom_map_log_of_posDef {X : Matrix n n ℝ} (hX : X.PosDef) :
    realMatrixToCStarMatrixStarAlgHom (n := n) (CFC.log X) =
      CFC.log (realMatrixToCStarMatrixStarAlgHom (n := n) X) := by
  -- Local instance justification (defeq pin): StarAlgHom.map_cfc needs the real self-adjoint CStarMatrix calculus that inference fails to synthesize for its codomain.
  letI : IsometricContinuousFunctionalCalculus ℝ (CStarMatrix n n ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A := CStarMatrix n n ℂ)
  let φ := realMatrixToCStarMatrixStarAlgHom (n := n)
  have hXsa : IsSelfAdjoint X := hX.isHermitian
  have hφcont : Continuous φ := φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hφXsa : IsSelfAdjoint (φ X) := hXsa.map φ
  have hspos : ∀ x ∈ spectrum ℝ X, 0 < x := by
    exact (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos (R := ℝ) X).mp
      hX.isStrictlyPositive
  have hcont : ContinuousOn Real.log (spectrum ℝ X) := by
    exact Real.continuousOn_log.mono fun x hx => ne_of_gt (hspos x hx)
  change φ (cfc (p := IsSelfAdjoint) Real.log X) =
    cfc (p := IsSelfAdjoint) Real.log (φ X)
  exact StarAlgHom.map_cfc (p := IsSelfAdjoint) (q := IsSelfAdjoint)
    φ Real.log X (hf := hcont) (hφ := hφcont) (ha := hXsa) (hφa := hφXsa)

/-- A positive-definite real matrix maps to a strictly positive element of the CStar algebra. -/
theorem realToCStarMatrixStarAlgHom_isStrictlyPositive_of_posDef
    {X : Matrix n n ℝ} (hX : X.PosDef) :
    IsStrictlyPositive (realMatrixToCStarMatrixStarAlgHom (n := n) X) := by
  have hnonneg :
      0 ≤ realMatrixToCStarMatrixStarAlgHom (n := n) X := by
    exact map_nonneg (realMatrixToCStarMatrixStarAlgHom (n := n)) hX.posSemidef.nonneg
  have hunit : IsUnit (realMatrixToCStarMatrixStarAlgHom (n := n) X) := by
    exact hX.isUnit.map (realMatrixToCStarMatrixStarAlgHom (n := n)).toRingHom
  exact hunit.isStrictlyPositive hnonneg

/-- Operator monotonicity of logarithm for positive-definite real matrices. -/
theorem cfc_log_le_log_of_le_posDef {X Y : Matrix n n ℝ}
    (hX : X.PosDef) (hXY : X ≤ Y) :
    CFC.log X ≤ CFC.log Y := by
  let φ := realMatrixToCStarMatrixStarAlgHom (n := n)
  have hY : Y.PosDef := by
    have hdiff : (Y - X).PosSemidef := Matrix.le_iff.mp hXY
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      hX.add_posSemidef hdiff
  have hφXY : φ X ≤ φ Y := by
    exact (realToCStarMatrixStarAlgHom_le_iff (n := n)).mpr hXY
  have hφXpos : IsStrictlyPositive (φ X) :=
    realToCStarMatrixStarAlgHom_isStrictlyPositive_of_posDef hX
  have hlogφ : CFC.log (φ X) ≤ CFC.log (φ Y) := by
    exact CFC.log_le_log hφXY (ha := hφXpos)
  rw [← realToCStarMatrixStarAlgHom_le_iff (n := n)]
  simpa [φ, realToCStarMatrixStarAlgHom_map_log_of_posDef hX,
    realToCStarMatrixStarAlgHom_map_log_of_posDef hY] using hlogφ

/-- The spectral trace is the sum of the scalar function over the decreasingly ordered
eigenvalues of a real symmetric matrix, counted with multiplicity. -/
@[expose] def spectralTrace {X : Matrix n n ℝ} (hX : X.IsHermitian) (f : ℝ → ℝ) : ℝ :=
  ∑ i : Fin (Fintype.card n), f (hX.eigenvalues₀ i)

/-- The trace of the Hermitian functional calculus is the sum over the sorted eigenvalues. -/
theorem trace_cfc_eq_spectralTrace {X : Matrix n n ℝ} (hX : X.IsHermitian)
    (f : ℝ → ℝ) :
    trace (cfc f X) = spectralTrace hX f := by
  rw [hX.cfc_eq f, hX.trace_cfc_eq_sum_map_eigenvalues f, spectralTrace]
  simp only [RCLike.ofReal_real_eq_id, id_eq, Matrix.IsHermitian.eigenvalues]
  exact (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm.sum_comp
    (fun i => f (hX.eigenvalues₀ i))

/-- If a Hermitian matrix has operator norm at most `a`, a scalar inequality on
`[-a, a]` induces a Loewner-order inequality between the two functional calculi. -/
theorem loewner_functionalCalculus_order_hdp
    {X : Matrix n n ℝ} (hX : X.IsHermitian) {f g : ℝ → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hfg : ∀ x : ℝ, |x| ≤ a → f x ≤ g x) (hXnorm : ‖X‖ ≤ a) :
    hX.cfc f ≤ hX.cfc g := by
  rw [← hX.cfc_eq f, ← hX.cfc_eq g]
  have hfcont : ContinuousOn f (spectrum ℝ X) := X.finite_real_spectrum.continuousOn f
  have hgcont : ContinuousOn g (spectrum ℝ X) := X.finite_real_spectrum.continuousOn g
  refine (cfc_le_iff f g X (ha := (show IsSelfAdjoint X from hX))
    (hf := hfcont) (hg := hgcont)).mpr ?_
  intro x hx
  have hone : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    change ‖(fun _ : n => (1 : ℝ))‖ ≤ 1
    simpa using (pi_norm_const_le (ι := n) (1 : ℝ))
  have hxnorm : ‖x‖ ≤ a := by
    refine (le_max_left ‖x‖ 0).trans ?_
    rw [max_le_iff]
    constructor
    · calc
        ‖x‖ ≤ ‖X‖ * ‖(1 : Matrix n n ℝ)‖ := spectrum.norm_le_norm_mul_of_mem hx
        _ ≤ ‖X‖ * 1 := mul_le_mul_of_nonneg_left hone (norm_nonneg X)
        _ = ‖X‖ := by rw [mul_one]
        _ ≤ a := hXnorm
    · exact ha
  exact hfg x (by simpa [Real.norm_eq_abs] using hxnorm)

/-- Matrix logarithm is continuous on the positive-definite real symmetric matrices. -/
theorem continuousOn_cfc_log_positiveDefiniteSymmetricMatrices :
    ContinuousOn (fun X : Matrix n n ℝ => CFC.log X)
      (positiveDefiniteSymmetricMatrices n) := by
  let φ := realMatrixToCStarMatrixStarAlgHom (n := n)
  have hφ_cont : ContinuousOn (fun X : Matrix n n ℝ => φ X)
      (positiveDefiniteSymmetricMatrices n) :=
    (φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional).continuousOn
  have hlog_cstar : ContinuousOn (fun X : Matrix n n ℝ => CFC.log (φ X))
      (positiveDefiniteSymmetricMatrices n) := by
    exact (CFC.continuousOn_log (A := CStarMatrix n n ℂ)).comp hφ_cont (by
      intro X hX
      exact ⟨(show IsSelfAdjoint X from hX.isHermitian).map φ,
        (realToCStarMatrixStarAlgHom_isStrictlyPositive_of_posDef (n := n) hX).isUnit⟩)
  change ContinuousOn (fun X : Matrix n n ℝ => fun i j => (CFC.log X) i j)
    (positiveDefiniteSymmetricMatrices n)
  rw [continuousOn_pi]
  intro i
  rw [continuousOn_pi]
  intro j
  have hentry : ContinuousOn
      (fun X : Matrix n n ℝ => ((CFC.log (φ X) : CStarMatrix n n ℂ) i j).re)
      (positiveDefiniteSymmetricMatrices n) := by
    have hev : Continuous (fun M : CStarMatrix n n ℂ => (M i j).re) := by fun_prop
    exact hev.comp_continuousOn hlog_cstar
  refine hentry.congr ?_
  intro X hX
  have hmap := realToCStarMatrixStarAlgHom_map_log_of_posDef (n := n) hX
  have hentry_complex : ((CFC.log X i j : ℝ) : ℂ) =
      (CFC.log (φ X) : CStarMatrix n n ℂ) i j := by
    have h := congr_fun (congr_fun hmap i) j
    dsimp [φ, realMatrixToCStarMatrixStarAlgHom, realMatrixToComplexMatrixStarAlgHom,
      CStarMatrix.ofMatrixStarAlgEquiv, CStarMatrix.ofMatrixRingEquiv, CStarMatrix.ofMatrix]
      at h ⊢
    change (((CFC.log X).map Complex.ofReal) i j) =
      (CFC.log ((X.map Complex.ofReal : Matrix n n ℂ)) : Matrix n n ℂ) i j at h
    change ((CFC.log X i j : ℝ) : ℂ) =
      (CFC.log ((X.map Complex.ofReal : Matrix n n ℂ)) : Matrix n n ℂ) i j
    simpa [Matrix.map_apply] using h
  have hreal := congrArg Complex.re hentry_complex
  simpa using hreal

/-- Hermitian matrix exponentials are positive definite. -/
theorem exp_posDef_of_isHermitian {Z : Matrix n n ℝ} (hZ : Z.IsHermitian) :
    (exp Z).PosDef := by
  have hsa : IsSelfAdjoint Z := hZ
  have hnonneg : (exp Z).PosSemidef := by
    exact Matrix.nonneg_iff_posSemidef.mp hsa.exp_nonneg
  exact hnonneg.posDef_iff_isUnit.mpr (Matrix.isUnit_exp Z)

/-- The CFC logarithm written in the Hermitian spectral decomposition. -/
theorem cfc_log_eq_spectral {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    CFC.log A =
      Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
        (diagonal (fun i => Real.log (hA.eigenvalues i))) := by
  unfold CFC.log
  rw [hA.cfc_eq Real.log]
  rfl

/-- For a positive-semidefinite real matrix `A`, `1 + A ≤ exp A` in the Loewner order. -/
theorem one_add_le_exp_of_posSemidef {A : Matrix n n ℝ}
    (hA : A.PosSemidef) :
    1 + A ≤ NormedSpace.exp A := by
  have hscalar : ∀ x : ℝ, |x| ≤ ‖A‖ → 1 + x ≤ Real.exp x := by
    intro x _
    simpa [add_comm] using Real.add_one_le_exp x
  have hcfc :
      hA.1.cfc (fun x : ℝ => 1 + x) ≤ hA.1.cfc Real.exp :=
    Matrix.loewner_functionalCalculus_order_hdp hA.1 (norm_nonneg A) hscalar le_rfl
  have hleft :
      hA.1.cfc (fun x : ℝ => 1 + x) = 1 + A := by
    rw [← hA.1.cfc_eq (fun x : ℝ => 1 + x)]
    rw [cfc_const_add (1 : ℝ) (fun x : ℝ => x) A]
    rw [cfc_id' ℝ A]
    simp
  have hright :
      hA.1.cfc Real.exp = NormedSpace.exp A := by
    rw [← hA.1.cfc_eq Real.exp]
    exact CFC.real_exp_eq_normedSpace_exp (a := A)
      (ha := (show IsSelfAdjoint A from hA.1))
  simpa [hleft, hright] using hcfc

/-- A scalar quadratic bound for `exp (l * x)` on `[-K, K]` gives the corresponding
Loewner bound for `exp (l • A)` when `A` is Hermitian with operator norm at most `K`. -/
theorem exp_smul_le_quadratic_of_spectral_envelope
    {A : Matrix n n ℝ} {K l g : ℝ}
    (hA : A.IsHermitian) (hK : 0 ≤ K) (hAnorm : ‖A‖ ≤ K)
    (hscalar : ∀ x : ℝ, |x| ≤ K → Real.exp (l * x) ≤ 1 + l * x + g * x ^ 2) :
    NormedSpace.exp (l • A) ≤ 1 + l • A + g • A ^ 2 := by
  have hcfc :
      hA.cfc (fun x : ℝ => Real.exp (l * x)) ≤
        hA.cfc (fun x : ℝ => 1 + l * x + g * x ^ 2) :=
    Matrix.loewner_functionalCalculus_order_hdp hA hK hscalar hAnorm
  have hleft :
      hA.cfc (fun x : ℝ => Real.exp (l * x)) = NormedSpace.exp (l • A) := by
    rw [← hA.cfc_eq (fun x : ℝ => Real.exp (l * x))]
    rw [cfc_comp_const_mul (r := l) (f := Real.exp) (a := A)
      (ha := (show IsSelfAdjoint A from hA))]
    exact CFC.real_exp_eq_normedSpace_exp (a := l • A)
      (ha := (show IsSelfAdjoint (l • A) from
        hA.smul (by rw [isSelfAdjoint_iff]; simp)))
  have hright :
      hA.cfc (fun x : ℝ => 1 + l * x + g * x ^ 2) =
        1 + l • A + g • A ^ 2 := by
    rw [← hA.cfc_eq (fun x : ℝ => 1 + l * x + g * x ^ 2)]
    rw [cfc_add (a := A) (f := fun x : ℝ => 1 + l * x) (g := fun x : ℝ => g * x ^ 2)]
    · rw [cfc_const_add (1 : ℝ) (fun x : ℝ => l * x) A
        (ha := (show IsSelfAdjoint A from hA))]
      rw [cfc_const_mul_id (r := l) (a := A) (ha := (show IsSelfAdjoint A from hA))]
      rw [cfc_const_mul (r := g) (f := fun x : ℝ => x ^ 2) (a := A)]
      rw [cfc_pow_id (R := ℝ) A 2 (ha := (show IsSelfAdjoint A from hA))]
      simp [pow_two]
  simpa [hleft, hright] using hcfc

/-- The exponential of a real Hermitian matrix has nonnegative trace. -/
theorem trace_exp_nonneg_of_isHermitian {A : Matrix n n ℝ}
    (hA : A.IsHermitian) :
    0 ≤ Matrix.trace (NormedSpace.exp A) :=
  (Matrix.exp_posDef_of_isHermitian hA).posSemidef.trace_nonneg

/-- Each sorted eigenvalue of a finite real Hermitian matrix is at most its L2 operator norm. -/
theorem IsHermitian.eigenvalues₀_le_opNorm {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) :
    hA.eigenvalues₀ i ≤ ‖A‖ := by
  let x := hA.eigenvectorBasisToEuclideanLin i
  let T := A.toEuclideanLin.toContinuousLinearMap
  have hx : ‖x‖ = 1 := hA.eigenvectorBasisToEuclideanLin.norm_eq_one i
  have hTx : T x = hA.eigenvalues₀ i • x :=
    hA.apply_eigenvectorBasisToEuclideanLin i
  calc
    hA.eigenvalues₀ i ≤ |hA.eigenvalues₀ i| := le_abs_self _
    _ = ‖T x‖ := by rw [hTx, norm_smul, hx, mul_one, Real.norm_eq_abs]
    _ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
    _ = ‖A‖ := by rw [hx, mul_one, Matrix.l2_opNorm_def]; rfl

/-- For a real Hermitian matrix, the trace of its exponential is at most its dimension
times the exponential of its L2 operator norm. -/
theorem trace_exp_le_card_mul_exp_norm_of_isHermitian
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    Matrix.trace (NormedSpace.exp A) ≤ (Fintype.card n : ℝ) * Real.exp ‖A‖ := by
  have htrace :
      Matrix.trace (NormedSpace.exp A) = Matrix.spectralTrace hA Real.exp := by
    rw [← CFC.real_exp_eq_normedSpace_exp (a := A)
      (ha := (show IsSelfAdjoint A from hA))]
    exact Matrix.trace_cfc_eq_spectralTrace hA Real.exp
  rw [htrace]
  unfold Matrix.spectralTrace
  calc
    (∑ i : Fin (Fintype.card n), Real.exp (hA.eigenvalues₀ i))
        ≤ ∑ _i : Fin (Fintype.card n), Real.exp ‖A‖ := by
          exact Finset.sum_le_sum fun i _ =>
            Real.exp_le_exp.mpr (hA.eigenvalues₀_le_opNorm i)
    _ = (Fintype.card n : ℝ) * Real.exp ‖A‖ := by
          simp

/-- For a real Hermitian matrix `V` and `g ≥ 0`, `tr exp(g • V)` is at most
the dimension of `V` times `exp(g * ‖V‖)`. -/
theorem trace_exp_smul_le_card_mul_exp_mul_norm_of_isHermitian
    {V : Matrix n n ℝ} (hV : V.IsHermitian) {g : ℝ} (hg : 0 ≤ g) :
    Matrix.trace (NormedSpace.exp (g • V)) ≤ (Fintype.card n : ℝ) * Real.exp (g * ‖V‖) := by
  have hg_self : IsSelfAdjoint g := by
    rw [isSelfAdjoint_iff]
    simp
  have hle := trace_exp_le_card_mul_exp_norm_of_isHermitian (hV.smul hg_self)
  simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hg] using hle

end Matrix
