/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Complex.Phase
import ReasLib.RepresentationTheory.DiscreteSeries.Haar.HaarMass

/-! # Polar decomposition and exponentials of the indefinite unitary group -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

open Fin ComplexOrder Matrix MeasureTheory Measure NormedSpace Norms.L2Operator Sgn


variable {n} [Fintype n] {ε x} (hx : x ∈ @blockDiagAlg n _ ε) (g : USign ε)

lemma mem_blockDiagAlg_iff_commute : x ∈ blockDiagAlg ε ↔ Commute (signMatrix ε) x := forall_eq

lemma diagonal_mem_blockDiagAlg d : diagonal d ∈ blockDiagAlg ε :=
  mem_blockDiagAlg_iff_commute.2 (commute_diagonal ..)

lemma blockDiagPart_eq x : blockDiagPart ε x = (2⁻¹ : ℂ) • (x + signMatrix ε * x * signMatrix
  ε) := by ext; simp [blockDiagPart, signMatrix, field]; norm_cast; split <;> simp_all

@[local simp] lemma mem_blockDiagAlg : x ∈ blockDiagAlg ε ↔ ∀ i j, ε i ≠ ε j → x i j = 0 :=
  forall_eq.trans (by simp [← ext_iff, signMatrix, mul_comm, Units.val_inj, imp_iff_not_or])

@[simp] lemma mem_blockDiagAlg_one : x ∈ blockDiagAlg 1 := by simp

lemma blockDiagPart_mem x : blockDiagPart ε x ∈ blockDiagAlg ε := by simp_all [blockDiagPart]

lemma U.inv_mat : g.1.1⁻¹ =
  signMatrix ε * gᴴ * signMatrix ε := by simp [← coe_inv IsHermInvolution.mul_self]

lemma maxCompactU.coe_inv (k : maxCompactU ε) : k.1.1.1⁻¹ = kᴴ :=
  inv_eq_left_inv (U_one_mem_unitaryGroup ⟨_, k.2⟩).1

lemma mem_maxCompactU {g} : g ∈ maxCompactU ε ↔ ↑g ∈ blockDiagAlg ε := mem_U.trans (by
  revert g; simp [mem_U, ↓mem_blockDiagAlg_iff_commute]; grind [signMatrix_mul_self,
    mul_eq_one_comm, commute_iff_eq])

lemma fderiv_eq_on_blockDiagAlg {Φ} {D : _ →L[ℂ] ℂ} (d : HasFDerivAt Φ D 1) (φ : _ →ₗ[ℂ] _) (h :
  ∀ Y, (∀ t : ℝ, expU (t • Y) ∈ maxCompactU ε) → deriv (Φ <| exp <| · • Y.1) (0 : ℝ) = φ Y.1) (m :
  x ∈ blockDiagAlg ε) : D x = φ x := eq_unitaryLiePart_add_I_smul ε x ▸ by simp (disch := simp_all
  [unitaryLiePart, signMatrix, inv_diagonal, comm]) [fun Y m ↦ h Y (mem_maxCompactU.2 <|
  mem_blockDiagAlg_iff_commute.2 <| (mem_blockDiagAlg_iff_commute.1 m).smul_right · |>.exp_right) ▸
  ((d.restrictScalars ℝ).comp_hasDerivAt_of_eq _ (hasDerivAt_exp_smul_const ..) (by simp)).deriv]

/-- For a tuple t of complex numbers of modulus one, the diagonal matrix diag(t) as an element
of the compact group K = U(diag ε) ∩ U(n). -/
noncomputable abbrev diagTorusK t :=
  (⟨diagTorus ε t, mem_maxCompactU.2 (diagonal_mem_blockDiagAlg _)⟩ : maxCompactU ε)

@[fun_prop] lemma continuous_diagTorus : Continuous (diagTorus ε) :=
  continuous_U_iff_matrix.2 (by fun_prop)

instance : IsProbabilityMeasure (haarK ε) := ⟨haarMeasure_self⟩

deriving instance IsHaarMeasure, IsMulRightInvariant for haarK

include hx

@[simp] lemma blockDiagPart_of_mem : blockDiagPart ε x = x := ext (by simp_all [blockDiagPart])

@[simp] lemma blockDiagPart_mul y : blockDiagPart ε (x * y) = x * blockDiagPart ε y ∧
  blockDiagPart ε (y * x) = blockDiagPart ε y * x := by
  noncomm_ring [blockDiagPart_eq]; grind [mem_blockDiagAlg_iff_commute]

@[simp] lemma blockDiagAlg.inv_mem : x⁻¹ ∈ blockDiagAlg ε := by grind [mem_blockDiagAlg_iff_commute,
  x.zpow_neg_one, Matrix.Commute.zpow_right]

omit hx

open MatrixOrder CFC IsHermInvolution U Complex spectrum
variable {n : _} [Fintype n] {ε : _} (g : @USign n _ ε) {z k : Matrix n n ℂ}

attribute [local simp] IsAccretive mul_add add_mul mul_assoc

/-- Polar decomposition: every g in U(diag ε) is kz with k in K = U(diag ε)∩U(n) and z in U(diag
ε) positive definite and the exponential of an element of the Lie algebra. -/
lemma exists_polar : ∃ᵉ (k : maxCompactU ε) (z), z.1.1.PosDef ∧ g = k * z ∧ z ∈ Set.range expU := by
  have e := CFC.exp_log (gᴴ * g.1.1) ⟨star_mul_self_nonneg _, by simp⟩
  have h := congr(signMatrix ε * CFC.log ((signMatrix ε)⁻¹ * $e⁻¹ * signMatrix ε))
  let z : USign ε := expU ((⅟2 : ℝ) • ⟨CFC.log (gᴴ * g.1.1), by
    rw [← Matrix.exp_neg, ← Matrix.exp_conj', CFC.log_exp _ _] at h <;> simp_all [unitaryLie,
      inv_eq_left_inv mul_self, star, IsSelfAdjoint, ← conjTranspose_nonsing_inv, isHermitian.eq,
      inv_mat] <;> grind [signMatrix_mul_self, add_neg_cancel, =_ star_eq_conjTranspose]⟩)
  have p := (z.1.isStrictlyPositive_of_le (by cfc_tac)).posDef
  exact ⟨⟨g * z⁻¹, mem_U.2 (by simp [p.inv.1.eq, show g.1.1ᴴ = z * z * g⁻¹ by
    simp [z, e, ← Matrix.exp_add_of_commute, -invOf_eq_inv]])⟩, z, by aesop⟩

lemma Matrix.IsAccretive.setOf_mem_nhds : z.IsAccretive →
  {y | y.IsAccretive} ∈ _root_.nhds z := by simpa [← star_eq_conjTranspose,
  isOpen_Ioi.mem_nhdsSet, CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos,
  ← isStrictlyPositive_iff_posDef] using! ((upperHemicontinuous_spectrum ℝ _).comp
  (continuous_id.add continuous_star) z (.Ioi 0))

@[simp] lemma Matrix.IsAccretive.weightMinors_ne_zero (hz : z.IsAccretive) w :
  weightMinors w z ≠ 0 := finprod_ne_zero fun _ ↦
  div_ne_zero (det_ne_zero (hz.submatrix (by simp))) (by grind [det_ne_zero])

@[simp] lemma Matrix.IsAccretive.conjTranspose_mul_mul (h : z.IsAccretive) (e : k.det ≠ 0) :
  (kᴴ * z * k).IsAccretive := by
  simpa using h.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero e)

lemma Matrix.IsAccretive.det_ne_zero_and_inv_mul (h : (k⁻¹ * z).IsAccretive) : z.det ≠ 0 ∧
  (z⁻¹ * k).IsAccretive := by
  simpa [add_comm, by simpa using h.det_ne_zero] using h.conjTranspose_mul_mul (k := z⁻¹ * k)

@[simp] lemma isAccretive_blockDiagPart_inv_mul : (blockDiagPart ε g).det ≠ 0 ∧
  ((blockDiagPart ε g)⁻¹ * g).IsAccretive := (PosDef.isAccretive (by
  simpa [blockDiagPart_eq, isHermitian.eq, congr($(inv_mat g)ᴴ)] using (PosDef.one.add_posSemidef
  g.1.1⁻¹.posSemidef_self_mul_conjTranspose).smul (one_half_pos (α := ℂ)))).det_ne_zero_and_inv_mul

lemma exists_expU_eq_maxCompactU {n} [Fintype n] {ε : n → _} (k : maxCompactU ε) :
  ∃ X, expU X = k.1 ∧ ↑X ∈ blockDiagAlg ε := have u := U_one_mem_unitaryGroup ⟨_, k.2⟩; have m :=
      (mem_maxCompactU.1 k.2 _ rfl).symm
    have c := Commute.cfc m ((isStarNormal_of_mem_unitary u).commute_star_left m) (arg · * I)
    ⟨⟨_, by simp [unitaryLie, ← star_eq_conjTranspose, ← cfc_star, cfc_neg, c.eq]⟩, by
      ext; rw [val_expU_coe, ← CFC.complex_exp_eq_normedSpace_exp,
        ← cfc_comp' (hf := (finite_spectrum _).continuousOn _) _, cfc_congr, cfc_id ..]
      exact (fun _ hx ↦ exp_arg_mul_I_of_norm_eq_one
        (mem_sphere_zero_iff_norm.mp (subset_circle_of_unitary u hx))), forall_eq.2 c.symm⟩

lemma exists_eq_expU_mul_expU {n} [Fintype n] {ε : n → _} (g : USign ε) :
    ∃ X Y, g = expU X * expU Y := (exists_polar g).elim (by grind [exists_expU_eq_maxCompactU ·])
