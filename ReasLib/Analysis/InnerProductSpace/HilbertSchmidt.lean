/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Hilbert–Schmidt estimates on finite-dimensional domains

The target need not be finite-dimensional or complete. Bessel's inequality in the domain
controls restrictions to subspaces, evaluation at one vector, and synthesis of a finite family.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Finset Module

variable {𝕜 ι κ E F : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Restricting the domain to an orthonormal family can only decrease the
Hilbert–Schmidt norm. Parseval in the range lets us apply Bessel row by row. -/
theorem Orthonormal.sum_norm_sq_map_le {v : κ → E} (hv : Orthonormal 𝕜 v)
    (T : E →ₗ[𝕜] F) (b : OrthonormalBasis ι 𝕜 E) :
    ∑ i, ‖T (v i)‖ ^ 2 ≤ ∑ j, ‖T (b j)‖ ^ 2 := by
  have : FiniteDimensional 𝕜 E := .of_injective b.repr.toLinearEquiv.toLinearMap b.repr.injective
  let c := stdOrthonormalBasis 𝕜 T.range
  change ∑ i, ‖T.rangeRestrict (v i)‖ ^ 2 ≤ ∑ j, ‖T.rangeRestrict (b j)‖ ^ 2
  simp_rw [← c.sum_sq_norm_inner_left, ← T.rangeRestrict.adjoint_inner_right]
  rw [sum_comm, sum_comm (s := univ (α := ι))]
  simp_rw [b.sum_sq_norm_inner_right]
  exact sum_le_sum fun _ _ => hv.sum_inner_products_le _

theorem OrthonormalBasis.sum_norm_sq_map_eq (b : OrthonormalBasis ι 𝕜 E)
    (c : OrthonormalBasis κ 𝕜 E) (T : E →ₗ[𝕜] F) :
    ∑ i, ‖T (b i)‖ ^ 2 = ∑ j, ‖T (c j)‖ ^ 2 :=
  le_antisymm (b.orthonormal.sum_norm_sq_map_le T c) (c.orthonormal.sum_norm_sq_map_le T b)

theorem OrthonormalBasis.norm_map_sq_le_sum (b : OrthonormalBasis ι 𝕜 E)
    (T : E →ₗ[𝕜] F) (x : E) :
    ‖T x‖ ^ 2 ≤ (∑ i, ‖T (b i)‖ ^ 2) * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := norm_pos_iff.mpr hx
  let v : Unit → E := fun _ => (‖x‖ : 𝕜)⁻¹ • x
  have hv : Orthonormal 𝕜 v :=
    ⟨fun _ => by simp [v, norm_smul, inv_mul_cancel₀ h.ne'],
      fun i j hij => (hij (Subsingleton.elim _ _)).elim⟩
  simpa [v, norm_smul, inv_mul_eq_div, div_pow, div_le_iff₀ (sq_pos_of_pos h)] using
    hv.sum_norm_sq_map_le T b

/-- Squared Cauchy–Schwarz for synthesis in a seminormed space. Apply the linear
operator estimate to the real row of vector norms and the column of coefficient norms. -/
theorem norm_sum_smul_sq_le {K V : Type*} [NormedField K] [SeminormedAddCommGroup V]
    [NormedSpace K V] (c : ι → K) (f : ι → V) :
    ‖∑ i, c i • f i‖ ^ 2 ≤ (∑ i, ‖f i‖ ^ 2) * ∑ i, ‖c i‖ ^ 2 := by
  classical
  let b := EuclideanSpace.basisFun ι ℝ
  let T := b.toBasis.constr ℝ fun i => ‖f i‖
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => ‖c i‖
  have hT (i) : T (b i) = ‖f i‖ := b.toBasis.constr_basis ℝ _ i
  have hx : T x = ∑ i, ‖c i • f i‖ := by
    nth_rw 1 [← b.sum_repr x]
    simp only [map_sum, map_smul, hT]
    simp [b, x, norm_smul]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa only [hx, hT, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using
    b.norm_map_sq_le_sum T x

/-- The action of a finite matrix on a vector is controlled by its Frobenius norm. -/
theorem sum_norm_sq_matrix_action_le {K : Type*} [NormedField K]
    (v : ι → K) (A : ι → κ → K) :
    (∑ j, ‖∑ i, v i * A i j‖ ^ 2) ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
  let W := fun i => (WithLp.toLp 2 (A i) : PiLp 2 fun _ : κ => K)
  have h (j : κ) : (∑ i, v i • W i) j = ∑ i, v i * A i j :=
    map_sum (PiLp.projₗ (𝕜 := K) 2 (fun _ : κ => K) j) _ _
  simpa only [PiLp.norm_sq_eq_of_L2, h, W, PiLp.toLp_apply] using norm_sum_smul_sq_le v W

/-- The trace formula for a pair of maps with a common target. -/
theorem LinearMap.trace_adjoint_comp_eq_sum_inner [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] (A B : E →ₗ[𝕜] F) (b : OrthonormalBasis ι 𝕜 E) :
    trace 𝕜 E (A.adjoint ∘ₗ B) = ∑ i, ⟪A (b i), B (b i)⟫_𝕜 := by
  simp only [trace_eq_sum_inner _ b, comp_apply, adjoint_inner_right]

theorem LinearMap.re_trace_adjoint_comp_self [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (A : E →ₗ[𝕜] F) (b : OrthonormalBasis ι 𝕜 E) :
    RCLike.re (trace 𝕜 E (A.adjoint ∘ₗ A)) = ∑ i, ‖A (b i)‖ ^ 2 := by
  simp only [trace_adjoint_comp_eq_sum_inner _ _ b, map_sum, inner_self_eq_norm_sq]

namespace OrthonormalBasis

variable {𝕜 U V : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {ι : Type*} [Fintype ι]

def continuousLinearMapEquiv (b : OrthonormalBasis ι 𝕜 U) :
    (U →L[𝕜] V) ≃L[𝕜] PiLp 2 (fun _ : ι => V) := by
  classical
  exact ((b.toBasis.equivFunL.arrowCongr (ContinuousLinearEquiv.refl 𝕜 V)).trans
    (ContinuousLinearEquiv.piRing ι)).trans
    (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : ι => V)).symm

@[simp] theorem continuousLinearMapEquiv_apply (b : OrthonormalBasis ι 𝕜 U)
    (A : U →L[𝕜] V) (i : ι) : b.continuousLinearMapEquiv A i = A (b i) := by
  classical
  change A (b.toBasis.equivFunL.symm (Pi.single i 1)) = A (b i)
  congr 1

end OrthonormalBasis

namespace ContinuousLinearMap

/-- The Hilbert–Schmidt square bounds the operator norm squared with constant one. -/
theorem opNorm_sq_le_sum_norm_sq_basis (A : E →L[𝕜] F) (b : OrthonormalBasis ι 𝕜 E) :
    ‖A‖ ^ 2 ≤ ∑ i, ‖A (b i)‖ ^ 2 := by
  let S := ∑ i, ‖A (b i)‖ ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (A.opNorm_le_bound (Real.sqrt_nonneg S) ?_) 2).trans_eq (Real.sq_sqrt hS)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hS]
  exact b.norm_map_sq_le_sum A.toLinearMap x

open InnerProductSpace

variable [CompleteSpace E]

/-- The mixed Gram operator representing the pullback of the inner product.
Only the domain has to be complete to represent each functional by a vector. -/
def gramOperator (A B : E →L[𝕜] F) : E →L[𝕜] E :=
  (((toDual 𝕜 E).symm : StrongDual 𝕜 E →L⋆[𝕜] E).comp (toSesqForm A)).comp B

theorem inner_gramOperator (A B : E →L[𝕜] F) (x y : E) :
    ⟪x, A.gramOperator B y⟫_𝕜 = ⟪A x, B y⟫_𝕜 := by
  rw [← inner_conj_symm]
  simp [gramOperator]

theorem gramOperator_eq_adjoint_comp [CompleteSpace F] (A B : E →L[𝕜] F) :
    A.gramOperator B = A.adjoint.comp B := by
  ext y
  exact ext_inner_left 𝕜 fun x => by rw [inner_gramOperator, comp_apply, adjoint_inner_right]

theorem trace_gramOperator_eq_sum_inner (A B : E →L[𝕜] F) (b : OrthonormalBasis ι 𝕜 E) :
    LinearMap.trace 𝕜 E (A.gramOperator B).toLinearMap = ∑ i, ⟪A (b i), B (b i)⟫_𝕜 := by
  simp only [LinearMap.trace_eq_sum_inner _ b, coe_coe, inner_gramOperator]

theorem gramOperator_comp_left (A B : E →L[𝕜] F) (T : E →L[𝕜] E) :
    (A.comp T).gramOperator B = T.adjoint.comp (A.gramOperator B) := by
  ext y
  apply ext_inner_left 𝕜
  intro x
  rw [inner_gramOperator, comp_apply, comp_apply, adjoint_inner_right, inner_gramOperator]

end ContinuousLinearMap

/-! ## The Hilbert–Schmidt pairing on real and complex linear maps -/

namespace ContinuousLinearMap

section
variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [FiniteDimensional 𝕜 U] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

def hilbertSchmidtInner (A C : U →L[𝕜] V) : 𝕜 :=
  ∑ i, inner 𝕜 (A (stdOrthonormalBasis 𝕜 U i)) (C (stdOrthonormalBasis 𝕜 U i))

theorem hilbertSchmidtInner_eq_trace [CompleteSpace U] (A C : U →L[𝕜] V) :
    hilbertSchmidtInner A C = LinearMap.trace 𝕜 U (A.gramOperator C).toLinearMap :=
  (A.trace_gramOperator_eq_sum_inner C (stdOrthonormalBasis 𝕜 U)).symm

theorem hilbertSchmidtInner_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 U) (A C : U →L[𝕜] V) :
    hilbertSchmidtInner A C = ∑ i, inner 𝕜 (A (b i)) (C (b i)) := by
  let _ := FiniteDimensional.complete 𝕜 U
  rw [hilbertSchmidtInner_eq_trace, trace_gramOperator_eq_sum_inner _ _ b]

theorem hilbertSchmidtInner_eq_inner {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 U)
    (A C : U →L[𝕜] V) :
    hilbertSchmidtInner A C =
      inner 𝕜 (b.continuousLinearMapEquiv A) (b.continuousLinearMapEquiv C) := by
  rw [hilbertSchmidtInner_eq_sum b, PiLp.inner_apply]
  simp only [OrthonormalBasis.continuousLinearMapEquiv_apply]

/-- The square of the Hilbert–Schmidt norm is the sum of the energies of
the images of any orthonormal basis. -/
theorem hilbertSchmidtInner_self_eq_sum_norm_sq (A : U →L[𝕜] V)
    (b : OrthonormalBasis ι 𝕜 U) :
    RCLike.re (A.hilbertSchmidtInner A) = ∑ i, ‖A (b i)‖ ^ 2 := by
  rw [hilbertSchmidtInner_eq_sum b]
  simp only [map_sum, inner_self_eq_norm_sq]

/-- The intrinsic Hilbert–Schmidt square controls the operator norm with constant one. -/
theorem opNorm_sq_le_hilbertSchmidtInner (A : U →L[𝕜] V) :
    ‖A‖ ^ 2 ≤ RCLike.re (A.hilbertSchmidtInner A) := by
  rw [A.hilbertSchmidtInner_self_eq_sum_norm_sq (stdOrthonormalBasis 𝕜 U)]
  exact A.opNorm_sq_le_sum_norm_sq_basis _

theorem hilbertSchmidtInner_self_pos {A : U →L[𝕜] V} (hA : A ≠ 0) :
    0 < RCLike.re (A.hilbertSchmidtInner A) :=
  (sq_pos_of_pos (norm_pos_iff.mpr hA)).trans_le A.opNorm_sq_le_hilbertSchmidtInner

theorem hilbertSchmidtInner_self_le_finrank_mul_norm_sq (A : U →L[𝕜] V) :
    RCLike.re (A.hilbertSchmidtInner A) ≤ Module.finrank 𝕜 U * ‖A‖ ^ 2 := by
  let b := stdOrthonormalBasis 𝕜 U
  rw [A.hilbertSchmidtInner_self_eq_sum_norm_sq b]
  calc
    _ ≤ ∑ _i : Fin (Module.finrank 𝕜 U), ‖A‖ ^ 2 := by
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
        (by simpa only [b.orthonormal.norm_eq_one i, mul_one] using A.le_opNorm (b i)) 2
    _ = _ := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Postcomposition by a bounded operator multiplies the Hilbert–Schmidt
norm by at most the operator norm. -/
theorem hilbertSchmidtInner_comp_le {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace 𝕜 W] (T : V →L[𝕜] W) (A : U →L[𝕜] V) :
    RCLike.re ((T.comp A).hilbertSchmidtInner (T.comp A)) ≤
      ‖T‖ ^ 2 * RCLike.re (A.hilbertSchmidtInner A) := by
  let b := stdOrthonormalBasis 𝕜 U
  rw [hilbertSchmidtInner_self_eq_sum_norm_sq _ b,
    hilbertSchmidtInner_self_eq_sum_norm_sq _ b, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2

variable {U' V' : Type*} [NormedAddCommGroup U'] [InnerProductSpace 𝕜 U']
  [FiniteDimensional 𝕜 U'] [NormedAddCommGroup V'] [InnerProductSpace 𝕜 V']

theorem hilbertSchmidtInner_congr (eU : U ≃ₗᵢ[𝕜] U') (eV : V →ₗᵢ[𝕜] V')
    (A C : U →L[𝕜] V) :
    hilbertSchmidtInner
        (eV.toContinuousLinearMap.comp (A.comp eU.symm.toContinuousLinearEquiv.toContinuousLinearMap))
        (eV.toContinuousLinearMap.comp (C.comp eU.symm.toContinuousLinearEquiv.toContinuousLinearMap)) =
      hilbertSchmidtInner A C := by
  rw [hilbertSchmidtInner_eq_sum ((stdOrthonormalBasis 𝕜 U).map eU)]
  simp only [OrthonormalBasis.map_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometry.inner_map_map, hilbertSchmidtInner]

theorem hilbertSchmidtInner_comp_right [CompleteSpace U] (A C : U →L[𝕜] V) (K : U →L[𝕜] U) :
    hilbertSchmidtInner (A.comp K) C = hilbertSchmidtInner A (C.comp K.adjoint) := by
  rw [hilbertSchmidtInner_eq_trace, hilbertSchmidtInner_eq_trace, gramOperator_comp_left]
  exact LinearMap.trace_comp_comm' (A.gramOperator C).toLinearMap K.adjoint.toLinearMap

end

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem hilbertSchmidtInner_comm (A C : U →L[ℝ] V) :
    hilbertSchmidtInner A C = hilbertSchmidtInner C A := by
  simp only [hilbertSchmidtInner, real_inner_comm]

def hilbertSchmidtInnerSL : (U →L[ℝ] V) →L[ℝ] (U →L[ℝ] V) →L[ℝ] ℝ :=
  ∑ i, (innerSL ℝ (E := V)).bilinearComp
    (apply ℝ V (stdOrthonormalBasis ℝ U i))
    (apply ℝ V (stdOrthonormalBasis ℝ U i))

@[simp] theorem hilbertSchmidtInnerSL_apply (A C : U →L[ℝ] V) :
    hilbertSchmidtInnerSL A C = hilbertSchmidtInner A C := by
  simp [hilbertSchmidtInnerSL, hilbertSchmidtInner]

theorem continuous_hilbertSchmidtInner :
    Continuous (fun p : (U →L[ℝ] V) × (U →L[ℝ] V) => hilbertSchmidtInner p.1 p.2) := by
  exact (hilbertSchmidtInnerSL (U := U) (V := V)).continuous₂.congr
    (fun p => hilbertSchmidtInnerSL_apply p.1 p.2)

theorem hilbertSchmidtInner_comp_add_eq_zero (A C : U →L[ℝ] V) (K : U →L[ℝ] U)
    (hK : K.adjoint = -K) :
    hilbertSchmidtInner (A.comp K) C + hilbertSchmidtInner A (C.comp K) = 0 := by
  rw [hilbertSchmidtInner_comp_right, hK, comp_neg]
  rw [← hilbertSchmidtInnerSL_apply, ← hilbertSchmidtInnerSL_apply, map_neg]
  exact neg_add_cancel _

end ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem hilbertSchmidtInner_conjugate_of_inner_eq_mul (e : E ≃L[ℝ] F)
    (c : ℝ) (hc : 0 < c) (hinner : ∀ u v, ⟪e u, e v⟫ = c * ⟪u, v⟫)
    (A C : E →L[ℝ] E) :
    hilbertSchmidtInner
        (e.toContinuousLinearMap.comp (A.comp e.symm.toContinuousLinearMap))
        (e.toContinuousLinearMap.comp (C.comp e.symm.toContinuousLinearMap)) =
      hilbertSchmidtInner A C := by
  let s := Real.sqrt c
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hsq : s ^ 2 = c := Real.sq_sqrt hc.le
  have hcoeff : s⁻¹ * s⁻¹ * c = 1 := by
    rw [← hsq]
    field_simp
  let e₀ : E ≃ₗᵢ[ℝ] F :=
    (Units.mk0 s⁻¹ (inv_ne_zero hs) • e.toLinearEquiv).isometryOfInner (by
      intro u v
      simp only [LinearEquiv.smul_apply, Units.val_mk0, ContinuousLinearEquiv.coe_toLinearEquiv,
        real_inner_smul_left, real_inner_smul_right, hinner]
      calc
        s⁻¹ * (s⁻¹ * (c * ⟪u, v⟫)) = (s⁻¹ * s⁻¹ * c) * ⟪u, v⟫ := by ring
        _ = ⟪u, v⟫ := by rw [hcoeff, one_mul])
  have he₀ (u : E) : e₀ u = s⁻¹ • e u := rfl
  have he₀inv (v : F) : e₀.symm v = s • e.symm v := by
    apply e₀.injective
    rw [e₀.apply_symm_apply, he₀, map_smul, e.apply_symm_apply, smul_smul,
      inv_mul_cancel₀ hs, one_smul]
  have hconj (L : E →L[ℝ] E) :
      e₀.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (L.comp e₀.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
        e.toContinuousLinearMap.comp (L.comp e.symm.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro v
    change e₀ (L (e₀.symm v)) = e (L (e.symm v))
    rw [he₀inv, he₀, map_smul, map_smul, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have h := hilbertSchmidtInner_congr e₀ e₀.toLinearIsometry A C
  change hilbertSchmidtInner
      (e₀.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (A.comp e₀.symm.toContinuousLinearEquiv.toContinuousLinearMap))
      (e₀.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (C.comp e₀.symm.toContinuousLinearEquiv.toContinuousLinearMap)) = _ at h
  simpa only [hconj] using h

end ContinuousLinearMap

end
