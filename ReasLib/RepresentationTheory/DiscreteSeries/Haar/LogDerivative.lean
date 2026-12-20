/-
Source: https://github.com/lsernau/grh-lean
GRH compact, Copyright 2026 Anthropic, PBC. See LICENSES/GRH/NOTICE.
-/

import ReasLib.Analysis.SpecialFunctions.Gaussian.Coordinates
import ReasLib.LinearAlgebra.Determinant.Product
import ReasLib.RepresentationTheory.DiscreteSeries.Haar.SkewCoordinates

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

/-! General lemmas of measure and integration (textbook or folklore).

Part of: Haar measure of U(J) in Cayley coordinates, volume of U(n), polynomial volume growth (known
result; see ReasLib.RepresentationTheory.DiscreteSeries.Haar.RegularRepL2).

This file: Logarithmic derivative on U(J), determinant of congruence and the central circle. -/


open Matrix MeasureTheory Module Real Complex LinearMap Fintype Norms.L2Operator IsHermInvolution
  MatMul
variable {n} [Fintype.{0} n] {J : Matrix n n ℂ} {V W} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] (Φ : V → U J) (p)

/-- The condition that a map Φ from a real normed space to U(J), viewed as matrix-valued, is
real differentiable at the point p. -/
abbrev DifferentiableAtU := DifferentiableAt ℝ (Φ · |>.1.1) p

/-- For Φ: V → U(J), the real linear map v ↦ Φ(p)*J dΦ_p(v), that is the form Jg⁻¹dg pulled back
by Φ at p. -/
noncomputable def logDerivU := mulLeft ℝ ((Φ p).1.1ᴴ * J) ∘ₗ (fderiv ℝ (Φ · |>.1.1) p).1

variable {Φ p} [FiniteDimensional ℝ W]

lemma conjTranspose_logDerivU [IsHermInvolution J] (h : DifferentiableAtU Φ p) v :
  (logDerivU Φ p v)ᴴ = -logDerivU Φ p v := by
  have := congr($(((h.hasFDerivAt.star.mul_const' J).fun_mul' h.hasFDerivAt).fderiv) v)
  simp_all [logDerivU, isHermitian.eq, star, mem_U.1]; grind

lemma logDerivU_mul {Ψ} (h : DifferentiableAtU Φ p) (h' : DifferentiableAtU Ψ p) v :
  logDerivU (fun p ↦ Φ p * Ψ p) p v = (Ψ p).1.1ᴴ * logDerivU Φ p v * (Ψ p).1.1 + logDerivU Ψ p
  v := by simp_all [logDerivU, fderiv_fun_mul']; grind [mem_U]

/-- For a complex n×n matrix C, the congruence S ↦ CᴴSC on skew-hermitian matrices, written in
the real coordinates of `skewOfReal` and `skewCoords`, has determinant of absolute value |det
C|^{2n}. -/
lemma abs_det_skew_congruence (e : _ ≃ₗ[ℝ] V) C L : |(e.1 ∘ₗ skewCoords ∘ₗ mulLeftRight ℝ (Cᴴ, C) ∘ₗ
    @skewOfReal n ∘ₗ L).det| = ‖C.det‖ ^ (2 * card n) * |(e ∘ₗ L).det| := by rw [(?_ : _ ∘ₗ
            _ = _ * e ∘ₗ L), map_mul, abs_mul,
  (skewCoords ∘ₗ mulLeftRight ℝ (Cᴴ, C) ∘ₗ skewOfReal).det_conj e, ← sqrt_mul_self_eq_abs,
  ← det_prodMap, (((skewOfReal.coprod (I • skewOfReal)).linearEquivOfInjective (by
  simp [Function.Injective, skewOfReal, ↓← ext_iff, Complex.ext_iff]; grind) (by simp +arith [
                    finrank_matrix])).eq_toLinearMap_symm_comp (prodMap ..) _).2,
  LinearMap.det_conj, det_mulLeft_mulRight_real Cᴴ C] <;> simp [DFunLike.ext_iff]

/-- Block triangular determinant: if an endomorphism T of V × W (finite-dimensional, real) has
first component (v,w) ↦ Av and its W-to-W block has determinant d, then det T = det A · d. -/
lemma Haar.det_eq_mul_of_block_triangular [FiniteDimensional ℝ V]
    {T : End ℝ (V × W)} (A : End ℝ V) (h : ∀ v, (T v).1 =
  A v.1) {B} (h' : B = snd .. ∘ₗ T ∘ₗ inr .. := by rfl) : T.det = A.det * B.det := by
  rw [h']
  exact LinearMap.det_prod_of_fst A h

variable [IsHermInvolution J] [FiniteDimensional ℝ V]

variable [MeasureSpace V] [BorelSpace V] [(@volume V _).IsAddHaarMeasure] [MeasureSpace W]
  [BorelSpace W] [(@volume W _).IsAddHaarMeasure]

instance : (@volume (V × W) _).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..

/-- For real t, the scalar matrix e^{it}·1 as an element of U(J). -/
noncomputable def circleScalar (t : ℝ) : U J :=
  U.of isUnit ((t * I).exp • 1) (by simp [smul_smul, mul_conj'])
