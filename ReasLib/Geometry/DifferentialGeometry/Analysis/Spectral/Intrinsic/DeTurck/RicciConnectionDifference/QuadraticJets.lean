/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation.Coefficient
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.TensorFamily
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetDifference
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.TameEnvelope

/-!
# Jet estimates for a varying connection

A tensor family is controlled by its second jet at each parameter and its
first or second jet on pairs of parameters. Reindexing and permuting slots
preserve both estimates. Composition then bounds a quadratic expression and
its difference from the same two linear estimates.

For the quadratic Ricci kernel the parameter is the perturbed metric. Both
weights come from the connection difference alone, so the estimates apply
before any choice of a perturbation radius or a time-dependent path.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.RSTensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M]
  [sigmaCompactSpace : SigmaCompactSpace M]

/-- The two paired and four composed contractions of the quadratic curvature
term. Keeping the input rank arbitrary covers tensors and their coefficients. -/
def quadraticCurvatureSum (g : SmoothRiemannianMetric I M) {r : ℕ}
    (X Y : SmoothCcTensor g r 4) : SmoothCcTensor g r 4 :=
  ccOperatorFieldComp g r 4 4 (permCoeff g (Equiv.swap (0 : Fin 4) 1)) X + X +
    ccOperatorFieldComp g r 4 4 (permCoeff g lrPermA) Y +
    ccOperatorFieldComp g r 4 4 (permCoeff g (Equiv.swap (0 : Fin 4) 2)) Y +
    ccOperatorFieldComp g r 4 4 (permCoeff g lrPermB) Y +
    ccOperatorFieldComp g r 4 4 (permCoeff g lrPermC) Y

/-- Bilinear form of the quadratic curvature term. -/
def quadraticCurvatureProduct (g : SmoothRiemannianMetric I M) {r : ℕ}
    (Φ : SmoothCcTensor g 3 4) (Z : SmoothCcTensor g r 3) : SmoothCcTensor g r 4 :=
  quadraticCurvatureSum g (ccOperatorFieldComp g r 3 4 Φ Z)
    (ccOperatorFieldComp g r 3 4 Φ
      (ccOperatorFieldComp g r 3 3 (permCoeff g (Equiv.swap (0 : Fin 3) 1)) Z))

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem connectionDifferenceQuadraticCurvatureTerm_eq_product (g gm : SmoothRiemannianMetric I M) :
    connectionDifferenceQuadraticCurvatureTerm g gm =
      quadraticCurvatureProduct g
        (bilinearSlotInsertionCoefficient g 2 (connectionDifferenceEndomorphism g gm))
        (connectionDifferenceMetricLoweredTensor g gm) := by
  simp only [connectionDifferenceQuadraticCurvatureTerm, connectionDifferenceQuadraticPairedTensor,
    connectionDifferenceQuadraticComposedTensor, quadraticCurvatureProduct, quadraticCurvatureSum,
    operatorFieldComposition_permCoeff_zero]

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem quadraticCurvatureProduct_sub (g : SmoothRiemannianMetric I M) {r : ℕ}
    (Φ Ψ : SmoothCcTensor g 3 4) (Z W : SmoothCcTensor g r 3) :
    quadraticCurvatureProduct g Φ Z - quadraticCurvatureProduct g Ψ W =
      quadraticCurvatureProduct g Ψ (Z - W) + quadraticCurvatureProduct g (Φ - Ψ) Z := by
  simp only [quadraticCurvatureProduct, quadraticCurvatureSum, operatorFieldComposition_sub_left,
    operatorFieldComposition_sub_right]
  abel

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem operatorFieldApply_quadraticCurvatureProduct (g : SmoothRiemannianMetric I M) {r : ℕ}
    (Φ : SmoothCcTensor g 3 4) (Z : SmoothCcTensor g r 3) (T : SmoothCcTensor g 0 r) :
    operatorFieldApply g r 4 (quadraticCurvatureProduct g Φ Z) T =
      quadraticCurvatureProduct g Φ (operatorFieldApply g r 3 Z T) := by
  simp only [quadraticCurvatureProduct, quadraticCurvatureSum, operatorFieldApplication_add_left,
    ← operatorFieldApplication_assoc, operatorFieldComposition_zero_eq_operatorFieldApply]

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem JointlySmoothCcTensorFamily.curvatureProduct
    (g : SmoothRiemannianMetric I M) {r : ℕ} {S : Set ℝ}
    {Φ : ℝ → SmoothCcTensor g 3 4} {Z : ℝ → SmoothCcTensor g r 3}
    (hΦ : JointlySmoothCcTensorFamily g 3 4 S Φ)
    (hZ : JointlySmoothCcTensorFamily g r 3 S Z) :
    JointlySmoothCcTensorFamily g r 4 S (fun t => quadraticCurvatureProduct g (Φ t) (Z t)) := by
  have hX := JointlySmoothCcTensorFamily.comp g hΦ hZ
  have hY := JointlySmoothCcTensorFamily.comp g hΦ (JointlySmoothCcTensorFamily.comp g
    (JointlySmoothCcTensorFamily.const g (permCoeff g (Equiv.swap (0 : Fin 3) 1))) hZ)
  unfold quadraticCurvatureProduct quadraticCurvatureSum
  repeat' apply JointlySmoothCcTensorFamily.add g
  all_goals first
    | exact hX
    | exact JointlySmoothCcTensorFamily.comp g (JointlySmoothCcTensorFamily.const g _) hX
    | exact JointlySmoothCcTensorFamily.comp g (JointlySmoothCcTensorFamily.const g _) hY

theorem covariantJetNormSq_quadraticCurvatureSum_le (g : SmoothRiemannianMetric I M)
    {k r : ℕ} {X Y : SmoothCcTensor g r 4} {K : ℝ}
    (hX : covariantJetNormSq g k X ≤ K) (hY : covariantJetNormSq g k Y ≤ K) :
    covariantJetNormSq g k (quadraticCurvatureSum g X Y) ≤ 36 * K := by
  let F := ![ccOperatorFieldComp g r 4 4 (permCoeff g (Equiv.swap (0 : Fin 4) 1)) X, X,
    ccOperatorFieldComp g r 4 4 (permCoeff g lrPermA) Y,
    ccOperatorFieldComp g r 4 4 (permCoeff g (Equiv.swap (0 : Fin 4) 2)) Y,
    ccOperatorFieldComp g r 4 4 (permCoeff g lrPermB) Y,
    ccOperatorFieldComp g r 4 4 (permCoeff g lrPermC) Y]
  have h := covariantJetNormSq_sum_le_card_sq g k Finset.univ F (K := K) (by
    intro i _
    fin_cases i <;> simp [F, covariantJetNormSq_comp_permCoeff] <;> first | exact hX | exact hY)
  norm_num [Fin.sum_univ_succ, F, quadraticCurvatureSum, add_assoc] at h ⊢
  exact h

theorem covariantJetNormSq_quadraticCurvatureProduct_le (g : SmoothRiemannianMetric I M)
    {k m n r : ℕ} {C : ℝ}
    (h : ∀ (Φ : SmoothCcTensor g 3 4) (Z : SmoothCcTensor g r 3),
      covariantJetNormSq g k (ccOperatorFieldComp g r 3 4 Φ Z) ≤
        C * covariantJetNormSq g m Φ * covariantJetNormSq g n Z)
    (Φ : SmoothCcTensor g 3 4) (Z : SmoothCcTensor g r 3) :
    covariantJetNormSq g k (quadraticCurvatureProduct g Φ Z) ≤
      36 * (C * covariantJetNormSq g m Φ * covariantJetNormSq g n Z) := by
  unfold quadraticCurvatureProduct
  refine covariantJetNormSq_quadraticCurvatureSum_le g (h Φ Z) ?_
  refine (h Φ _).trans_eq ?_
  rw [covariantJetNormSq_comp_permCoeff]

/-- The product estimate for one varying factor at a time handles both the
first and second Sobolev difference bounds. -/
theorem exists_quadraticCurvatureProduct_difference_bound
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (r k : ℕ) (hk : k = 1 ∨ k = 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Φ Ψ : SmoothCcTensor g 3 4) (Z W : SmoothCcTensor g r 3),
      covariantJetNormSq g k (quadraticCurvatureProduct g Φ Z -
          quadraticCurvatureProduct g Ψ W) ≤
        C * (covariantJetNormSq g 2 Ψ * covariantJetNormSq g k (Z - W) +
          covariantJetNormSq g k (Φ - Ψ) * covariantJetNormSq g 2 Z) := by
  obtain ⟨C, hC, ha, hb⟩ := exists_mixed_operatorFieldComposition_jet_bound hDim g r 3 4 hk
  refine ⟨72 * C, by positivity, fun Φ Ψ Z W => ?_⟩
  rw [quadraticCurvatureProduct_sub]
  refine (covariantJetNormSq_add_le g k _ _).trans ?_
  have h1 := covariantJetNormSq_quadraticCurvatureProduct_le g ha Ψ (Z - W)
  have h2 := covariantJetNormSq_quadraticCurvatureProduct_le g hb (Φ - Ψ) Z
  linarith only [h1, h2]

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem riemannCurvatureCoefficientField_sub
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2) :
    riemannCurvatureCoefficientField g T - riemannCurvatureCoefficientField g U =
      riemannCurvatureCoefficientField g (T - U) := by
  simp only [riemannCurvatureCoefficientField, ← operatorFieldComposition_add_left]
  rw [operatorFieldComposition_sub_right]

theorem exists_riemannCurvatureCoefficientField_covariantJetNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g 0 2),
        covariantJetNormSq g 2
            (riemannCurvatureCoefficientField g T) ≤
          C * covariantJetNormSq g 2 T := by
  obtain ⟨C₀, hC₀, happ⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le hDim g 0 2 4
  let F := riemannLoweredContractionA g + riemannLoweredContractionB g
  refine ⟨C₀ * covariantJetNormSq g 2 F, mul_nonneg hC₀ (covariantJetNormSq_nonneg g F), ?_⟩
  intro T
  rw [riemannCurvatureCoefficientField, ← operatorFieldComposition_add_left]
  exact happ F T

/-- Half of the radial parameter scales the curvature action in the affine
DeTurck decomposition. This estimate also applies to a difference of inputs. -/
theorem radial_curvature_jet_le
    {g : SmoothRiemannianMetric I M} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {m : ℕ} {C R : ℝ} (hC : 0 ≤ C)
    (hcurv : ∀ T : SmoothCcTensor g 0 2,
      covariantJetNormSq g m (riemannCurvatureCoefficientField g T) ≤ C * covariantJetNormSq g m T)
    {T : SmoothCcTensor g 0 2} (hT : covariantJetNormSq g m T ≤ R) :
    covariantJetNormSq g m ((-(s / 2)) • riemannCurvatureCoefficientField g T) ≤ C * R := by
  have h : |-(s / 2)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (div_nonneg hs.1 (by norm_num))]
    linarith [hs.2]
  exact covariantJetNormSq_smul_le h ((hcurv T).trans (mul_le_mul_of_nonneg_left hT hC))

theorem exists_connectionDifferenceQuadraticCurvatureTerm_covariantJetNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gm : SmoothRiemannianMetric I M),
        covariantJetNormSq g 2
            (connectionDifferenceQuadraticCurvatureTerm g gm) ≤
          C * (covariantJetNormSq g 2
                (bilinearSlotInsertionCoefficient g 2
                  (connectionDifferenceEndomorphism g gm)) *
              covariantJetNormSq g 2
                (connectionDifferenceMetricLoweredTensor g gm)) := by
  obtain ⟨Ca, hCa, happ⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le hDim g 0 3 4
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  refine ⟨36 * Ca, by positivity, fun gm => ?_⟩
  rw [connectionDifferenceQuadraticCurvatureTerm_eq_product]
  refine (covariantJetNormSq_quadraticCurvatureProduct_le g happ _ _).trans_eq ?_
  ring

theorem exists_connectionDifferenceQuadraticCurvatureTerm_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (k : ℕ) (hk : k = 1 ∨ k = 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (gT gU : SmoothRiemannianMetric I M),
      covariantJetNormSq g k (connectionDifferenceQuadraticCurvatureTerm g gT -
          connectionDifferenceQuadraticCurvatureTerm g gU) ≤
        C * (covariantJetNormSq g 2
              (bilinearSlotInsertionCoefficient g 2 (connectionDifferenceEndomorphism g gU)) *
            covariantJetNormSq g k (connectionDifferenceMetricLoweredTensor g gT -
              connectionDifferenceMetricLoweredTensor g gU) +
          covariantJetNormSq g k
              (bilinearSlotInsertionCoefficient g 2 (connectionDifferenceEndomorphism g gT) -
                bilinearSlotInsertionCoefficient g 2 (connectionDifferenceEndomorphism g gU)) *
            covariantJetNormSq g 2 (connectionDifferenceMetricLoweredTensor g gT)) := by
  obtain ⟨C, hC, h⟩ := exists_quadraticCurvatureProduct_difference_bound hDim g 0 k hk
  refine ⟨C, hC, fun gT gU => ?_⟩
  rw [connectionDifferenceQuadraticCurvatureTerm_eq_product,
    connectionDifferenceQuadraticCurvatureTerm_eq_product]
  exact h _ _ _ _

/-- A uniform bound on squared jet norms with a prescribed weight. -/
def HasJetBound {ι : Type*} (g : SmoothRiemannianMetric I M) (k : ℕ)
    (a : ι → ℝ) {r s : ℕ} (F : ι → SmoothCcTensor g r s) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, covariantJetNormSq g k (F i) ≤ C * a i

/-- A second-order bound and a difference bound of order `k`. -/
structure HasTameJetBounds {ι : Type*} (g : SmoothRiemannianMetric I M) (k : ℕ)
    (a : ι → ℝ) (d : ι → ι → ℝ) {r s : ℕ} (F : ι → SmoothCcTensor g r s) : Prop where
  bound : HasJetBound g 2 a F
  difference : HasJetBound g k (fun p : ι × ι => d p.1 p.2) (fun p => F p.1 - F p.2)

section
variable {ι : Type*} {g : SmoothRiemannianMetric I M}
    {p r s k : ℕ} {a b : ι → ℝ} {d : ι → ι → ℝ}
    {F G : ι → SmoothCcTensor g r s}

omit [CompactSpace M] [BoundarylessManifold I M] in
theorem HasJetBound.add (hF : HasJetBound g k a F) (hG : HasJetBound g k a G) :
    HasJetBound g k a (fun i => F i + G i) := by
  obtain ⟨A, hA, ha⟩ := hF
  obtain ⟨B, hB, hb⟩ := hG
  refine ⟨2 * (A + B), by positivity, fun i => ?_⟩
  rw [mul_assoc, add_mul]
  exact (covariantJetNormSq_add_le g k _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add (ha i) (hb i)) (by norm_num))

theorem HasJetBound.extendSlot (hF : HasJetBound g k a F) :
    HasJetBound g k a (fun i => slotExtend g r s (F i)) := by
  obtain ⟨A, hA, ha⟩ := hF
  refine ⟨(Module.finrank ℝ E : ℝ) * A, by positivity, fun i => ?_⟩
  rw [mul_assoc]
  exact (covariantJetNormSq_slotExtend_le g r s _).trans
    (mul_le_mul_of_nonneg_left (ha i) (Nat.cast_nonneg _))

theorem HasJetBound.reindex (hF : HasJetBound g k a F) (ρ : Equiv.Perm (Fin r)) :
    HasJetBound g k a (fun i => reindexCoefficientInputSlots g r s (F i) ρ) := by
  simpa only [HasJetBound, covariantJetNormSq_reindexCoefficientInputSlots] using hF

theorem HasJetBound.permute (hF : HasJetBound g k a F) (ρ : Equiv.Perm (Fin s)) :
    HasJetBound g k a (fun i => ccOperatorFieldComp g r s s (permCoeff g ρ) (F i)) := by
  simpa only [HasJetBound, covariantJetNormSq_comp_permCoeff] using hF

omit [CompactSpace M] [BoundarylessManifold I M] in
theorem HasTameJetBounds.add (hF : HasTameJetBounds g k a d F)
    (hG : HasTameJetBounds g k a d G) :
    HasTameJetBounds g k a d (fun i => F i + G i) := by
  refine ⟨hF.bound.add hG.bound, ?_⟩
  simpa only [add_sub_add_comm] using hF.difference.add hG.difference

theorem HasTameJetBounds.extendSlot (hF : HasTameJetBounds g k a d F) :
    HasTameJetBounds g k a d (fun i => slotExtend g r s (F i)) := by
  exact ⟨hF.bound.extendSlot, by simpa only [slotExtend_sub] using hF.difference.extendSlot⟩

theorem HasTameJetBounds.reindex (hF : HasTameJetBounds g k a d F)
    (ρ : Equiv.Perm (Fin r)) :
    HasTameJetBounds g k a d (fun i => reindexCoefficientInputSlots g r s (F i) ρ) := by
  exact ⟨hF.bound.reindex ρ, by
    simpa only [reindexCoefficientInputSlots_sub] using hF.difference.reindex ρ⟩

theorem HasTameJetBounds.permute (hF : HasTameJetBounds g k a d F)
    (ρ : Equiv.Perm (Fin s)) :
    HasTameJetBounds g k a d
      (fun i => ccOperatorFieldComp g r s s (permCoeff g ρ) (F i)) := by
  exact ⟨hF.bound.permute ρ, by
    simpa only [operatorFieldComposition_sub_right] using hF.difference.permute ρ⟩

omit [BoundarylessManifold I M] in
theorem HasTameJetBounds.comp {V : ι → SmoothCcTensor g p r}
    (hF : HasTameJetBounds g k a d F) (hV : HasTameJetBounds g k a d V)
    (hDim : Module.finrank ℝ E = 3) (hk : k = 1 ∨ k = 2)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i j, 0 ≤ d i j) :
    HasTameJetBounds g k (fun i => a i ^ 2) (fun i j => (a i + a j) * d i j)
      (fun i => ccOperatorFieldComp g p r s (F i) (V i)) := by
  obtain ⟨A, hA, hf⟩ := hF.bound
  obtain ⟨B, hB, hv⟩ := hV.bound
  constructor
  · obtain ⟨K, hK, h⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le hDim g p r s
    refine ⟨K * A * B, by positivity, fun i => ?_⟩
    exact (covariantJetNormSq_operatorFieldComposition_le_of_bound hK
      (h _ _) (hf i) (hv i)).trans_eq (by ring)
  obtain ⟨C, hC, hl, hr⟩ := exists_mixed_operatorFieldComposition_jet_bound hDim g p r s hk
  obtain ⟨D, hD, hdf⟩ := hF.difference
  obtain ⟨P, hP, hdv⟩ := hV.difference
  refine ⟨2 * C * max (D * B) (A * P), by positivity, fun q => ?_⟩
  rcases q with ⟨i, j⟩
  dsimp only
  have h := covariantJetNormSq_operatorFieldComposition_sub_le hC hC hr hl
    (hdf (i, j)) (hv i) (hf j) (hdv (i, j))
  dsimp only at h
  refine h.trans ?_
  have hx := mul_le_mul_of_nonneg_right (le_max_left (D * B) (A * P))
    (mul_nonneg hC (mul_nonneg (ha i) (hd i j)))
  have hy := mul_le_mul_of_nonneg_right (le_max_right (D * B) (A * P))
    (mul_nonneg hC (mul_nonneg (ha j) (hd i j)))
  linarith only [hx, hy]

end

/-- Both jet estimates for all six contractions. The constant is independent
of the two metrics and of all radii used to parametrize the perturbation. -/
theorem ricciConnectionDifferenceQuadraticKernel_jetBounds
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    HasTameJetBounds g k
      (fun gm : SmoothRiemannianMetric I M =>
        covariantJetNormSq g 2 (connectionDifferenceSection gm g) ^ 2)
      (fun gm gn =>
        (covariantJetNormSq g 2 (connectionDifferenceSection gm g) +
          covariantJetNormSq g 2 (connectionDifferenceSection gn g)) *
        covariantJetNormSq g k (connectionDifferenceSection gm g -
          connectionDifferenceSection gn g))
      (fun gm => ricciConnectionDifferenceQuadraticKernel g gm) := by
  let A (gm : SmoothRiemannianMetric I M) := connectionDifferenceSection gm g
  let a gm := covariantJetNormSq g 2 (A gm)
  let d gm gn := covariantJetNormSq g k (A gm - A gn)
  have ha : ∀ i, 0 ≤ a i := fun _ => covariantJetNormSq_nonneg g _
  have hd : ∀ i j, 0 ≤ d i j := fun _ _ => covariantJetNormSq_nonneg g _
  have hA : HasTameJetBounds g k a d A := by
    constructor
    · exact ⟨1, zero_le_one, fun i => by simp only [a, one_mul, le_refl]⟩
    · exact ⟨1, zero_le_one, fun q => by simp only [d, one_mul, le_refl]⟩
  have hi : HasTameJetBounds g k a d (fun gm =>
      connectionDifferenceContrInsertionInnerField (I := I) g gm) := by
    simpa only [A, connectionDifferenceContrInsertionInnerField_eq_reindex_slotExtend]
      using hA.extendSlot.reindex perm210
  have ho : HasTameJetBounds g k a d (fun gm =>
      connectionDifferenceContravariantInsertionField (I := I) g gm) := by
    simpa only [A, connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two]
      using hA.extendSlot.extendSlot.reindex connectionDifferenceContrInsertionReindexPerm
  have hswap := ho.comp (hi.permute perm3102) hDim hk ha hd
  have hrot := ho.comp (hi.permute perm3120) hDim hk ha hd
  have hdir := ho.comp hi hDim hk ha hd
  have h0 := hswap.permute perm43201
  have h1 := (hswap.permute perm42301).reindex perm210
  have h2 := hrot.permute perm43102
  have h3 := (hdir.permute perm41302).reindex perm210
  have h4 := hdir.permute perm41203
  have h5 := (hrot.permute perm42103).reindex perm210
  exact ((((h0.add h1).add h2).add h3).add h4).add h5

/-- Specialization to a common bound on the two connections. -/
theorem exists_ricciQuadraticKernel_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (gm gn : SmoothRiemannianMetric I M) (R D : ℝ),
      covariantJetNormSq g 2 (connectionDifferenceSection gm g) ≤ R ^ 2 →
      covariantJetNormSq g 2 (connectionDifferenceSection gn g) ≤ R ^ 2 →
      covariantJetNormSq g k (connectionDifferenceSection gm g -
        connectionDifferenceSection gn g) ≤ D ^ 2 →
      covariantJetNormSq g k (ricciConnectionDifferenceQuadraticKernel g gm -
        ricciConnectionDifferenceQuadraticKernel g gn) ≤ (C * R * D) ^ 2 := by
  obtain ⟨K, hK, hb⟩ := (ricciConnectionDifferenceQuadraticKernel_jetBounds hDim g hk).difference
  refine ⟨Real.sqrt (2 * K), Real.sqrt_nonneg _, fun gm gn R D hm hn hd => ?_⟩
  specialize hb (gm, gn)
  dsimp only at hb
  refine hb.trans ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * K)]
  rw [show 2 * K * R ^ 2 * D ^ 2 = K * ((R ^ 2 + R ^ 2) * D ^ 2) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (add_le_add hm hn) hd (covariantJetNormSq_nonneg g _) (by positivity)) hK

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
