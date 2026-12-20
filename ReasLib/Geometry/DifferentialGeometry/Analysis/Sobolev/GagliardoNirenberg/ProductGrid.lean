/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.TensorRS
import ReasLib.MeasureTheory.Integral.Holder.Weighted

/-! # Products of covariant derivatives of tensors of arbitrary type

The same Gagliardo–Nirenberg constants work for every pair of ranks.
The explicit bound controls a triangular sum over all derivative orders
whose sum is at most `k`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

noncomputable def gnGridCoeff
    (g : SmoothRiemannianMetric I M) (m : ℕ) : ℝ :=
  if 1 ≤ m then
    DifferentialGeometry.Analysis.Sobolev.Tensor.gnRsConst
      (Module.finrank ℝ E) m
      (Real.sqrt ((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ).toReal)
  else 0

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem gnGridCoeff_nonneg
    (g : SmoothRiemannianMetric I M) (m : ℕ) :
    0 ≤ gnGridCoeff (I := I) (M := M) g m := by
  unfold gnGridCoeff
  split
  · unfold DifferentialGeometry.Analysis.Sobolev.Tensor.gnRsConst
    exact mul_nonneg (pow_nonneg (le_trans zero_le_one
      (le_trans (le_max_right _ _) (le_max_left _ _))) _) (sq_nonneg _)
  · exact le_refl 0

noncomputable def gridRsConst
    (g : SmoothRiemannianMetric I M) (k : ℕ) : ℝ :=
  (k + 1) ^ 2 *
    (1 + ∑ m ∈ Finset.range (k + 1),
      gnGridCoeff (I := I) (M := M) g m * gnGridCoeff (I := I) (M := M) g m)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem gridRsConst_nonneg
    (g : SmoothRiemannianMetric I M) (k : ℕ) :
    0 ≤ gridRsConst (I := I) (M := M) g k := by
  unfold gridRsConst
  apply mul_nonneg
  · positivity
  · exact add_nonneg zero_le_one (Finset.sum_nonneg (fun m _ =>
      mul_nonneg (gnGridCoeff_nonneg (I := I) (M := M) g m)
        (gnGridCoeff_nonneg (I := I) (M := M) g m)))

/-- Squared norm at a point of the derivative of order `i`. -/
noncomputable abbrev iteratedCovGradFiberNormSq {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (S : SmoothCcTensor g r s) (i : ℕ) (x : M) : ℝ :=
  riemannianFiberNormSq g r (s + i) x ((iteratedCovGrad g r s i S).toSection x)

variable {g : SmoothRiemannianMetric I M} {r s r' s' : ℕ}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem continuous_iteratedCovGradFiberNormSq (S : SmoothCcTensor g r s) (i : ℕ) :
    Continuous (iteratedCovGradFiberNormSq S i) :=
  (iteratedCovGrad g r s i S).continuous_riemannianFiberNormSq

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem iteratedCovGradFiberNormSq_nonneg (S : SmoothCcTensor g r s) (i : ℕ) (x : M) :
    0 ≤ iteratedCovGradFiberNormSq S i x := riemannianFiberNormSq_nonneg g _ _ x _

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem integrable_iteratedCovGradFiberNormSq_mul
    (S : SmoothCcTensor g r s) (T : SmoothCcTensor g r' s') (i j : ℕ) :
    Integrable (fun x => iteratedCovGradFiberNormSq S i x * iteratedCovGradFiberNormSq T j x)
      (riemannianVolumeMeasure I M g) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  exact ((continuous_iteratedCovGradFiberNormSq S i).mul
    (continuous_iteratedCovGradFiberNormSq T j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] in
private theorem integral_mul_jet_zero_le
    (S : SmoothCcTensor g r s) (T : SmoothCcTensor g r' s') {A : ℝ}
    (hS : ∀ x, iteratedCovGradFiberNormSq S 0 x ≤ A ^ 2) (j : ℕ) :
    (∫ x, iteratedCovGradFiberNormSq S 0 x * iteratedCovGradFiberNormSq T j x
      ∂riemannianVolumeMeasure I M g) ≤ A ^ 2 * ‖iteratedCovGrad g r' s' j T‖ ^ 2 := by
  rw [norm_sq_eq_integral_riemannianFiberNormSq, ← integral_const_mul]
  exact integral_mono_of_nonneg
    (Eventually.of_forall fun x => mul_nonneg (iteratedCovGradFiberNormSq_nonneg S 0 x)
      (iteratedCovGradFiberNormSq_nonneg T j x))
    ((integrable_riemannianFiberNormSq_toSection g _ _ _).const_mul _)
    (Eventually.of_forall fun x => mul_le_mul_of_nonneg_right (hS x)
      (iteratedCovGradFiberNormSq_nonneg T j x))

private theorem integral_jet_power_le
    (S : SmoothCcTensor g r s) {A : ℝ} (hA : 0 ≤ A)
    (hS : ∀ x, iteratedCovGradFiberNormSq S 0 x ≤ A ^ 2)
    {i k : ℕ} (hi : 0 < i) (hik : i < k) :
    (∫ x, iteratedCovGradFiberNormSq S i x ^ ((k : ℝ) / i) ∂riemannianVolumeMeasure I M g) ^
        ((i : ℝ) / k) ≤
      gnGridCoeff g k * (A ^ 2) ^ (1 - (i : ℝ) / k) *
        (‖iteratedCovGrad g r s k S‖ ^ 2) ^ ((i : ℝ) / k) := by
  have hk : 1 ≤ k := by omega
  have h := (Tensor.gn_rs_bound g r s k hk).2 S A hA hS i hi hik
  rw [gnGridCoeff, ite_eq_left hk, ← Real.rpow_two A, ← Real.rpow_mul hA,
    ← Real.rpow_two ‖_‖, ← Real.rpow_mul (norm_nonneg _), SmoothCcTensor.norm_def]
  rw [mul_div_assoc] at h
  exact h

/-- A single product of derivatives of total order `k`. With `t = 1` this
gives the symmetric two-term estimate. When `j > 0`, one may make the
coefficient of the highest derivative of `S` arbitrarily small. -/
theorem integral_iteratedCovGradFiberNormSq_mul_le
    (S : SmoothCcTensor g r s) (T : SmoothCcTensor g r' s') {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hS : ∀ x, iteratedCovGradFiberNormSq S 0 x ≤ A ^ 2)
    (hT : ∀ x, iteratedCovGradFiberNormSq T 0 x ≤ B ^ 2)
    {i j k : ℕ} (hk : i + j = k) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hj : 0 < j ∨ t = 1) :
    (∫ x, iteratedCovGradFiberNormSq S i x * iteratedCovGradFiberNormSq T j x
      ∂riemannianVolumeMeasure I M g) ≤
      (1 + gnGridCoeff g k ^ 2) * (t * (B ^ 2 * ‖iteratedCovGrad g r s k S‖ ^ 2) +
        (1 / t) ^ k * (A ^ 2 * ‖iteratedCovGrad g r' s' k T‖ ^ 2)) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hconst : 1 ≤ 1 + gnGridCoeff g k ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [zero_add] at hk
    subst j
    refine (integral_mul_jet_zero_le S T hS k).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hconst)
    exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (one_le_div ht |>.mpr ht1)))
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · rw [Nat.add_zero] at hk
    subst i
    rw [hj.resolve_left (by omega), one_mul]
    simp_rw [mul_comm (iteratedCovGradFiberNormSq S k _)]
    exact (integral_mul_jet_zero_le T S hT k).trans <|
      (le_add_of_nonneg_right (by positivity)).trans (le_mul_of_one_le_left (by positivity) hconst)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let a := (i : ℝ) / k
  let b := (j : ℝ) / k
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hab : a + b = 1 := by
    unfold a b
    rw [← add_div, ← Nat.cast_add, hk, div_self hk'.ne']
  have hpq : ((k : ℝ) / i).HolderConjugate ((k : ℝ) / j) := by
    rw [Real.holderConjugate_iff, inv_div, inv_div]
    exact ⟨(one_lt_div (Nat.cast_pos.mpr hi)).mpr (by exact_mod_cast (show i < k by omega)), hab⟩
  have h := MeasureTheory.Holder.integral_mul_le (μ := riemannianVolumeMeasure I M g)
    (continuous_iteratedCovGradFiberNormSq S i) (continuous_iteratedCovGradFiberNormSq T j)
    (iteratedCovGradFiberNormSq_nonneg S i) (iteratedCovGradFiberNormSq_nonneg T j) hpq
  rw [one_div_div, one_div_div] at h
  have hC := gnGridCoeff_nonneg g k
  refine h.trans ((mul_le_mul (integral_jet_power_le S hA hS hi (show i < k by omega))
    (integral_jet_power_le T hB hT hj' (show j < k by omega))
    (Real.rpow_nonneg (integral_nonneg fun x =>
      Real.rpow_nonneg (iteratedCovGradFiberNormSq_nonneg T j x) _) _) (by positivity)).trans ?_)
  have hratio : a ≤ (k : ℝ) * b := by
    unfold a b
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hk'.le
    exact_mod_cast (show i ≤ k * j from (show i ≤ k by omega).trans (Nat.le_mul_of_pos_right k hj'))
  let X := B ^ 2 * ‖iteratedCovGrad g r s k S‖ ^ 2
  let Y := A ^ 2 * ‖iteratedCovGrad g r' s' k T‖ ^ 2
  have hX : 0 ≤ X := by unfold X; positivity
  have hY : 0 ≤ Y := by unfold Y; positivity
  refine le_trans ?_ (mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (MeasureTheory.Holder.scaled_young ha hb hab hratio hX hY ht ht1)
    (by positivity) (by positivity))
  rw [show 1 - (i : ℝ) / k = b from sub_eq_of_eq_add' hab.symm,
    show 1 - (j : ℝ) / k = a from sub_eq_of_eq_add hab.symm]
  dsimp only [X, Y, a, b]
  rw [Real.mul_rpow (sq_nonneg _) (sq_nonneg _), Real.mul_rpow (sq_nonneg _) (sq_nonneg _)]
  exact le_of_eq (by ring)

theorem grid_rs_bound
    (g : SmoothRiemannianMetric I M) (r₁ r₂ s₁ s₂ k : ℕ) :
    0 ≤ gridRsConst (I := I) (M := M) g k ∧
      ∀ (S : SmoothCcTensor g r₁ s₁) (T : SmoothCcTensor g r₂ s₂)
        (ΛS ΛT : ℝ), 0 ≤ ΛS → 0 ≤ ΛT →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g r₁ s₁ x (S.toSection x) ≤ ΛS ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g r₂ s₂ x (T.toSection x) ≤ ΛT ^ 2) →
        MeasureTheory.Integrable
            (fun x => ∑ i ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g r₁ (s₁ + i) x
                  ((iteratedCovGrad (I := I) g r₁ s₁ i S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - i),
                    riemannianFiberNormSq (I := I) (M := M) g r₂ (s₂ + l) x
                      ((iteratedCovGrad (I := I) g r₂ s₂ l T).toSection x))
            (riemannianVolumeMeasure (I := I) (M := M) g) ∧
          (∫ x, (∑ i ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g r₁ (s₁ + i) x
                  ((iteratedCovGrad (I := I) g r₁ s₁ i S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - i),
                    riemannianFiberNormSq (I := I) (M := M) g r₂ (s₂ + l) x
                      ((iteratedCovGrad (I := I) g r₂ s₂ l T).toSection x))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
            gridRsConst (I := I) (M := M) g k *
              (ΛT ^ 2 * ∑ i ∈ Finset.range (k + 1),
                  ‖iteratedCovGrad (I := I) g r₁ s₁ i S‖ ^ 2
                + ΛS ^ 2 * ∑ l ∈ Finset.range (k + 1),
                  ‖iteratedCovGrad (I := I) g r₂ s₂ l T‖ ^ 2) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  refine ⟨gridRsConst_nonneg g k, ?_⟩
  intro S T A B hA hB hS hT
  let μ := riemannianVolumeMeasure I M g
  let F := iteratedCovGradFiberNormSq S
  let G := iteratedCovGradFiberNormSq T
  let K := 1 + ∑ m ∈ Finset.range (k + 1), gnGridCoeff g m ^ 2
  have hK (m) (hm : m ≤ k) : 1 + gnGridCoeff g m ^ 2 ≤ K :=
    add_le_add le_rfl (Finset.single_le_sum (f := fun i => gnGridCoeff g i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega)))
  have hK₀ : 0 ≤ K := by unfold K; positivity
  let Z := B ^ 2 * ∑ i ∈ Finset.range (k + 1), ‖iteratedCovGrad g r₁ s₁ i S‖ ^ 2 +
    A ^ 2 * ∑ j ∈ Finset.range (k + 1), ‖iteratedCovGrad g r₂ s₂ j T‖ ^ 2
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hcell (i j : ℕ) (h : i + j ≤ k) : (∫ x, F i x * G j x ∂μ) ≤ K * Z := by
    have hm := integral_iteratedCovGradFiberNormSq_mul_le S T hA hB hS hT
      (show i + j = i + j from rfl) one_pos le_rfl (Or.inr rfl)
    simp only [div_one, one_pow, one_mul] at hm
    refine hm.trans (mul_le_mul (hK _ h) (add_le_add ?_ ?_) (by positivity) hK₀)
    · exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun a => ‖iteratedCovGrad g r₁ s₁ a S‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun a => ‖iteratedCovGrad g r₂ s₂ a T‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))) (sq_nonneg _)
  let H (i : ℕ) (x : M) := F i x * ∑ j ∈ Finset.range (k + 1 - i), G j x
  have hH (i) : Integrable (H i) μ :=
    ((continuous_iteratedCovGradFiberNormSq S i).mul (continuous_finsetSum _
      (fun j _ => continuous_iteratedCovGradFiberNormSq T j))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  refine ⟨integrable_finsetSum _ (fun i _ => hH i), ?_⟩
  change (∫ x, ∑ i ∈ Finset.range (k + 1), H i x ∂μ) ≤ gridRsConst g k * Z
  rw [integral_finsetSum _ (fun i _ => hH i)]
  calc
    _ ≤ ∑ _i ∈ Finset.range (k + 1), ((k : ℝ) + 1) * (K * Z) := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [H, Finset.mul_sum]
      rw [integral_finsetSum _ (fun j _ => integrable_iteratedCovGradFiberNormSq_mul S T i j)]
      calc
        _ ≤ ∑ _j ∈ Finset.range (k + 1 - i), K * Z :=
          Finset.sum_le_sum fun j hj => hcell i j (by
            rw [Finset.mem_range] at hi hj
            omega)
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (k + 1) i) (mul_nonneg hK₀ hZ)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_add, Nat.cast_one,
        gridRsConst, K, sq, mul_assoc]

theorem exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
    (g : SmoothRiemannianMetric I M) (r₁ r₂ s₁ s₂ k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r₁ s₁) (T : SmoothCcTensor g r₂ s₂)
        (ΛS ΛT : ℝ), 0 ≤ ΛS → 0 ≤ ΛT →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g r₁ s₁ x (S.toSection x) ≤ ΛS ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g r₂ s₂ x (T.toSection x) ≤ ΛT ^ 2) →
        MeasureTheory.Integrable
            (fun x => ∑ i ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g r₁ (s₁ + i) x
                  ((iteratedCovGrad (I := I) g r₁ s₁ i S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - i),
                    riemannianFiberNormSq (I := I) (M := M) g r₂ (s₂ + l) x
                      ((iteratedCovGrad (I := I) g r₂ s₂ l T).toSection x))
            (riemannianVolumeMeasure (I := I) (M := M) g) ∧
          (∫ x, (∑ i ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g r₁ (s₁ + i) x
                  ((iteratedCovGrad (I := I) g r₁ s₁ i S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - i),
                    riemannianFiberNormSq (I := I) (M := M) g r₂ (s₂ + l) x
                      ((iteratedCovGrad (I := I) g r₂ s₂ l T).toSection x))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
            C * (ΛT ^ 2 * ∑ i ∈ Finset.range (k + 1),
                  ‖iteratedCovGrad (I := I) g r₁ s₁ i S‖ ^ 2
                + ΛS ^ 2 * ∑ l ∈ Finset.range (k + 1),
                  ‖iteratedCovGrad (I := I) g r₂ s₂ l T‖ ^ 2) := by
  exact ⟨gridRsConst g k, grid_rs_bound g r₁ r₂ s₁ s₂ k⟩

theorem exists_integrated_iteratedCovGrad_antiDiagGrid_topTerm_scaled_le_rs
    (g : SmoothRiemannianMetric I M) (r₁ r₂ s₁ s₂ k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : Integral.L2.SmoothCcTensor g r₁ s₁) (T : Integral.L2.SmoothCcTensor g r₂ s₂)
        (ΛS ΛT : ℝ), 0 ≤ ΛS → 0 ≤ ΛT →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g r₁ s₁ x (S.toSection x) ≤ ΛS ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g r₂ s₂ x (T.toSection x) ≤ ΛT ^ 2) →
        ∀ t : ℝ, 0 < t → t ≤ 1 →
        MeasureTheory.Integrable
            (fun x => ∑ i ∈ Finset.range k,
              riemannianFiberNormSq (I := I) (M := M) g r₁ (s₁ + i) x
                  ((iteratedCovGrad
                    (I := I) g r₁ s₁ i S).toSection x)
                * riemannianFiberNormSq (I := I) (M := M) g r₂ (s₂ + (k - i)) x
                    ((iteratedCovGrad (I := I) g r₂ s₂
                      (k - i) T).toSection x))
            (riemannianVolumeMeasure (I := I) (M := M) g) ∧
          (∫ x, (∑ i ∈ Finset.range k,
              riemannianFiberNormSq (I := I) (M := M) g r₁ (s₁ + i) x
                  ((iteratedCovGrad
                    (I := I) g r₁ s₁ i S).toSection x)
                * riemannianFiberNormSq (I := I) (M := M) g r₂ (s₂ + (k - i)) x
                    ((iteratedCovGrad (I := I) g r₂ s₂
                      (k - i) T).toSection x))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
            t * (ΛT ^ 2 * ‖iteratedCovGrad
              (I := I) g r₁ s₁ k S‖ ^ 2)
              + C * (1 / t) ^ k *
                (ΛS ^ 2 * ∑ l ∈ Finset.range (k + 1),
                  ‖iteratedCovGrad
                    (I := I) g r₂ s₂ l T‖ ^ 2) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let C := 1 + gnGridCoeff g k ^ 2
  let D := k * C + 1
  have hC : 0 ≤ C := by unfold C; positivity
  have hD : 1 ≤ D := le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hC)
  have hD₀ := zero_lt_one.trans_le hD
  refine ⟨D ^ (k + 1), by positivity, ?_⟩
  intro S T A B hA hB hS hT t ht ht1
  let μ := riemannianVolumeMeasure I M g
  let X := B ^ 2 * ‖iteratedCovGrad g r₁ s₁ k S‖ ^ 2
  let Y := A ^ 2 * ∑ l ∈ Finset.range (k + 1), ‖iteratedCovGrad g r₂ s₂ l T‖ ^ 2
  have hX : 0 ≤ X := by unfold X; positivity
  have hY : 0 ≤ Y := by unfold Y; positivity
  let u := t / D
  have hu : 0 < u := div_pos ht hD₀
  have hu1 : u ≤ 1 := (div_le_one hD₀).mpr (ht1.trans hD)
  let F (i : ℕ) (x : M) := iteratedCovGradFiberNormSq S i x * iteratedCovGradFiberNormSq T (k - i) x
  have hint (i) (_ : i ∈ Finset.range k) : Integrable (F i) μ :=
    integrable_iteratedCovGradFiberNormSq_mul S T i (k - i)
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  change (∫ x, ∑ i ∈ Finset.range k, F i x ∂μ) ≤ t * X + D ^ (k + 1) * (1 / t) ^ k * Y
  rw [integral_finsetSum _ hint]
  calc
    _ ≤ ∑ _i ∈ Finset.range k, C * (u * X + (1 / u) ^ k * Y) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hik := Finset.mem_range.mp hi
      refine (integral_iteratedCovGradFiberNormSq_mul_le S T hA hB hS hT
        (Nat.add_sub_of_le hik.le) hu hu1 (Or.inl (Nat.sub_pos_of_lt hik))).trans ?_
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
          (by positivity))) hC
      exact Finset.single_le_sum (f := fun l => ‖iteratedCovGrad g r₂ s₂ l T‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
    _ ≤ D * (u * X + (1 / u) ^ k * Y) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = _ := by
      have h : 1 / u = D * (1 / t) := by rw [show u = t / D from rfl, one_div_div, mul_one_div]
      rw [h, mul_pow, mul_add, ← mul_assoc D u, show D * u = t by
        exact mul_div_cancel₀ t hD₀.ne', pow_succ]
      ring

end DifferentialGeometry.Analysis.Sobolev
