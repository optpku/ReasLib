/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.JetPolynomialBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.MixedJetPolynomials
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Endpoint.CurvatureJetPolynomialContinuity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Variation.TerminalTimeDerivative

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.RealTimeInterval

open Set Filter
open scoped _root_.Topology

/-- The regular times, together with a terminal time when the flow is regular
on a left neighbourhood of it. -/
def regularWithTerminal (D : RealTimeInterval) : Set ℝ :=
  D.regular ∪ {t | IsGreatest D.carrier t ∧ D.regular ∈ 𝓝[<] t}

theorem Iic_subset_regularWithTerminal {D : RealTimeInterval} {b : ℝ}
    (hc : D.carrier = Iic b) (hr : D.regular = Iio b) :
    Iic b ⊆ D.regularWithTerminal := by
  intro t ht
  rcases (show t ≤ b from ht).lt_or_eq with h | rfl
  · exact Or.inl (by rwa [hr, mem_Iio])
  · exact Or.inr ⟨hc.symm ▸ isGreatest_Iic, hr.symm ▸ self_mem_nhdsWithin⟩

theorem Ioc_subset_regularWithTerminal {D : RealTimeInterval} {a b : ℝ}
    (hc : D.carrier = Icc a b) (hr : Ioo a b ⊆ D.regular) :
    Ioc a b ⊆ D.regularWithTerminal := by
  intro t ht
  rcases ht.2.lt_or_eq with h | rfl
  · exact Or.inl (hr ⟨ht.1, h⟩)
  · exact Or.inr ⟨hc.symm ▸ isGreatest_Icc ht.1.le,
      mem_of_superset (Ioo_mem_nhdsLT ht.1) hr⟩

theorem regularWithTerminal_subset (D : RealTimeInterval) : D.regularWithTerminal ⊆ D.carrier := by
  rintro t (h | h)
  · exact D.regular_subset h
  · exact h.1.1

theorem regularWithTerminal_mem_nhdsLE {D : RealTimeInterval} {t : ℝ}
    (ht : t ∈ D.regularWithTerminal) : D.regularWithTerminal ∈ 𝓝[≤] t := by
  obtain ⟨a, hat, ha⟩ := (nhdsLT_basis t).mem_iff.mp (show D.regular ∈ 𝓝[<] t from
    ht.elim (fun h => mem_nhdsWithin_of_mem_nhds (D.regular_isOpen.mem_nhds h)) And.right)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hat), self_mem_nhdsWithin]
    with u hu hut
  rcases (show u ≤ t from hut).lt_or_eq with h | rfl
  · exact Or.inl (ha ⟨hu, h⟩)
  · exact ht

end DifferentialGeometry.Geometry.Curvature.RealTimeInterval

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.Manifold Filter DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance mixedTerminalC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
private local instance mixedTerminalC2 : IsManifold I 2 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

theorem mixedCurvature_polynomial_terminal_of_regular
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (p : ℕ) {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hend : D.carrier ⊆ Set.Iic b)
    (hreg : Set.Ioo a b ⊆ D.regular)
    {n : ℕ} (P : (q : ℕ) → (Fin (4 + p) → Fin n) →
      MvPolynomial (CurvatureJetPolynomialVariable n (p + 2 * q)) ℝ)
    (x : M) (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hP : ∀ q, ∀ t ∈ Set.Ioo a b,
      DifferentiableAt ℝ (fun s => mixedCurvatureTensor S p q s x) t ∧
      ∀ slots, component0S (I := I) basis (mixedCurvatureTensor S p q t x) slots =
        MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * q) t basis) (P q slots)) :
    ∀ q, DifferentiableWithinAt ℝ (fun s => mixedCurvatureTensor S p q s x) D.carrier b ∧
      ∀ slots, component0S (I := I) basis (mixedCurvatureTensor S p q b x) slots =
        MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * q) b basis) (P q slots) := by
  let A : ℕ → ℝ → Tensor0SSpace (4 + p) I x := fun q t => mixedCurvatureTensor S p q t x
  let B : ℕ → ℝ → Tensor0SSpace (4 + p) I x := fun q t =>
    tensorOfPolynomialComponents basis (P q) (curvatureJetPolynomialValues S (p + 2 * q) t basis)
  have hB (q : ℕ) : ContinuousWithinAt (B q) (Set.Iio b) b :=
    solution_curvatureJetPolynomialTensor_continuousWithinAt_terminal S hS hab hslab hreg
      (p + 2 * q) basis (P q)
  have heq (q : ℕ) (t : ℝ) (ht : t ∈ Set.Ioo a b) : B q t = A q t :=
    tensorOfPolynomialComponents_eq_of_components basis (P q)
      (curvatureJetPolynomialValues S (p + 2 * q) t basis) (A q t) (hP q t ht).2
  have hA0 : ContinuousWithinAt (A 0) (Set.Iio b) b := by
    simpa only [A, mixedCurvatureTensor_zero] using
      (solution_nablaKRm04_continuousWithinAt_terminal S hS hab hslab hreg p x)
  have hzeroB : B 0 b = A 0 b :=
    tendsto_nhds_unique (hB 0)
      (hA0.tendsto.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hab)
        fun t ht => heq 0 t ht).symm)
  have hzero (t : ℝ) (ht : t ∈ Set.Ioc a b) : B 0 t = nablaKRm04Field S t p x := by
    rcases lt_or_eq_of_le ht.2 with htb | rfl
    · simpa only [A, mixedCurvatureTensor_zero] using heq 0 t ⟨ht.1, htb⟩
    · simpa only [A, mixedCurvatureTensor_zero] using hzeroB
  have hcor (q : ℕ) : ContinuousWithinAt
      (fun t => covariantEndomorphismAction0S (B q t) (ricciSharp (S.base.metric t) x))
      (Set.Iio b) b :=
    solution_metricTimeCorrection_continuousWithinAt_terminal S hS hab hslab basis (hB q)
  have hderiv (q : ℕ) (t : ℝ) (ht : t ∈ Set.Ioo a b) :
      HasDerivAt (B q)
        (B (q + 1) t - covariantEndomorphismAction0S (B q t) (ricciSharp (S.base.metric t) x)) t := by
    have hdA : HasDerivAt (A q) (deriv (A q) t) t := (hP q t ht).1.hasDerivAt
    have hcar : D.carrier ∈ 𝓝 t := D.regular_mem_nhds (hreg ht)
    have hnext : A (q + 1) t = deriv (A q) t +
        covariantEndomorphismAction0S (A q t) (ricciSharp (S.base.metric t) x) := by
      dsimp only [A]
      rw [mixedCurvatureTensor_succ, metricTimeDerivWithin]
      erw [derivWithin_of_mem_nhds hcar]
      rfl
    have hval : deriv (A q) t = B (q + 1) t -
        covariantEndomorphismAction0S (B q t) (ricciSharp (S.base.metric t) x) := by
      rw [heq (q + 1) t ht, heq q t ht, hnext]
      exact (add_sub_cancel_right _ _).symm
    have hdB := hdA.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => heq q s hs)
    rwa [hval] at hdB
  have htower := iterate_metricTimeDerivWithin_eq_of_terminal S.base.metric
    (fun t => nablaKRm04Field S t p x) B hab
    (Set.Ioc_subset_Icc_self.trans hslab) hend hzero hB hcor hderiv
  intro q
  obtain ⟨hvalue, hdiff⟩ := htower q b ⟨hab, le_rfl⟩
  have hvalue' : mixedCurvatureTensor S p q b x = B q b := hvalue
  refine ⟨hdiff, fun slots => ?_⟩
  calc
      component0S (I := I) basis (mixedCurvatureTensor S p q b x) slots =
          component0S (I := I) basis (B q b) slots :=
        congrArg (fun T => component0S (I := I) basis T slots) hvalue'
      _ = _ := component0S_tensorOfPolynomialComponents basis (P q)
        (curvatureJetPolynomialValues S (p + 2 * q) b basis) slots

/-- The canonical curvature polynomial evaluates at regular times and at a
terminal time approached from a regular interval on its left. -/
theorem mixedJetPolynomial_eval
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regularWithTerminal) (p q : ℕ) (x : M) {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) :
    DifferentiableWithinAt ℝ (fun u => mixedCurvatureTensor S p q u x) D.carrier t ∧
      ∀ slots, component0S (I := I) basis (mixedCurvatureTensor S p q t x) slots =
        MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * q) t basis)
          (mixedJetPolynomial n p q slots) := by
  rcases ht with ht | ⟨hmax, hleft⟩
  · obtain ⟨hd, heval⟩ := mixedJetPolynomial_eval_of_regular n p q S hS t ht x basis
    exact ⟨hd.differentiableWithinAt, heval⟩
  · obtain ⟨a, hat, ha⟩ := (nhdsLT_basis_Ico_of_exists_lt (exists_lt t)).mem_iff.mp hleft
    have hslab : Set.Icc a t ⊆ D.carrier := by
      intro s hs
      rcases hs.2.lt_or_eq with hs' | rfl
      · exact D.regular_subset (ha ⟨hs.1, hs'⟩)
      · exact hmax.1
    exact mixedCurvature_polynomial_terminal_of_regular S hS p hat hslab hmax.2
      (Set.Ioo_subset_Ico_self.trans ha) (mixedJetPolynomial n p) x basis
      (fun j u hu => mixedJetPolynomial_eval_of_regular n p j S hS u
        (ha ⟨hu.1.le, hu.2⟩) x basis) q

/-- The metric time recurrence determines the norms through the terminal time. -/
theorem mixedCurvatureJet_norm_eq_of_mem
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (J : MixedCurvatureJet S) (a b : ℕ) (x : M) {t : ℝ} (ht : t ∈ D.regularWithTerminal) :
    J.norm a b t x = mixedCurvatureNorm S a b t x := by
  refine J.norm_eq a x D.regularWithTerminal_subset ?_ ?_ ?_ b ht
  · exact fun s hs => (nhdsWithin_mono s Set.inter_subset_right)
      (RealTimeInterval.regularWithTerminal_mem_nhdsLE hs)
  · exact fun q s hs =>
      (mixedJetPolynomial_eval S hS hs a q x (Module.finBasis ℝ (TangentSpace I x))).1
  · intro s hs
    have hmem : D.carrier ∈ 𝓝[≤] s := Filter.mem_of_superset
      (RealTimeInterval.regularWithTerminal_mem_nhdsLE hs) D.regularWithTerminal_subset
    exact ((uniqueDiffOn_Iic s) s (show s ≤ s from le_rfl)).mono_nhds
      (le_of_eq (nhdsWithin_inter_of_mem hmem).symm)

/-- One estimate for all mixed derivatives in dimension `n`, including terminal
times. Only spatial derivatives through order `p + 2q` enter the bound. -/
theorem mixedCurvatureNorm_le_of_curvDerivNorm
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {n : ℕ} (hdim : Module.finrank ℝ E = n) {t : ℝ} (ht : t ∈ D.regularWithTerminal)
    (p q : ℕ) (x : M) (B : ℕ → ℝ)
    (hjet : ∀ j ≤ p + 2 * q,
      CheegerGromovCompactness.curvDerivNorm (I := I) j (S.base.metric t) x ≤ B j) :
    DifferentiableWithinAt ℝ (fun u => mixedCurvatureTensor S p q u x) D.carrier t ∧
      mixedCurvatureNorm S p q t x ≤ curvatureJetPolynomialNormBound (mixedJetPolynomial n p q) B := by
  classical
  have hdim' : Module.finrank ℝ (TangentSpace I x) = n := hdim
  have h := exists_orthonormal_basis (I := I) (S.base.metric t) x
  rw [hdim'] at h
  obtain ⟨basis, horth⟩ := h
  obtain ⟨hd, hval⟩ := mixedJetPolynomial_eval S hS ht p q x basis
  exact ⟨hd, norm_le_curvatureJetPolynomialNormBound S t basis horth
    (mixedJetPolynomial n p q) (mixedCurvatureTensor S p q t x) hval B hjet⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
