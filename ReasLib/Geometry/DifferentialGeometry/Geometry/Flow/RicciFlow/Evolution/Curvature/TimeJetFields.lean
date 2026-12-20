/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.PolynomialField
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.TimeDerivatives.TerminalMixedDerivatives

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.Manifold Filter Set
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Smooth spatial fields realizing the time derivatives on any set of regular
times, including the terminal time when it can be approached from the left. -/
theorem exists_mixed_curvature_fields
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (p : ℕ) {J : Set ℝ} (hJ : J ⊆ D.regularWithTerminal) :
    ∃ A : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) (4 + p),
      ∀ q t, t ∈ J → ∀ x : M,
        A q t x = mixedCurvatureTensor S p q t x ∧
        HasDerivWithinAt (fun s => A q s x)
          (A (q + 1) t x - covariantEndomorphismAction0S (A q t x)
            (ricciSharp (S.base.metric t) x)) J t := by
  classical
  have hfields (q : ℕ) (t : {s : ℝ // s ∈ J}) :
      ∃ B : Tensor0SField (I := I) (M := M) (n := ∞) (4 + p),
        ∀ x : M, B x = mixedCurvatureTensor S p q t.val x :=
    exists_curvature_polynomial_field S (p + 2 * q) (4 + p) t.val (mixedJetPolynomial (Module.finrank ℝ E) p q)
      (fun x => mixedCurvatureTensor S p q t.val x)
      (fun x basis slots => (mixedJetPolynomial_eval S hS (hJ t.property) p q x basis).2 slots)
  choose B hB using hfields
  let A : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) (4 + p) :=
    fun q t => if ht : t ∈ J then B q ⟨t, ht⟩ else 0
  have hA (q : ℕ) (t : ℝ) (ht : t ∈ J) (x : M) :
      A q t x = mixedCurvatureTensor S p q t x := by
    simp only [A, dite_eq_left ht]
    exact hB q ⟨t, ht⟩ x
  refine ⟨A, fun q t ht x => ⟨hA q t ht x, ?_⟩⟩
  have hd := (mixedJetPolynomial_eval S hS (hJ ht) p q x (Module.finBasis ℝ (TangentSpace I x))).1.hasDerivWithinAt
  have hd' : HasDerivWithinAt (fun s => mixedCurvatureTensor S p q s x)
      (A (q + 1) t x - covariantEndomorphismAction0S (A q t x)
        (ricciSharp (S.base.metric t) x)) D.carrier t := by
    apply hd.congr_deriv
    rw [hA (q + 1) t ht x, hA q t ht x, mixedCurvatureTensor_succ,
      metricTimeDerivWithin, add_sub_cancel_right]
    rfl
  exact (hd'.mono (hJ.trans D.regularWithTerminal_subset)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs => hA q s hs x)
    (hA q t ht x)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
