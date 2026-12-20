/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.CoordinateAdjoint
public import ReasLib.Analysis.Convex.Conjugate.Envelope
import ReasLib.Analysis.Convex.Polyhedral.Function.Conjugate
import ReasLib.Analysis.Convex.Polyhedral.Function.LinearMap
import ReasLib.Analysis.Convex.ProperFunctionOn.LinearPrecomp

/-!
# Properness and polyhedrality of bifunction adjoints

The adjoint of a convex bifunction is closed concave, and the adjoint of a concave
bifunction is closed convex. In either direction, the adjoint is proper exactly
when the original bifunction is proper. Polyhedrality passes to the adjoint
through Fenchel conjugation and the linear change of coordinates.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 30.
-/

@[expose] public section

namespace Bifunction

private theorem properJensenConvex_conjugate_precomp_iff {n m : ℕ}
    {f : (Fin m → ℝ) → EReal} (hf : ConvexFunction f)
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hA : Function.Surjective A) :
    ERealFunction.ProperJensenConvex (fun x ↦ ERealConvex.fenchelConjugate f (A x)) ↔
      ERealFunction.ProperJensenConvex f := by
  rw [ERealFunction.properJensenConvex_iff, ERealFunction.properJensenConvex_iff,
    ← fenchelConjugate_proper_iff m f hf]
  exact ⟨properConvexFunctionOn_of_precomp_linearMap_surjective A hA,
    properConvexFunctionOn_precomp_linearMap_surjective A hA⟩

private theorem neg_convexAdjointGraph {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F}) :
    (fun z ↦ -bifunctionGraphFunction (adjointOfConvexBifunction F) z) =
      fun z ↦ ERealConvex.fenchelConjugate (bifunctionGraphFunction F.1) (adjointCoordinateEquiv z) := by
  funext z
  rw [convexAdjointGraph_eq_neg_fenchelConjugate, neg_neg]

/-- The convex adjoint is proper concave exactly when the original bifunction is proper convex. -/
theorem convexAdjoint_proper_iff {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F}) :
    ProperConcaveBifunction (adjointOfConvexBifunction F) ↔ ProperConvexBifunction F.1 := by
  have h := properJensenConvex_conjugate_precomp_iff F.2
    (adjointCoordinateEquiv (m := m) (n := n)).toLinearMap adjointCoordinate_surjective
  rw [ProperConcaveBifunction, ProperConvexBifunction, neg_convexAdjointGraph F]
  exact ⟨fun ha ↦ ⟨F.2, h.mp ha.2⟩, fun hf ↦ ⟨(convexAdjoint_closedConcave F).1, h.mpr hf.2⟩⟩

/-- The concave adjoint is proper convex exactly when the original bifunction is proper concave. -/
theorem concaveAdjoint_proper_iff {m n : ℕ}
    (G : {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConcaveBifunction G}) :
    ProperConvexBifunction (adjointOfConcaveBifunction G) ↔ ProperConcaveBifunction G.1 := by
  have h := properJensenConvex_conjugate_precomp_iff G.2
    (-(adjointCoordinateEquiv (m := m) (n := n)).toLinearMap) negAdjointCoordinate_surjective
  rw [ProperConvexBifunction, ProperConcaveBifunction,
    funext (concaveAdjointGraph_eq_fenchelConjugate G)]
  exact ⟨fun ha ↦ ⟨G.2, h.mp ha.2⟩,
    fun hg ↦ ⟨(adjointOfConcaveBifunction_closedConvex G).1, h.mpr hg.2⟩⟩

/-- The adjoint of a polyhedral convex bifunction is polyhedral concave. -/
theorem convexAdjoint_polyhedral {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F})
    (hF : PolyhedralConvexBifunction F.1) :
    PolyhedralConcaveBifunction (adjointOfConvexBifunction F) := by
  refine ⟨(convexAdjoint_closedConcave F).1, ?_⟩
  rw [neg_convexAdjointGraph F]
  exact IsPolyhedralConvexFunction.linear_preimage
    (adjointCoordinateEquiv (m := m) (n := n)).toLinearMap
    (polyhedralConvexFunction_fenchelConjugate _ _ hF.2)

/-- The adjoint of a polyhedral concave bifunction is polyhedral convex. -/
theorem concaveAdjoint_polyhedral {m n : ℕ}
    (G : {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConcaveBifunction G})
    (hG : PolyhedralConcaveBifunction G.1) :
    PolyhedralConvexBifunction (adjointOfConcaveBifunction G) := by
  refine ⟨(adjointOfConcaveBifunction_closedConvex G).1, ?_⟩
  rw [funext (concaveAdjointGraph_eq_fenchelConjugate G)]
  exact IsPolyhedralConvexFunction.linear_preimage
    (-(adjointCoordinateEquiv (m := m) (n := n)).toLinearMap)
    (polyhedralConvexFunction_fenchelConjugate _ _ hG.2)

/-- The convex adjoint is closed concave, preserves properness and polyhedrality, and
sends a closed proper convex bifunction to a closed proper concave one. -/
lemma convexAdjoint_properties
    {m n : ℕ}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hF : ConvexBifunction F) :
    ClosedConcaveBifunction (m := n) (n := m) (adjointOfConvexBifunction ⟨F, hF⟩) ∧
      (ProperConcaveBifunction (m := n) (n := m) (adjointOfConvexBifunction ⟨F, hF⟩) ↔
        ProperConvexBifunction F) ∧
      (ClosedConvexBifunction F ∧ ProperConvexBifunction F →
        ClosedConcaveBifunction (m := n) (n := m) (adjointOfConvexBifunction ⟨F, hF⟩) ∧
          ProperConcaveBifunction (m := n) (n := m) (adjointOfConvexBifunction ⟨F, hF⟩)) ∧
      (PolyhedralConvexBifunction F →
        PolyhedralConcaveBifunction (m := n) (n := m) (adjointOfConvexBifunction ⟨F, hF⟩)) := by
  have hClosed := convexAdjoint_closedConcave ⟨F, hF⟩
  have hProper := convexAdjoint_proper_iff ⟨F, hF⟩
  exact ⟨hClosed, hProper, fun h ↦ ⟨hClosed, hProper.mpr h.2⟩, convexAdjoint_polyhedral ⟨F, hF⟩⟩

/-- The concave adjoint is closed convex, preserves properness and polyhedrality, and
sends a closed proper concave bifunction to a closed proper convex one. -/
lemma concaveAdjoint_properties
    {m n : ℕ}
    (G : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hG : ConcaveBifunction G) :
    ClosedConvexBifunction (m := n) (n := m) (adjointOfConcaveBifunction ⟨G, hG⟩) ∧
      (ProperConvexBifunction (m := n) (n := m) (adjointOfConcaveBifunction ⟨G, hG⟩) ↔
        ProperConcaveBifunction G) ∧
      (ClosedConcaveBifunction G ∧ ProperConcaveBifunction G →
        ClosedConvexBifunction (m := n) (n := m) (adjointOfConcaveBifunction ⟨G, hG⟩) ∧
          ProperConvexBifunction (m := n) (n := m) (adjointOfConcaveBifunction ⟨G, hG⟩)) ∧
      (PolyhedralConcaveBifunction G →
        PolyhedralConvexBifunction (m := n) (n := m) (adjointOfConcaveBifunction ⟨G, hG⟩)) := by
  have hClosed := adjointOfConcaveBifunction_closedConvex ⟨G, hG⟩
  have hProper := concaveAdjoint_proper_iff ⟨G, hG⟩
  exact ⟨hClosed, hProper, fun h ↦ ⟨hClosed, hProper.mpr h.2⟩, concaveAdjoint_polyhedral ⟨G, hG⟩⟩

end Bifunction
