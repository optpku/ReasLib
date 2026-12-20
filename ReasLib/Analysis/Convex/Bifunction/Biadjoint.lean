/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.CoordinateAdjoint
public import ReasLib.Analysis.Convex.Bifunction
public import ReasLib.Analysis.Convex.Conjugate.Envelope
public import ReasLib.Analysis.Convex.Bifunction.Closure
import ReasLib.Analysis.Convex.Bifunction.AdjointProperties
import ReasLib.Analysis.Convex.Bifunction.InverseAdjoint

/-!
# Biadjoints and graph closure

The biadjoint applies the concave adjoint to the adjoint of a convex
bifunction, or the convex adjoint to the adjoint of a concave bifunction.
The resulting bifunction is the corresponding graph closure. The proof
uses Fenchel biconjugation and the signed swap of the coordinate blocks.

The module also records closedness of the adjoint, preservation of
properness and polyhedrality, and recovery of the original bifunction
when graph closure fixes it.
-/

@[expose] public section

/-- The biconjugate of a convex bifunction, obtained by taking the concave adjoint of its
adjoint. -/
noncomputable def biadjointOfConvexBifunction {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F}) :
    (Fin m → ℝ) → (Fin n → ℝ) → EReal :=
  adjointOfConcaveBifunction (adjointOfConvexBifunctionAsConcave F)

/-- The biconjugate of a concave bifunction, obtained by taking the convex adjoint of its
adjoint. -/
noncomputable def biadjointOfConcaveBifunction {m n : ℕ}
    (G : {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConcaveBifunction G}) :
    (Fin m → ℝ) → (Fin n → ℝ) → EReal :=
  adjointOfConvexBifunction (adjointOfConcaveBifunctionAsConvex G)

open scoped Matrix

namespace Bifunction

private theorem adjointCoordinate_dotProduct {m n : ℕ} (x y : Fin (n + m) → ℝ) :
    adjointCoordinateEquiv x ⬝ᵥ adjointCoordinateEquiv y = x ⬝ᵥ y := by
  have hx : Fin.append (fun i ↦ x (Fin.castAdd m i)) (fun j ↦ x (Fin.natAdd n j)) = x :=
    Fin.append_castAdd_natAdd
  have hy : Fin.append (fun i ↦ y (Fin.castAdd m i)) (fun j ↦ y (Fin.natAdd n j)) = y :=
    Fin.append_castAdd_natAdd
  conv_rhs => rw [← hx, ← hy, dotProduct_finAppend]
  rw [adjointCoordinateEquiv_apply, adjointCoordinateEquiv_apply, dotProduct_finAppend]
  change (-(fun i : Fin m ↦ x (Fin.natAdd n i))) ⬝ᵥ
      (-(fun i : Fin m ↦ y (Fin.natAdd n i))) + _ = _
  rw [neg_dotProduct_neg, add_comm]

/-- Conjugation through the signed swap evaluates the original conjugate at the
corresponding dual point. -/
theorem fenchelConjugate_precomp_adjointCoordinate {m n : ℕ}
    (f : (Fin (m + n) → ℝ) → EReal) (z : Fin (m + n) → ℝ) :
    ERealConvex.fenchelConjugate
      (fun w ↦ f (adjointCoordinateEquiv (m := m) (n := n) w))
      (-adjointCoordinateEquiv (m := n) (n := m) z) = ERealConvex.fenchelConjugate f z := by
  rw [fenchelConjugate_eq_iSup, fenchelConjugate_eq_iSup]
  rw [← (adjointCoordinateEquiv (m := m) (n := n)).surjective.iSup_comp
    (fun y ↦ ((y ⬝ᵥ z : ℝ) : EReal) - f y)]
  refine iSup_congr fun w ↦ ?_
  have h := adjointCoordinate_dotProduct (m := m) (n := n) w
    (-adjointCoordinateEquiv (m := n) (n := m) z)
  rw [adjointCoordinate_apply_neg_reverse] at h
  rw [← h]

/-- Conjugation through the negative signed swap evaluates the original conjugate
at the corresponding dual point. -/
theorem fenchelConjugate_precomp_negAdjointCoordinate {m n : ℕ}
    (f : (Fin (m + n) → ℝ) → EReal) (z : Fin (m + n) → ℝ) :
    ERealConvex.fenchelConjugate
      (fun w ↦ f (-adjointCoordinateEquiv (m := m) (n := n) w))
      (adjointCoordinateEquiv (m := n) (n := m) z) = ERealConvex.fenchelConjugate f z := by
  rw [fenchelConjugate_eq_iSup, fenchelConjugate_eq_iSup]
  rw [← (negAdjointCoordinate_surjective (m := m) (n := n)).iSup_comp
    (fun y ↦ ((y ⬝ᵥ z : ℝ) : EReal) - f y)]
  refine iSup_congr fun w ↦ ?_
  have h := adjointCoordinate_dotProduct (m := m) (n := n) w
    (adjointCoordinateEquiv (m := n) (n := m) z)
  rw [← neg_dotProduct_neg (adjointCoordinateEquiv w)
    (adjointCoordinateEquiv (adjointCoordinateEquiv (m := n) (n := m) z)),
    negAdjointCoordinate_apply_reverse] at h
  rw [← h]

/-- The biadjoint of a convex bifunction is its convex graph closure. -/
lemma convexBiadjoint_eq_closure
    {m n : ℕ}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hF : ConvexBifunction F) :
    biadjointOfConvexBifunction ⟨F, hF⟩ = convexBifunctionClosure F := by
  funext u x
  have hGraphRewrite :
      (fun w : Fin (n + m) → ℝ ↦ -bifunctionGraphFunction (↑(adjointOfConvexBifunctionAsConcave ⟨F, hF⟩)) w) =
        (fun w : Fin (n + m) → ℝ ↦
          ERealConvex.fenchelConjugate (bifunctionGraphFunction F)
            (adjointCoordinateEquiv (m := m) (n := n) w)) := by
    funext w
    change -bifunctionGraphFunction (adjointOfConvexBifunction ⟨F, hF⟩) w =
      ERealConvex.fenchelConjugate (bifunctionGraphFunction F)
        (adjointCoordinateEquiv (m := m) (n := n) w)
    rw [convexAdjointGraph_eq_neg_fenchelConjugate (F := ⟨F, hF⟩)
      (z := w)]
    simp
  have hTransport :=
    fenchelConjugate_precomp_adjointCoordinate
      (m := m) (n := n) (f := ERealConvex.fenchelConjugate (bifunctionGraphFunction F))
  have hBiconj :
      ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate (bifunctionGraphFunction F)) =
        convexFunctionClosure (bifunctionGraphFunction F) := by
    exact
      (ERealConvex.biconjugate_eq_convexFunctionClosure
        (n := m + n) (f := bifunctionGraphFunction F) (by simpa [ConvexBifunction] using hF))
  have hAtAppend := congrFun hBiconj (Fin.append u x)
  calc
    biadjointOfConvexBifunction ⟨F, hF⟩ u x
      = bifunctionGraphFunction (adjointOfConcaveBifunction (adjointOfConvexBifunctionAsConcave ⟨F, hF⟩))
          (Fin.append u x) := by
          simp [biadjointOfConvexBifunction, bifunctionGraphFunction]
    _ = ERealConvex.fenchelConjugate
          (fun w : Fin (n + m) → ℝ ↦
            ERealConvex.fenchelConjugate (bifunctionGraphFunction F)
              (adjointCoordinateEquiv (m := m) (n := n) w))
          (-adjointCoordinateEquiv (m := n) (n := m) (Fin.append u x)) := by
          rw [concaveAdjointGraph_eq_fenchelConjugate
            (G := adjointOfConvexBifunctionAsConcave ⟨F, hF⟩) (z := Fin.append u x)]
          rw [hGraphRewrite]
    _ = ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate (bifunctionGraphFunction F))
          (Fin.append u x) := by
          simpa using
            fenchelConjugate_precomp_adjointCoordinate
              (m := m) (n := n)
              (f := ERealConvex.fenchelConjugate (bifunctionGraphFunction F))
              (z := Fin.append u x)
    _ = convexFunctionClosure (bifunctionGraphFunction F) (Fin.append u x) := by
          simpa using hAtAppend
    _ = convexBifunctionClosure F u x := by
          simp [convexBifunctionClosure]

/-- The biadjoint of a concave bifunction is its concave graph closure. -/
lemma concaveBiadjoint_eq_closure
    {m n : ℕ}
    (G : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hG : ConcaveBifunction G) :
    biadjointOfConcaveBifunction ⟨G, hG⟩ = concaveBifunctionClosure G := by
  funext u x
  have hBiconj :
      ERealConvex.fenchelConjugate
        (ERealConvex.fenchelConjugate (fun t : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G t)) =
        convexFunctionClosure (fun t : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G t) := by
    exact
      (ERealConvex.biconjugate_eq_convexFunctionClosure
        (n := m + n) (f := fun t : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G t)
        (by simpa [ConcaveBifunction] using hG))
  have hAtAppend := congrFun hBiconj (Fin.append u x)
  calc
    biadjointOfConcaveBifunction ⟨G, hG⟩ u x
      = bifunctionGraphFunction (adjointOfConvexBifunction (adjointOfConcaveBifunctionAsConvex ⟨G, hG⟩))
          (Fin.append u x) := by
          simp [biadjointOfConcaveBifunction, bifunctionGraphFunction]
    _ = -ERealConvex.fenchelConjugate
          (fun w : Fin (n + m) → ℝ ↦
            ERealConvex.fenchelConjugate (fun t : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G t)
              (-adjointCoordinateEquiv (m := m) (n := n) w))
          (adjointCoordinateEquiv (m := n) (n := m) (Fin.append u x)) := by
          rw [convexAdjointGraph_eq_neg_fenchelConjugate
            (F := adjointOfConcaveBifunctionAsConvex ⟨G, hG⟩) (z := Fin.append u x)]
          congr 1
          congr 1
          funext w
          exact concaveAdjointGraph_eq_fenchelConjugate
            (G := ⟨G, hG⟩) (z := w)
    _ = -ERealConvex.fenchelConjugate
          (ERealConvex.fenchelConjugate (fun t : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G t))
          (Fin.append u x) := by
          simpa using
            fenchelConjugate_precomp_negAdjointCoordinate
              (m := m) (n := n)
              (f := ERealConvex.fenchelConjugate (fun t : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G t))
              (z := Fin.append u x)
    _ = -(convexFunctionClosure (fun t : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G t) (Fin.append u x)) := by
          simpa using congrArg Neg.neg hAtAppend
    _ = concaveBifunctionClosure G u x := by
          simp [concaveBifunctionClosure, concaveClosure]

/-- A convex bifunction fixed by convex graph closure equals its biadjoint. -/
lemma convexBiadjoint_eq_self_of_closure_eq_self
    {m n : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hF : ConvexBifunction F)
    (hClosureFixed : convexBifunctionClosure F = F) :
    biadjointOfConvexBifunction ⟨F, hF⟩ = F := by
  -- Rewrite the biadjoint as the canonical convex closure and then apply the fixed-point input.
  rw [Bifunction.convexBiadjoint_eq_closure
    (F := F) (hF := hF)]
  exact hClosureFixed

/-- A concave bifunction fixed by concave graph closure equals its biadjoint. -/
lemma concaveBiadjoint_eq_self_of_closure_eq_self
    {m n : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hF : ConcaveBifunction F)
    (hClosureFixed : concaveBifunctionClosure F = F) :
    biadjointOfConcaveBifunction ⟨F, hF⟩ = F := by
  -- The concave branch uses the same closure rewrite after negating the graph in the background.
  rw [Bifunction.concaveBiadjoint_eq_closure
    (G := F) (hG := hF)]
  exact hClosureFixed

/-- The bundled inverse-adjoint construction yields a convex adjoint and a concave orientation
  of its inverse whose adjoint is the canonical convex graph closure. -/
theorem inverseAdjoint_convex_and_biadjoint_eq_closure
    {m n : ℕ} (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hFconv : ConvexBifunction F)
    (hInvConc : ConcaveBifunction (bifunctionInverse F)) :
    let H := adjointOfConcaveBifunction ⟨bifunctionInverse F, hInvConc⟩
    ConvexBifunction H ∧
      ∃ hHInvConc : ConcaveBifunction (bifunctionInverse H),
        adjointOfConcaveBifunction ⟨bifunctionInverse H, hHInvConc⟩ =
          convexBifunctionClosure F := by
  let H := adjointOfConcaveBifunction ⟨bifunctionInverse F, hInvConc⟩
  have hHConv : ConvexBifunction H := by
    exact (adjointOfConcaveBifunction_closedConvex ⟨bifunctionInverse F, hInvConc⟩).1
  have hComm :
      H = bifunctionInverse (adjointOfConvexBifunction ⟨F, hFconv⟩) := by
    exact (bifunctionInverse_adjoint_commutes F).1 hFconv hInvConc
  have hInverseH :
      bifunctionInverse H = adjointOfConvexBifunction ⟨F, hFconv⟩ := by
    rw [hComm]
    funext x u
    simp [bifunctionInverse]
  have hInverseHConc : ConcaveBifunction (bifunctionInverse H) := by
    rw [hInverseH]
    exact (adjointOfConvexBifunctionAsConcave ⟨F, hFconv⟩).2
  refine ⟨hHConv, hInverseHConc, ?_⟩
  have hBiadjoint :
      biadjointOfConvexBifunction ⟨F, hFconv⟩ = convexBifunctionClosure F :=
    convexBiadjoint_eq_closure (F := F) hFconv
  rw [← hBiadjoint]
  unfold biadjointOfConvexBifunction
  congr 1
  exact Subtype.ext hInverseH

/-- The adjoint of a convex or concave bifunction is closed, has opposite curvature on
the reversed coordinate blocks, and is proper exactly when the original bifunction is.
The biadjoint equals the corresponding graph closure and recovers the original bifunction
when that closure fixes it. Adjunction preserves closed proper bifunctions and polyhedrality. -/
theorem adjoint_biadjoint_properties {m n : ℕ}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (∀ hF : ConvexBifunction F,
      ClosedConcaveBifunction (m := n) (n := m) (adjointOfConvexBifunction ⟨F, hF⟩) ∧
        (ProperConcaveBifunction (m := n) (n := m) (adjointOfConvexBifunction ⟨F, hF⟩) ↔
          ProperConvexBifunction F) ∧
        biadjointOfConvexBifunction ⟨F, hF⟩ = convexBifunctionClosure F ∧
        (convexBifunctionClosure F = F → biadjointOfConvexBifunction ⟨F, hF⟩ = F) ∧
        (ClosedConvexBifunction F ∧ ProperConvexBifunction F →
          ClosedConcaveBifunction (m := n) (n := m) (adjointOfConvexBifunction ⟨F, hF⟩) ∧
            ProperConcaveBifunction (m := n) (n := m) (adjointOfConvexBifunction ⟨F, hF⟩)) ∧
        (PolyhedralConvexBifunction F →
          PolyhedralConcaveBifunction (m := n) (n := m) (adjointOfConvexBifunction ⟨F, hF⟩)))
      ∧
      (∀ hF : ConcaveBifunction F,
        ClosedConvexBifunction (m := n) (n := m) (adjointOfConcaveBifunction ⟨F, hF⟩) ∧
          (ProperConvexBifunction (m := n) (n := m) (adjointOfConcaveBifunction ⟨F, hF⟩) ↔
            ProperConcaveBifunction F) ∧
          biadjointOfConcaveBifunction ⟨F, hF⟩ = concaveBifunctionClosure F ∧
          (concaveBifunctionClosure F = F → biadjointOfConcaveBifunction ⟨F, hF⟩ = F) ∧
          (ClosedConcaveBifunction F ∧ ProperConcaveBifunction F →
            ClosedConvexBifunction (m := n) (n := m) (adjointOfConcaveBifunction ⟨F, hF⟩) ∧
              ProperConvexBifunction (m := n) (n := m) (adjointOfConcaveBifunction ⟨F, hF⟩)) ∧
          (PolyhedralConcaveBifunction F →
            PolyhedralConvexBifunction (m := n) (n := m) (adjointOfConcaveBifunction ⟨F, hF⟩))) := by
  constructor
  · intro hF
    rcases
      Bifunction.convexAdjoint_properties
        (F := F) (hF := hF) with
      ⟨hClosedAdj, hProperIff, hClosedProper, hPoly⟩
    refine ⟨hClosedAdj, hProperIff, ?_, ?_, hClosedProper, hPoly⟩
    -- The biadjoint-to-closure identity is the standard adjoint-graph rewrite followed by
    -- Fenchel biconjugation through the coordinate shuffle.
    exact
      Bifunction.convexBiadjoint_eq_closure
        (F := F) (hF := hF)
    intro hClosureFixed
    -- Delegate the fixed-point corollary to the dedicated closure-to-biadjoint helper.
    exact
      convexBiadjoint_eq_self_of_closure_eq_self
        (hF := hF) hClosureFixed
  · intro hF
    rcases
      Bifunction.concaveAdjoint_properties
        (G := F) (hG := hF) with
      ⟨hClosedAdj, hProperIff, hClosedProper, hPoly⟩
    refine ⟨hClosedAdj, hProperIff, ?_, ?_, hClosedProper, hPoly⟩
    -- The concave branch follows the same route after converting the negated adjoint graph into
    -- a concave conjugate.
    exact
      Bifunction.concaveBiadjoint_eq_closure
        (G := F) (hG := hF)
    intro hClosureFixed
    -- The concave fixed-point statement is the corresponding closure rewrite.
    exact
      concaveBiadjoint_eq_self_of_closure_eq_self
        (hF := hF) hClosureFixed

/-- A closed proper convex bifunction is polyhedral if its adjoint is polyhedral concave. -/
theorem polyhedral_of_polyhedralConvexAdjoint {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ClosedConvexBifunction F})
    (hProper : ProperConvexBifunction F.1)
    (hPolyDual : PolyhedralConcaveBifunction (adjointOfConvexBifunction ⟨F.1, F.2.1⟩)) :
    PolyhedralConvexBifunction F.1 := by
  let FCvx : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F} := ⟨F.1, F.2.1⟩
  have hPoly := concaveAdjoint_polyhedral (adjointOfConvexBifunctionAsConcave FCvx) hPolyDual
  change PolyhedralConvexBifunction (biadjointOfConvexBifunction FCvx) at hPoly
  rwa [convexBiadjoint_eq_self_of_closure_eq_self F.2.1
    (convexClosure_eq_self_of_closed_proper F.2 hProper)] at hPoly

end Bifunction
