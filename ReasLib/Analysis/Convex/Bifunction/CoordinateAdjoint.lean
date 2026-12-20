/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Closure
public import ReasLib.Analysis.Convex.Conjugate.Coordinate
public import ReasLib.Analysis.Convex.FunctionClosure.LinearPreimage
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Blocks.DotProduct

public import Mathlib.LinearAlgebra.Matrix.Dual
public import ReasLib.Analysis.Convex.Bifunction.IndicatorPairing

/-!
# Coordinate formulas for bifunction adjoints

The signed permutation `(x, u) ↦ (-u, x)` expresses adjoints through Fenchel
conjugation on concatenated coordinates. The convex adjoint has graph function
given by the negative conjugate of the original graph at the permuted vector.
The concave adjoint uses the conjugate of the negated graph at the negative of
that vector. These formulas give closed concave and closed convex adjoints,
respectively.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 30.
-/

@[expose] public section

open scoped Matrix

namespace Bifunction

/-- The signed block swap sends `(x, u)` to `(-u, x)` in concatenated coordinates. -/
def adjointCoordinateEquiv {m n : ℕ} :
    (Fin (n + m) → ℝ) ≃ₗ[ℝ] (Fin (m + n) → ℝ) where
  toFun z := Fin.append (fun i ↦ -z (Fin.natAdd n i)) (fun j ↦ z (Fin.castAdd m j))
  invFun z := Fin.append (fun j ↦ z (Fin.natAdd m j)) (fun i ↦ -z (Fin.castAdd n i))
  left_inv z := by simp [Fin.append_castAdd_natAdd]
  right_inv z := by simp [Fin.append_castAdd_natAdd]
  map_add' z w := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [add_comm]
  map_smul' c z := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

/-- The signed swap negates the second block and moves it to the front. -/
theorem adjointCoordinateEquiv_apply {m n : ℕ} (z : Fin (n + m) → ℝ) :
    adjointCoordinateEquiv z =
      Fin.append (fun i ↦ -z (Fin.natAdd n i)) (fun j ↦ z (Fin.castAdd m j)) := rfl

/-- The inverse signed swap moves the second block to the front and negates the first. -/
theorem adjointCoordinateEquiv_symm_apply {m n : ℕ} (z : Fin (m + n) → ℝ) :
    adjointCoordinateEquiv.symm z =
      Fin.append (fun j ↦ z (Fin.natAdd m j)) (fun i ↦ -z (Fin.castAdd n i)) := rfl

/-- The signed coordinate swap is surjective. -/
theorem adjointCoordinate_surjective {m n : ℕ} :
    Function.Surjective (adjointCoordinateEquiv (m := m) (n := n)) :=
  adjointCoordinateEquiv.surjective

/-- The negative signed coordinate swap is surjective. -/
theorem negAdjointCoordinate_surjective {m n : ℕ} :
    Function.Surjective (fun z ↦ -adjointCoordinateEquiv (m := m) (n := n) z) := by
  intro y
  obtain ⟨z, hz⟩ := adjointCoordinate_surjective (-y)
  exact ⟨z, by simp [hz]⟩

/-- Applying the signed swap after the negated reverse swap recovers the input. -/
theorem adjointCoordinate_apply_neg_reverse {m n : ℕ} (z : Fin (m + n) → ℝ) :
    adjointCoordinateEquiv (m := m) (n := n)
      (-adjointCoordinateEquiv (m := n) (n := m) z) = z := by
  have h : -adjointCoordinateEquiv (m := n) (n := m) z =
      (adjointCoordinateEquiv (m := m) (n := n)).symm z := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
      simp [adjointCoordinateEquiv_apply, adjointCoordinateEquiv_symm_apply]
  rw [h, LinearEquiv.apply_symm_apply]

/-- Applying the negative signed swap after the reverse swap recovers the input. -/
theorem negAdjointCoordinate_apply_reverse {m n : ℕ} (z : Fin (m + n) → ℝ) :
    -adjointCoordinateEquiv (m := m) (n := n)
      (adjointCoordinateEquiv (m := n) (n := m) z) = z := by
  simpa only [map_neg, neg_neg] using adjointCoordinate_apply_neg_reverse z

/-- The graph of the convex adjoint is the negative conjugate of the graph evaluated
at the signed swap `(x*, u*) ↦ (-u*, x*)`. -/
theorem convexAdjointGraph_eq_neg_fenchelConjugate {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F})
    (z : Fin (n + m) → ℝ) :
    bifunctionGraphFunction (adjointOfConvexBifunction F) z =
      -ERealConvex.fenchelConjugate (bifunctionGraphFunction F.1) (adjointCoordinateEquiv z) := by
  let x : Fin n → ℝ := fun j ↦ z (Fin.castAdd m j)
  let u : Fin m → ℝ := fun i ↦ z (Fin.natAdd n i)
  have h : Function.Surjective (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ Fin.append p.1 p.2) :=
    fun w ↦ ⟨(fun i ↦ w (Fin.castAdd n i), fun j ↦ w (Fin.natAdd m j)),
      Fin.append_castAdd_natAdd⟩
  rw [ERealConvex.fenchelConjugate_eq_neg_iInf, neg_neg, ← h.iInf_comp]
  change sInf (Set.range (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
    F.1 p.1 p.2 - (((p.2 ⬝ᵥ x : ℝ) : EReal)) + (((p.1 ⬝ᵥ u : ℝ) : EReal)))) = _
  rw [sInf_range]
  refine iInf_congr fun p ↦ ?_
  have hz : adjointCoordinateEquiv z = Fin.append (-u) x := rfl
  simp [hz, bifunctionGraphFunction, dotProduct_finAppend, sub_eq_add_neg,
    add_comm, add_left_comm]
  rw [EReal.neg_add (by simp) (by simp), neg_neg, sub_eq_add_neg]

/-- The graph of the concave adjoint is the conjugate of the negated graph evaluated
at the signed swap `(x*, u*) ↦ (u*, -x*)`. -/
theorem concaveAdjointGraph_eq_fenchelConjugate {m n : ℕ}
    (G : {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConcaveBifunction G})
    (z : Fin (n + m) → ℝ) :
    bifunctionGraphFunction (adjointOfConcaveBifunction G) z =
      ERealConvex.fenchelConjugate (fun w ↦ -bifunctionGraphFunction G.1 w)
        (-adjointCoordinateEquiv z) := by
  let x : Fin n → ℝ := fun j ↦ z (Fin.castAdd m j)
  let u : Fin m → ℝ := fun i ↦ z (Fin.natAdd n i)
  have h : Function.Surjective (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ Fin.append p.1 p.2) :=
    fun w ↦ ⟨(fun i ↦ w (Fin.castAdd n i), fun j ↦ w (Fin.natAdd m j)),
      Fin.append_castAdd_natAdd⟩
  rw [fenchelConjugate_eq_iSup, ← h.iSup_comp]
  change sSup (Set.range (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
    G.1 p.1 p.2 - (((p.2 ⬝ᵥ x : ℝ) : EReal)) + (((p.1 ⬝ᵥ u : ℝ) : EReal)))) = _
  rw [sSup_range]
  refine iSup_congr fun p ↦ ?_
  have hz : -adjointCoordinateEquiv z = Fin.append u (-x) := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
      simp [adjointCoordinateEquiv_apply, u, x]
  simp [hz, bifunctionGraphFunction, dotProduct_finAppend, sub_eq_add_neg,
    add_comm, add_left_comm]

/-- The adjoint of a convex bifunction is closed and concave on the reversed coordinates. -/
theorem convexAdjoint_closedConcave {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F}) :
    ClosedConcaveBifunction (adjointOfConvexBifunction F) := by
  have h := fenchelConjugate_closedConvex (m + n) (bifunctionGraphFunction F.1)
  have h' := closedConvexFunction_precomp_linearMap
    (adjointCoordinateEquiv (m := m) (n := n)).toLinearMap ⟨h.2, h.1⟩
  have heq : (fun z ↦ -bifunctionGraphFunction (adjointOfConvexBifunction F) z) =
      fun z ↦ ERealConvex.fenchelConjugate (bifunctionGraphFunction F.1)
        (adjointCoordinateEquiv z) := by
    funext z
    rw [convexAdjointGraph_eq_neg_fenchelConjugate, neg_neg]
  change ERealFunction.ClosedConvexFunction (fun z ↦ ERealConvex.fenchelConjugate
    (bifunctionGraphFunction F.1) (adjointCoordinateEquiv z)) at h'
  rw [← heq] at h'
  exact ⟨h'.1, h'.2⟩

end Bifunction

/-- The adjoint of a concave bifunction is a closed convex bifunction on the reversed product. -/
theorem adjointOfConcaveBifunction_closedConvex {m n : ℕ}
    (G : {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConcaveBifunction G}) :
    ClosedConvexBifunction (adjointOfConcaveBifunction G) := by
  have h := fenchelConjugate_closedConvex (m + n) (fun z ↦ -bifunctionGraphFunction G.1 z)
  have h' := closedConvexFunction_precomp_linearMap
    (-(Bifunction.adjointCoordinateEquiv (m := m) (n := n)).toLinearMap) ⟨h.2, h.1⟩
  have heq : bifunctionGraphFunction (adjointOfConcaveBifunction G) =
      fun z ↦ ERealConvex.fenchelConjugate (fun w ↦ -bifunctionGraphFunction G.1 w)
        (-Bifunction.adjointCoordinateEquiv z) :=
    funext (Bifunction.concaveAdjointGraph_eq_fenchelConjugate G)
  change ERealFunction.ClosedConvexFunction (fun z ↦ ERealConvex.fenchelConjugate
    (fun w ↦ -bifunctionGraphFunction G.1 w) (-Bifunction.adjointCoordinateEquiv z)) at h'
  rw [← heq] at h'
  exact ⟨h'.1, h'⟩

/-- The convex adjoint, packaged as a concave bifunction on the reversed variables. -/
noncomputable def adjointOfConvexBifunctionAsConcave {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F}) :
    {G : (Fin n → ℝ) → (Fin m → ℝ) → EReal // ConcaveBifunction G} :=
  ⟨adjointOfConvexBifunction F, (Bifunction.convexAdjoint_closedConcave F).1⟩

/-- The concave adjoint, packaged as a convex bifunction on the reversed variables. -/
noncomputable def adjointOfConcaveBifunctionAsConvex {m n : ℕ}
    (G : {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConcaveBifunction G}) :
    {F : (Fin n → ℝ) → (Fin m → ℝ) → EReal // ConvexBifunction F} :=
  ⟨adjointOfConcaveBifunction G, (adjointOfConcaveBifunction_closedConvex G).1⟩

namespace Bifunction

/-- The coordinate adjoint of a convex bifunction equals its evaluation-pairing adjoint
at the two signed dot-product dual vectors. -/
theorem adjointOfConvex_eq_signedDual
    {m n : Nat} {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hF_convex : ConvexBifunction F) :
    adjointOfConvexBifunction ⟨F, hF_convex⟩ =
      fun xStar uStar =>
        bifunctionAdjoint F (dotProductEquiv ℝ (Fin n) (-xStar))
          (dotProductEquiv ℝ (Fin m) (-uStar)) := by
  funext xStar uStar
  simp only [adjointOfConvexBifunction]
  rw [sInf_range]
  calc
    (⨅ p : (Fin m → ℝ) × (Fin n → ℝ),
        F p.1 p.2 - ↑(p.2 ⬝ᵥ xStar) + ↑(p.1 ⬝ᵥ uStar)) =
      ⨅ u : Fin m → ℝ, ⨅ x : Fin n → ℝ,
        (F u x - ↑(x ⬝ᵥ xStar) + ↑(u ⬝ᵥ uStar)) := by
          rw [iInf_prod]
    _ =
      ⨅ u : Fin m → ℝ, ⨅ x : Fin n → ℝ,
        ↑(((dotProductEquiv ℝ (Fin n)) (-xStar)) x) +
          -↑(((dotProductEquiv ℝ (Fin m)) (-uStar)) u) +
          F u x := by
            refine iInf_congr ?_
            intro u
            refine iInf_congr ?_
            intro x
            simp [dotProductEquiv_apply_apply, dotProduct_comm, sub_eq_add_neg, add_left_comm,
              add_comm]
    _ =
      bifunctionAdjoint F (dotProductEquiv ℝ (Fin n) (-xStar))
        (dotProductEquiv ℝ (Fin m) (-uStar)) := by
          rw [bifunctionAdjoint]

/-- A single primal value below positive infinity bounds the defining infimum of the
coordinate adjoint below positive infinity at every dual pair. -/
theorem coordinateAdjoint_ne_top_of_primalWitness
    {m n : Nat} {H : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hH_convex : ConvexBifunction H)
    (hWitness : ∃ u : Fin m → ℝ, ∃ x : Fin n → ℝ, H u x ≠ (⊤ : EReal)) :
    ∀ xStar : Fin n → ℝ, ∀ uStar : Fin m → ℝ,
      adjointOfConvexBifunction ⟨H, hH_convex⟩ xStar uStar ≠ (⊤ : EReal) := by
  intro xStar uStar
  rcases hWitness with ⟨u, x, hHx⟩
  have hTermNeTop :
      H u x - (((x ⬝ᵥ xStar : ℝ) : EReal)) + (((u ⬝ᵥ uStar : ℝ) : EReal)) ≠ (⊤ : EReal) := by
    have hLeftNeTop :
        H u x + (-(((x ⬝ᵥ xStar : ℝ) : EReal))) ≠ (⊤ : EReal) := by
      exact EReal.add_ne_top hHx (by simp)
    simpa [sub_eq_add_neg, add_assoc] using
      EReal.add_ne_top hLeftNeTop (by simp)
  intro hTop
  have hLe :
      adjointOfConvexBifunction ⟨H, hH_convex⟩ xStar uStar ≤
        H u x - (((x ⬝ᵥ xStar : ℝ) : EReal)) + (((u ⬝ᵥ uStar : ℝ) : EReal)) := by
    rw [adjointOfConvexBifunction]
    exact sInf_le ⟨(u, x), rfl⟩
  have hTopLe :
      (⊤ : EReal) ≤
        H u x - ((((x ⬝ᵥ xStar : ℝ) : EReal))) + ((((u ⬝ᵥ uStar : ℝ) : EReal))) := by
    simpa [hTop] using hLe
  exact hTermNeTop (top_unique hTopLe)

end Bifunction
