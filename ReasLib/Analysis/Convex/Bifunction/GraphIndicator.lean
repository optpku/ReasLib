/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.IndicatorPairing
public import ReasLib.Analysis.Convex.Bifunction.Composition
public import ReasLib.Analysis.Convex.Bifunction.CoordinateProgram
public import ReasLib.Analysis.Convex.Bifunction
public import ReasLib.LinearAlgebra.Matrix.Dual.Adjoint
public import ReasLib.Analysis.Convex.Bifunction.Adjoint
public import ReasLib.Analysis.Convex.ExtendedIndicator.Negative
import ReasLib.Analysis.Convex.ExtendedIndicator
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Graph indicators of linear maps

The convex indicator of the graph of a linear map has an adjoint equal to the negative
indicator of the graph of its algebraic adjoint. Its value at dual functionals `q` and
`p` is zero when `p = q.comp A`, and negative infinity otherwise.

Graph indicators are proper and have convex output slices. For coordinate linear maps,
infimal composition of their convex graph indicators gives the graph indicator of the
composite map. Inverting the convex graph indicator of a coordinate linear equivalence
gives the concave indicator of the inverse graph. Taking the concave adjoint then gives
the convex graph indicator of the coordinate adjoint of the inverse.
-/

@[expose] public section

namespace Bifunction

variable {U X : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup X] [Module ℝ X]

/-- The adjoint of the convex indicator of a linear map's graph is the negative indicator
of the graph of its algebraic adjoint. -/
theorem adjoint_graphIndicator (A : U →ₗ[ℝ] X) (q : Module.Dual ℝ X) (p : Module.Dual ℝ U) :
    adjoint (fun u => extendedIndicator {A u}) q p = negIndicatorEReal {q.comp A} p := by
  classical
  by_cases h : p = q.comp A
  · subst p
    rw [negIndicatorEReal_of_mem (Set.mem_singleton _)]
    apply le_antisymm
    · exact (iInf_le _ (0, 0)).trans (by simp)
    · apply le_iInf
      rintro ⟨u, x⟩
      by_cases hx : x = A u
      · subst x
        simp only [extendedIndicator_of_mem (Set.mem_singleton _),
          zero_sub, LinearMap.comp_apply, ← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel,
          EReal.coe_zero, le_refl]
      · simp [extendedIndicator_of_not_mem (show x ∉ ({A u} : Set X) from hx)]
  · rw [negIndicatorEReal_of_not_mem (show p ∉ ({q.comp A} : Set _) from h)]
    rw [EReal.eq_bot_iff_forall_lt]
    intro r
    have hne : p - q.comp A ≠ 0 := sub_ne_zero.mpr h
    obtain ⟨u, hu⟩ := LinearMap.surjective hne (r - 1)
    have hv : p u - q (A u) = r - 1 := hu
    refine (iInf_le _ (u, A u)).trans_lt ?_
    simp only [extendedIndicator_of_mem (Set.mem_singleton _), zero_sub, ← EReal.coe_neg,
      ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith

end Bifunction

namespace Bifunction.GraphIndicator

private theorem graph_iff_symm_graph {m n : Nat}
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (u : Fin m → ℝ) (x : Fin n → ℝ) :
    x = A u ↔ u = A.symm x := by
  constructor
  · -- Apply `A⁻¹` to move from the graph of `A` to the graph of `A⁻¹`.
    intro hx
    calc
      u = A.symm (A u) := by simp
      _ = A.symm x := by rw [hx]
  · -- Apply `A` to move back from the graph of `A⁻¹` to the graph of `A`.
    intro hu
    calc
      x = A (A.symm x) := by simp
      _ = A u := by rw [hu]

private theorem inverse_eq_concaveIndicator {m n : Nat}
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    bifunctionInverse (convexIndicatorBifunctionLinear A.toLinearMap) =
      concaveIndicatorBifunctionLinear A.symm.toLinearMap := by
  funext x u
  by_cases hx : x = A u
  · -- On the graph, both bifunctions evaluate to `0`.
    have hu : u = A.symm x :=
      (graph_iff_symm_graph A u x).mp hx
    have hconv :
        convexIndicatorBifunctionLinear A.toLinearMap u x = 0 := by
      simp [convexIndicatorBifunctionLinear, hx]
    have hconc :
        concaveIndicatorBifunctionLinear A.symm.toLinearMap x u = 0 := by
      simp [concaveIndicatorBifunctionLinear, hu]
    calc
      bifunctionInverse (convexIndicatorBifunctionLinear A.toLinearMap) x u
          = -(convexIndicatorBifunctionLinear A.toLinearMap u x) := by
              rfl
      _ = -(0 : EReal) := by rw [hconv]
      _ = 0 := by simp
      _ = concaveIndicatorBifunctionLinear A.symm.toLinearMap x u := by
            rw [hconc]
  · -- Off the graph, negating `+∞` produces `-∞`, matching the concave indicator.
    have hu : u ≠ A.symm x := by
      simpa [graph_iff_symm_graph A u x] using hx
    have hconv :
        convexIndicatorBifunctionLinear A.toLinearMap u x = ⊤ := by
      simp [convexIndicatorBifunctionLinear, hx]
    have hconc :
        concaveIndicatorBifunctionLinear A.symm.toLinearMap x u = ⊥ := by
      simp [concaveIndicatorBifunctionLinear, hu]
    calc
      bifunctionInverse (convexIndicatorBifunctionLinear A.toLinearMap) x u
          = -(convexIndicatorBifunctionLinear A.toLinearMap u x) := by
              rfl
      _ = -⊤ := by rw [hconv]
      _ = ⊥ := by simp
      _ = concaveIndicatorBifunctionLinear A.symm.toLinearMap x u := by
            rw [hconc]

private theorem adjoint_graphTerm {m n : Nat}
    (B : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (uStar : Fin m → ℝ) (xStar x : Fin n → ℝ) :
    concaveIndicatorBifunctionLinear B x (B x) - (((dotProduct (B x) uStar : ℝ) : EReal)) +
        (((dotProduct x xStar : ℝ) : EReal)) =
      (((dotProduct x (xStar - LinearMap.coordinateAdjoint B uStar) : ℝ) : EReal)) := by
  calc
    concaveIndicatorBifunctionLinear B x (B x) - (((dotProduct (B x) uStar : ℝ) : EReal)) +
        (((dotProduct x xStar : ℝ) : EReal))
        = (((dotProduct x xStar : ℝ) - dotProduct (B x) uStar : ℝ) : EReal) := by
            simp [concaveIndicatorBifunctionLinear, sub_eq_add_neg, add_comm]
    _ = (((dotProduct x xStar : ℝ) -
        dotProduct x (LinearMap.coordinateAdjoint B uStar) : ℝ) : EReal) := by
          rw [LinearMap.dotProduct_coordinateAdjoint]
    _ = (((dotProduct x (xStar - LinearMap.coordinateAdjoint B uStar) : ℝ) : EReal)) := by
          rw [dotProduct_sub]

private theorem supAdjoint_eq_zero_on_graph {m n : Nat}
    (B : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hB : ConcaveBifunction (concaveIndicatorBifunctionLinear B))
    (uStar : Fin m → ℝ) (xStar : Fin n → ℝ)
    (hx : xStar = LinearMap.coordinateAdjoint B uStar) :
    adjointOfConcaveBifunction (m := n) (n := m)
        ⟨concaveIndicatorBifunctionLinear B,
          hB⟩ uStar xStar = 0 := by
  subst hx
  apply le_antisymm
  · -- Every on-graph term becomes `0`, while off-graph terms are already `-∞`.
    rw [adjointOfConcaveBifunction]
    refine sSup_le ?_
    intro a ha
    rcases ha with ⟨⟨x, u⟩, rfl⟩
    change
      concaveIndicatorBifunctionLinear B x u - (((dotProduct u uStar : ℝ) : EReal)) +
        (((dotProduct x (LinearMap.coordinateAdjoint B uStar) : ℝ) : EReal)) ≤ 0
    by_cases hu : u = B x
    · rw [hu]
      have hterm :
          concaveIndicatorBifunctionLinear B x (B x) - (((dotProduct (B x) uStar : ℝ) : EReal)) +
              (((dotProduct x (LinearMap.coordinateAdjoint B uStar) : ℝ) : EReal)) = 0 := by
        calc
          concaveIndicatorBifunctionLinear B x (B x) - (((dotProduct (B x) uStar : ℝ) : EReal)) +
              (((dotProduct x (LinearMap.coordinateAdjoint B uStar) : ℝ) : EReal))
              = (((dotProduct x
                    ((LinearMap.coordinateAdjoint B uStar) - LinearMap.coordinateAdjoint B uStar) :
                      ℝ) : EReal)) := by
                  simpa using
                    adjoint_graphTerm
                      B uStar (LinearMap.coordinateAdjoint B uStar) x
          _ = 0 := by simp
      rw [hterm]
    · simp [concaveIndicatorBifunctionLinear, hu]
  · -- The graph point `(0, B 0)` realizes the value `0`.
    rw [adjointOfConcaveBifunction]
    refine le_sSup ?_
    refine ⟨(0, B 0), ?_⟩
    simp [concaveIndicatorBifunctionLinear]

private theorem supAdjoint_eq_top_off_graph {m n : Nat}
    (B : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hB : ConcaveBifunction (concaveIndicatorBifunctionLinear B))
    (uStar : Fin m → ℝ) (xStar : Fin n → ℝ)
    (hx : xStar ≠ LinearMap.coordinateAdjoint B uStar) :
    adjointOfConcaveBifunction (m := n) (n := m)
        ⟨concaveIndicatorBifunctionLinear B,
          hB⟩ uStar xStar = ⊤ := by
  let c : Fin n → ℝ := xStar - LinearMap.coordinateAdjoint B uStar
  have hc : c ≠ 0 := by
    intro hc0
    apply hx
    exact sub_eq_zero.mp hc0
  apply (EReal.eq_top_iff_forall_lt _).2
  intro q
  rcases exists_dotProduct_eq_of_ne_zero n c (q + 1) hc with ⟨x, hxDot⟩
  have hq :
      (((q : ℝ) : EReal)) < (((q + 1 : ℝ) : EReal)) := by
    exact_mod_cast (show q < q + 1 by linarith)
  refine lt_of_lt_of_le hq (le_sSup ?_)
  refine ⟨(x, B x), ?_⟩
  change
    concaveIndicatorBifunctionLinear B x (B x) - (((dotProduct (B x) uStar : ℝ) : EReal)) +
      (((dotProduct x xStar : ℝ) : EReal)) = (((q + 1 : ℝ) : EReal))
  calc
    concaveIndicatorBifunctionLinear B x (B x) - (((dotProduct (B x) uStar : ℝ) : EReal)) +
        (((dotProduct x xStar : ℝ) : EReal))
        = (((dotProduct x c : ℝ) : EReal)) := by
            simpa [c] using
              adjoint_graphTerm B uStar xStar x
    _ = (((q + 1 : ℝ) : EReal)) := by rw [hxDot]

private theorem supAdjoint_eq_convexIndicator {m n : Nat}
    (B : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hB : ConcaveBifunction (concaveIndicatorBifunctionLinear B)) :
    adjointOfConcaveBifunction (m := n) (n := m)
        ⟨concaveIndicatorBifunctionLinear B,
          hB⟩ =
      convexIndicatorBifunctionLinear (LinearMap.coordinateAdjoint B) := by
  funext uStar xStar
  by_cases hx : xStar = LinearMap.coordinateAdjoint B uStar
  · -- On the dual graph both sides are `0`.
    simpa [convexIndicatorBifunctionLinear, hx] using
      supAdjoint_eq_zero_on_graph B hB uStar xStar hx
  · -- Off the dual graph both sides are `+∞`.
    simpa [convexIndicatorBifunctionLinear, hx] using
      supAdjoint_eq_top_off_graph B hB uStar xStar hx

/-- Inverting the convex indicator of a linear equivalence gives the concave indicator of the
inverse graph. The concave adjoint of that indicator is the convex indicator of the graph of
the coordinate adjoint of the inverse. -/
theorem inverse_and_adjoint {m n : ℕ}
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    bifunctionInverse (convexIndicatorBifunctionLinear A.toLinearMap) =
        concaveIndicatorBifunctionLinear A.symm.toLinearMap ∧
      adjointOfConcaveBifunction
          ⟨concaveIndicatorBifunctionLinear A.symm.toLinearMap,
            by
              let B := A.symm.toLinearMap
              let graphSet : Set (Fin (n + m) → ℝ) :=
                {z | (fun j => z (Fin.natAdd n j)) = B (fun i => z (Fin.castAdd m i))}
              have hGraphSetConvex : Convex ℝ graphSet := by
                intro z₁ hz₁ z₂ hz₂ a b ha hb hab
                change
                  (fun j => (a • z₁ + b • z₂) (Fin.natAdd n j)) =
                    B (fun i => (a • z₁ + b • z₂) (Fin.castAdd m i))
                have hz₁j :
                    ∀ j, z₁ (Fin.natAdd n j) = (B (fun i => z₁ (Fin.castAdd m i))) j :=
                  congrFun hz₁
                have hz₂j :
                    ∀ j, z₂ (Fin.natAdd n j) = (B (fun i => z₂ (Fin.castAdd m i))) j :=
                  congrFun hz₂
                ext j
                calc
                  (a • z₁ + b • z₂) (Fin.natAdd n j)
                      = a * z₁ (Fin.natAdd n j) + b * z₂ (Fin.natAdd n j) := by simp
                  _ = a * (B (fun i => z₁ (Fin.castAdd m i))) j +
                        b * (B (fun i => z₂ (Fin.castAdd m i))) j := by rw [hz₁j j, hz₂j j]
                  _ = (B (a • (fun i => z₁ (Fin.castAdd m i)) +
                        b • (fun i => z₂ (Fin.castAdd m i)))) j := by
                        simp [map_add, map_smul]
                  _ = (B (fun i => (a • z₁ + b • z₂) (Fin.castAdd m i))) j := by
                        rfl
              have hIndicatorConvex :
                  ConvexFunction (extendedIndicator graphSet) :=
                (convexFunctionOn_univ_iff_is_convex_function _).2
                  ((is_convex_function_iff_convex_real_epigraph _).2
                    ((extendedIndicator_convex_real_epigraph_iff_convex _).2 hGraphSetConvex))
              have hGraphEq :
                  (fun z : Fin (n + m) → ℝ =>
                    -bifunctionGraphFunction (concaveIndicatorBifunctionLinear B) z) =
                  extendedIndicator graphSet := by
                funext z
                by_cases hEq : (fun j => z (Fin.natAdd n j)) = B (fun i => z (Fin.castAdd m i))
                · have hz : z ∈ graphSet := by simpa [graphSet] using hEq
                  simp [bifunctionGraphFunction, concaveIndicatorBifunctionLinear, hEq, extendedIndicator_of_mem hz]
                · have hz : z ∉ graphSet := by simpa [graphSet] using hEq
                  simp [bifunctionGraphFunction, concaveIndicatorBifunctionLinear, hEq, extendedIndicator_of_not_mem hz]
              change ConvexFunction
                (fun z => -bifunctionGraphFunction (concaveIndicatorBifunctionLinear B) z)
              rw [hGraphEq]
              exact hIndicatorConvex⟩ =
        convexIndicatorBifunctionLinear (LinearMap.coordinateAdjoint A.symm.toLinearMap) :=
  ⟨inverse_eq_concaveIndicator A, supAdjoint_eq_convexIndicator A.symm.toLinearMap _⟩

/-- The convex graph indicator of a linear map never takes negative infinity and is finite
at a point of the graph. -/
theorem proper {U X : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid X] [Module ℝ X] (A : U →ₗ[ℝ] X) :
    (∀ u x, convexIndicatorBifunctionLinear A u x ≠ ⊥) ∧
      ∃ u x, convexIndicatorBifunctionLinear A u x ≠ ⊤ := by
  constructor
  · intro u x
    by_cases hx : x = A u <;> simp [convexIndicatorBifunctionLinear, hx]
  · exact ⟨0, A 0, by simp [convexIndicatorBifunctionLinear]⟩

/-- Each output slice of the convex graph indicator of `A` has a convex real-height
epigraph, since it is the extended indicator of the singleton `{A u}`. -/
theorem isFiberwiseConvex {U X : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid X] [Module ℝ X] (A : U →ₗ[ℝ] X) :
    IsFiberwiseConvexBifunction (convexIndicatorBifunctionLinear A) := by
  intro u
  have hSlice : convexIndicatorBifunctionLinear A u = extendedIndicator {A u} := by
    funext x
    by_cases hx : x = A u
    · simp [convexIndicatorBifunctionLinear, hx,
        extendedIndicator_of_mem (show x ∈ ({A u} : Set X) from hx)]
    · simp [convexIndicatorBifunctionLinear, hx,
        extendedIndicator_of_not_mem (show x ∉ ({A u} : Set X) from hx)]
  change Convex ℝ (realEpigraph (convexIndicatorBifunctionLinear A u))
  rw [hSlice]
  exact (extendedIndicator_convex_real_epigraph_iff_convex _).2 (convex_singleton (A u))

/-- The convex graph indicator of a coordinate linear map as a globally proper bifunction
with convex output slices. -/
noncomputable def fiberwiseProper {m n : Nat}
    (A : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) : FiberwiseProperConvexBifunction m n :=
  ⟨convexIndicatorBifunctionLinear A, proper A, isFiberwiseConvex A⟩

/-- The kernel of the bundled graph indicator is the convex graph indicator of the same map. -/
@[simp] theorem fiberwiseProper_toFun {m n : Nat}
    (A : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    (fiberwiseProper A).toFun = convexIndicatorBifunctionLinear A :=
  rfl

/-- At the intermediate point `A u`, the sum of the graph indicators equals the indicator
of the composite graph. -/
private theorem graphSummand_eq {m n p : Nat}
    (A : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B : (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ))
    (u : Fin m → ℝ) (y : Fin p → ℝ) :
    convexIndicatorBifunctionLinear A u (A u) + convexIndicatorBifunctionLinear B (A u) y =
      convexIndicatorBifunctionLinear (B.comp A) u y := by
  -- Collapse the first indicator at its graph point and rewrite the remaining graph condition.
  simp [convexIndicatorBifunctionLinear]

/-- Every sum of two convex graph indicators is nonnegative. -/
private theorem graphSummand_nonneg {m n p : Nat}
    (A : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B : (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ))
    (u : Fin m → ℝ) (y : Fin p → ℝ) (x : Fin n → ℝ) :
    0 ≤ convexIndicatorBifunctionLinear A u x + convexIndicatorBifunctionLinear B x y := by
  -- Split on whether `x` lies on the graph of `A`, then on whether `y` lies on the graph of `B`.
  by_cases hx : x = A u
  · by_cases hy : y = B (A u)
    · simp [convexIndicatorBifunctionLinear, hx, hy]
    · simp [convexIndicatorBifunctionLinear, hx, hy]
  · by_cases hy : y = B x
    · simp [convexIndicatorBifunctionLinear, hx, hy]
    · simp [convexIndicatorBifunctionLinear, hx, hy]

/-- Off the composite graph, the sum of the two graph indicators is positive infinity
at every intermediate point. -/
private theorem graphSummand_eq_top {m n p : Nat}
    (A : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B : (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ))
    (u : Fin m → ℝ) (y : Fin p → ℝ) (x : Fin n → ℝ)
    (hy : y ≠ B (A u)) :
    convexIndicatorBifunctionLinear A u x + convexIndicatorBifunctionLinear B x y = ⊤ := by
  -- If `x = A u`, the second indicator is already off the graph; otherwise the first one is `⊤`.
  by_cases hx : x = A u
  · subst hx
    simp [convexIndicatorBifunctionLinear, hy]
  · by_cases hxy : y = B x
    · simp [convexIndicatorBifunctionLinear, hx, hxy]
    · simp [convexIndicatorBifunctionLinear, hx, hxy]

-- Proof sketch: Unfold `bifunctionCompose` and the two indicator bifunctions. For fixed `u` and `y`,
-- the infimum over `x` is `0` exactly when `y = B (A u)` (take `x = A u`), and is `+∞` otherwise.
/-- Infimal composition of the convex graph indicators of linear maps `A` and `B` is the
convex indicator of the graph of `B.comp A`. -/
theorem compose_eq {m n p : Nat}
    (A : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (B : (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ)) :
    bifunctionCompose (fiberwiseProper B)
        (fiberwiseProper A) =
      convexIndicatorBifunctionLinear (B.comp A) := by
  funext u y
  rw [bifunctionCompose]
  by_cases hy : y = B (A u)
  · -- On the composite graph, choose the witness `x = A u` to get the upper bound `0`.
    have hupper :
        (⨅ x : Fin n → ℝ,
            convexIndicatorBifunctionLinear A u x + convexIndicatorBifunctionLinear B x y) ≤ 0 := by
      calc
        (⨅ x : Fin n → ℝ,
            convexIndicatorBifunctionLinear A u x + convexIndicatorBifunctionLinear B x y) ≤
            convexIndicatorBifunctionLinear A u (A u) + convexIndicatorBifunctionLinear B (A u) y := by
              exact iInf_le _ (A u)
        _ = convexIndicatorBifunctionLinear (B.comp A) u y :=
          graphSummand_eq A B u y
        _ = 0 := by
          simp [convexIndicatorBifunctionLinear, hy]
    -- Every summand is at least `0`, so the infimum cannot drop below `0`.
    have hlower :
        0 ≤ (⨅ x : Fin n → ℝ,
            convexIndicatorBifunctionLinear A u x + convexIndicatorBifunctionLinear B x y) := by
      refine le_iInf ?_
      intro x
      exact graphSummand_nonneg A B u y x
    have hrhs : convexIndicatorBifunctionLinear (B.comp A) u y = 0 := by
      simp [convexIndicatorBifunctionLinear, hy]
    rw [hrhs]
    exact le_antisymm hupper hlower
  · -- Off the composite graph, every summand is `⊤`, so the infimum is also `⊤`.
    have hsummand :
        ∀ x : Fin n → ℝ,
          convexIndicatorBifunctionLinear A u x + convexIndicatorBifunctionLinear B x y = ⊤ := by
      intro x
      exact graphSummand_eq_top A B u y x hy
    have hlower :
        (⊤ : EReal) ≤ (⨅ x : Fin n → ℝ,
            convexIndicatorBifunctionLinear A u x + convexIndicatorBifunctionLinear B x y) := by
      refine le_iInf ?_
      intro x
      rw [hsummand x]
    have hrhs : convexIndicatorBifunctionLinear (B.comp A) u y = ⊤ := by
      simp [convexIndicatorBifunctionLinear, hy]
    rw [hrhs]
    exact le_antisymm le_top hlower

end Bifunction.GraphIndicator
