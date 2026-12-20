/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.DualProgram
public import ReasLib.Analysis.Convex.Conjugate.Concave.Biconjugate
public import ReasLib.Data.EReal.RealTranslation
import ReasLib.Analysis.Convex.Conjugate.Concave.SignTransport
import ReasLib.Analysis.Convex.LinearImage
public import ReasLib.LinearAlgebra.CoordinateProjection

/-!
# Conjugacy of primal and dual objective sections

The zero-perturbation section of the adjoint is the concave conjugate
of the negated primal marginal, and conjugating that section recovers
the negative of the convex closure of the marginal. For a closed proper
convex bifunction, the primal zero section is the Fenchel conjugate of
the negated dual marginal. Its own conjugate is the negative of the
concave closure of the dual marginal.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 30.
-/

public section

namespace Bifunction

/-- The projection fiber of the graph function over `u` is exactly
the range of the slice `x ↦ F(u, x)`. -/
lemma projectionFiber_eq_sectionRange {m n : ℕ}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u : Fin m → ℝ) :
    {z : EReal | ∃ w : Fin (m + n) → ℝ,
      projectionLinearMap (Nat.le_add_right m n) w = u ∧ z = bifunctionGraphFunction F w} =
      Set.range (fun x : Fin n → ℝ => F u x) := by
  ext z
  constructor
  · -- Recover the trailing `x`-coordinates from a graph point in the projection fiber.
    intro hz
    rcases hz with ⟨w, hwproj, rfl⟩
    refine ⟨fun j => w (Fin.natAdd m j), ?_⟩
    have hwproj' := (projectionLinearMap_eq_iff (hmn := Nat.le_add_right m n) w u).1 hwproj
    have hw_eq : w = Fin.append u (fun j => w (Fin.natAdd m j)) := by
      funext i
      cases Nat.lt_or_ge i.1 m with
      | inl hi =>
          let j : Fin m := ⟨i.1, hi⟩
          have hj : j.castAdd n = i := Fin.ext rfl
          rw [← hj, Fin.append_left]
          exact hwproj' j
      | inr hi =>
          let j : Fin n := ⟨i.1 - m, by omega⟩
          have hj : Fin.natAdd m j = i := by
            ext
            simp [j]
            omega
          have hji : w (Fin.natAdd m j) = w i := congrArg w hj
          simp [Fin.append, Fin.addCases, hi, hj] at hji ⊢
    rw [hw_eq]
    simp [bifunctionGraphFunction]
  · -- Conversely, append the fixed `u`-coordinates to any slice point.
    intro hz
    rcases hz with ⟨x, rfl⟩
    refine ⟨Fin.append u x, ?_, ?_⟩
    · refine (projectionLinearMap_eq_iff (hmn := Nat.le_add_right m n) _ _).2 ?_
      intro i
      change Fin.append u x ⟨↑i, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ = u i
      simp [Fin.append, Fin.addCases]
    · simp [bifunctionGraphFunction]

/-- The primal perturbation-value function `u ↦ inf_x F(u, x)` is
convex. -/
lemma convex_primalValue {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F}) :
    ConvexFunction (convexProgramAssociatedWith F.1) := by
  -- View the primal value as the infimum of the graph function along the first-coordinate fibers.
  have hconvOn :
      ConvexFunctionOn (S := (Set.univ : Set (Fin m → ℝ)))
        (fun u =>
          sInf { z : EReal | ∃ w : Fin (m + n) → ℝ,
            projectionLinearMap (Nat.le_add_right m n) w = u ∧
              z = bifunctionGraphFunction F.1 w }) := by
    simpa using
      (convexFunctionOn_inf_fiber_linearMap
        (A := projectionLinearMap (Nat.le_add_right m n))
        (h := bifunctionGraphFunction F.1) F.2)
  have hfun :
      (fun u : Fin m → ℝ =>
        sInf { z : EReal | ∃ w : Fin (m + n) → ℝ,
          projectionLinearMap (Nat.le_add_right m n) w = u ∧
            z = bifunctionGraphFunction F.1 w }) =
        convexProgramAssociatedWith F.1 := by
    funext u
    -- Replace the projection fiber by the corresponding slice range.
    simp [convexProgramAssociatedWith,
      projectionFiber_eq_sectionRange, sInf_range]
  simpa [ConvexFunction, hfun] using hconvOn

/-- The negated primal value function is concave. -/
lemma concave_neg_primalValue {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F}) :
    ConcaveFunction (fun u => -(convexProgramAssociatedWith F.1 u)) := by
  -- Concavity is exactly convexity of the negated function.
  simpa [ConcaveFunction] using
    convex_primalValue (F := F)

/-- The dual objective slice is the concave conjugate of the negated
primal value function. -/
lemma concaveConjugate_neg_primalValue
    {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F})
    (uStar : Fin m → ℝ) :
    ERealConvex.concaveConjugate (fun u => -(convexProgramAssociatedWith F.1 u)) uStar =
      adjointOfConvexBifunction F 0 uStar := by
  -- Unfold both sides and commute the finite affine term through the inner infimum.
  calc
    ERealConvex.concaveConjugate (fun u => -(convexProgramAssociatedWith F.1 u)) uStar
        = iInf (fun u : Fin m → ℝ =>
            (((u ⬝ᵥ uStar : ℝ) : EReal) + convexProgramAssociatedWith F.1 u)) := by
              simp [ERealConvex.concaveConjugate, ERealFunction.concaveConjugate, sInf_range]
    _ = iInf (fun u : Fin m → ℝ =>
          iInf (fun x : Fin n → ℝ => (((u ⬝ᵥ uStar : ℝ) : EReal) + F.1 u x))) := by
          congr 1
          funext u
          rw [convexProgramAssociatedWith, sInf_range]
          simpa using
            EReal.real_add_iInf (c := (u ⬝ᵥ uStar : ℝ))
              (fun x : Fin n → ℝ => F.1 u x)
    _ = iInf (fun p : (Fin m → ℝ) × (Fin n → ℝ) =>
          F.1 p.1 p.2 + (((p.1 ⬝ᵥ uStar : ℝ) : EReal))) := by
          simpa [add_comm, iInf_prod']
    _ = adjointOfConvexBifunction F 0 uStar := by
          simp [adjointOfConvexBifunction, sInf_range, sub_eq_add_neg, add_comm]

/-- Rewriting the closure of the negated primal value uses the usual
sign-change relation between concave and convex closure. -/
lemma concaveClosure_neg_primalValue
    {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F}) :
    concaveClosure (fun u => -(convexProgramAssociatedWith F.1 u)) =
      (fun u => -(convexFunctionClosure (convexProgramAssociatedWith F.1) u)) := by
  -- The argument is a direct specialization of `concaveClosure_eq_neg_convexClosure_neg`.
  funext u
  simp [concaveClosure]

/-- The Fenchel conjugate of the negated dual perturbation reduces to
the graph-function biconjugate evaluated at the point `(0, x)`. -/
lemma dualValueConjugate_eq_graphBiconjugate
    {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F})
    (x : Fin n → ℝ) :
    ERealConvex.fenchelConjugate (fun xStar => -((concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F)) xStar)) x =
      ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate (bifunctionGraphFunction F.1))
        (Fin.append 0 x) := by
  have hBiconj :
      ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate (bifunctionGraphFunction F.1)) =
        convexFunctionClosure (bifunctionGraphFunction F.1) := by
    -- The graph-function biconjugate is the canonical convex closure of the graph.
    simpa only using
      (ERealConvex.biconjugate_eq_convexFunctionClosure
        (n := m + n) (f := bifunctionGraphFunction F.1)
        (by simpa [ConvexBifunction] using F.2))
  have hBiadjoint :
      biadjointOfConvexBifunction F = convexBifunctionClosure F.1 := by
    -- Theorem 6.30.11 already identifies the convex biadjoint with the graph closure.
    exact
      Bifunction.convexBiadjoint_eq_closure
        (F := F.1) F.2
  have hAdjointSlice :
      iSup (fun p : (Fin n → ℝ) × (Fin m → ℝ) =>
        adjointOfConvexBifunction F p.1 p.2 + (((p.1 ⬝ᵥ x : ℝ) : EReal))) =
        adjointOfConcaveBifunction (adjointOfConvexBifunctionAsConcave F) 0 x := by
    -- Evaluate the adjoint-of-concave formula at the zero first coordinate and the slice point `x`.
    calc
      iSup (fun p : (Fin n → ℝ) × (Fin m → ℝ) =>
          adjointOfConvexBifunction F p.1 p.2 + (((p.1 ⬝ᵥ x : ℝ) : EReal)))
        = iSup (fun p : (Fin n → ℝ) × (Fin m → ℝ) =>
            (((p.1 ⬝ᵥ x : ℝ) : EReal)) + (adjointOfConvexBifunctionAsConcave F).1 p.1 p.2) := by
              refine iSup_congr ?_
              intro p
              simp [adjointOfConvexBifunctionAsConcave, add_comm]
      _ = adjointOfConcaveBifunction (adjointOfConvexBifunctionAsConcave F) 0 x := by
            simp [adjointOfConcaveBifunction, sSup_range, sub_eq_add_neg, add_comm]
  calc
    ERealConvex.fenchelConjugate (fun xStar => -((concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F)) xStar)) x
      = iSup (fun xStar : Fin n → ℝ =>
          (((xStar ⬝ᵥ x : ℝ) : EReal)) + (concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F)) xStar) := by
            -- Expand the outer Fenchel conjugate and cancel the double negation in the integrand.
            simp [fenchelConjugate_eq_iSup, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    _ = iSup (fun xStar : Fin n → ℝ =>
          iSup (fun uStar : Fin m → ℝ =>
            (((xStar ⬝ᵥ x : ℝ) : EReal)) + adjointOfConvexBifunction F xStar uStar)) := by
          -- Unfold the dual perturbation and commute the finite affine term through the supremum.
          congr 1
          funext xStar
          rw [concaveProgramAssociatedWith, sSup_range]
          simpa [adjointOfConvexBifunctionAsConcave] using
            EReal.real_add_iSup (c := (xStar ⬝ᵥ x : ℝ))
              (fun uStar : Fin m → ℝ => adjointOfConvexBifunction F xStar uStar)
    _ = iSup (fun p : (Fin n → ℝ) × (Fin m → ℝ) =>
          adjointOfConvexBifunction F p.1 p.2 + (((p.1 ⬝ᵥ x : ℝ) : EReal))) := by
          -- Package the iterated supremum over `(x*, u*)` into the product-space supremum.
          simp [iSup_prod', add_comm]
    _ = adjointOfConcaveBifunction (adjointOfConvexBifunctionAsConcave F) 0 x := by
          exact hAdjointSlice
    _ = biadjointOfConvexBifunction F 0 x := by
          rfl
    _ = convexBifunctionClosure F.1 0 x := by
          -- Replace the biadjoint by the graph closure from Theorem 6.30.11.
          simpa using congrFun (congrFun hBiadjoint 0) x
    _ = convexFunctionClosure (bifunctionGraphFunction F.1) (Fin.append 0 x) := by
          rfl
    _ = ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate (bifunctionGraphFunction F.1))
          (Fin.append 0 x) := by
          -- Finally rewrite the closure value back as the graph-function biconjugate.
          simpa using (congrFun hBiconj (Fin.append 0 x)).symm

/-- If the graph function attains `⊥`, then the Fenchel conjugate of
the negated dual perturbation collapses to the constant `⊥` function. -/
lemma dualValueConjugate_eq_bot_of_graph_eq_bot
    {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F})
    (hGraphBot : ∃ z : Fin (m + n) → ℝ, bifunctionGraphFunction F.1 z = (⊥ : EReal)) :
    ERealConvex.fenchelConjugate (fun xStar => -((concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F)) xStar)) =
      fun _ => (⊥ : EReal) := by
  funext x
  have hGraphConvex : ConvexFunction (bifunctionGraphFunction F.1) := by
    -- Convexity of the bifunction is exactly convexity of its graph function.
    simpa [ConvexBifunction] using F.2
  have hBiconj :
      ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate (bifunctionGraphFunction F.1)) =
        convexFunctionClosure (bifunctionGraphFunction F.1) := by
    -- The graph-function biconjugate is the canonical convex closure of the graph.
    simpa only using
      (ERealConvex.biconjugate_eq_convexFunctionClosure
        (n := m + n) (f := bifunctionGraphFunction F.1) hGraphConvex)
  have hClosureBot :
      convexFunctionClosure (bifunctionGraphFunction F.1) =
        (fun _ : Fin (m + n) → ℝ => (⊥ : EReal)) := by
    -- A single `⊥` point forces the Chapter 2 convex closure to collapse to constant `⊥`.
    simpa only using
      convexFunctionClosure_eq_bot_of_exists_bot
        (f := bifunctionGraphFunction F.1) hGraphBot
  calc
    ERealConvex.fenchelConjugate (fun xStar => -((concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F)) xStar)) x
      = ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate (bifunctionGraphFunction F.1))
          (Fin.append 0 x) := by
            -- First reduce the dual slice to the graph-function biconjugate at `(0, x)`.
            exact
              dualValueConjugate_eq_graphBiconjugate
                (F := F) (x := x)
    _ = convexFunctionClosure (bifunctionGraphFunction F.1) (Fin.append 0 x) := by
          -- Rewrite the biconjugate as the convex closure of the graph.
          simpa using congrFun hBiconj (Fin.append 0 x)
    _ = (⊥ : EReal) := by
          -- The closure-collapse lemma now forces the slice value to be `⊥`.
          simpa using congrFun hClosureBot (Fin.append 0 x)

/-- Once the graph function never attains `⊥`, closedness lets the
graph-function biconjugate collapse back to the original primal slice. -/
lemma dualValueConjugate_eq_primalSection
    {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F})
    (hClosed : ClosedConvexBifunction F.1)
    (hGraphNeBot : ∀ z : Fin (m + n) → ℝ, bifunctionGraphFunction F.1 z ≠ (⊥ : EReal)) :
    ERealConvex.fenchelConjugate (fun xStar => -((concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F)) xStar)) =
      (fun x => F.1 0 x) := by
  funext x
  have hGraphConvex : ConvexFunction (bifunctionGraphFunction F.1) := by
    simpa [ConvexBifunction] using F.2
  have hGraphBiconj :
      ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate (bifunctionGraphFunction F.1)) =
        convexFunctionClosure (bifunctionGraphFunction F.1) := by
    -- The graph-function biconjugate is the canonical convex closure of the graph.
    simpa only using
      (ERealConvex.biconjugate_eq_convexFunctionClosure
        (n := m + n) (f := bifunctionGraphFunction F.1) hGraphConvex)
  have hClosureFixed :
      convexBifunctionClosure F.1 = F.1 :=
    Bifunction.convexClosure_eq_self_of_closed_of_graph_ne_bot
      (F := F.1) hClosed hGraphNeBot
  -- Reduce first to the graph biconjugate, then use the closed non-`⊥` fixed-point theorem.
  calc
    ERealConvex.fenchelConjugate (fun xStar => -((concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F)) xStar)) x
      = ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate (bifunctionGraphFunction F.1))
          (Fin.append 0 x) := by
            exact
              dualValueConjugate_eq_graphBiconjugate
                (F := F) (x := x)
    _ = convexFunctionClosure (bifunctionGraphFunction F.1) (Fin.append 0 x) := by
          simpa using congrFun hGraphBiconj (Fin.append 0 x)
    _ = convexBifunctionClosure F.1 0 x := by
          rfl
    _ = F.1 0 x := by
          simpa using congrFun (congrFun hClosureFixed 0) x


/-- Once the closed primal-slice identity is known, Fenchel
biconjugation of the negated dual perturbation yields the closure formula. -/
lemma primalSectionConjugate_eq_negDualClosure
    {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F})
    (hPrimalSlice :
      ERealConvex.fenchelConjugate (fun xStar => -((concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F)) xStar)) =
        (fun x => F.1 0 x)) :
    ERealConvex.fenchelConjugate (fun x => F.1 0 x) =
      (fun xStar => -(concaveClosure ((concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F))) xStar)) := by
  -- Apply Fenchel biconjugation to the convex function `x* ↦ - sup F*(x*)`.
  have hconvNegDual :
      ConvexFunction (fun xStar => -((concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F)) xStar)) := by
    exact
      (perturbationFunction_concave_and_effectiveDomain_eq_bifunctionDomain
        (G := adjointOfConvexBifunctionAsConcave F)).1
  have hbiconj :
      ERealConvex.fenchelConjugate
        (ERealConvex.fenchelConjugate (fun xStar => -((concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F)) xStar))) =
          convexFunctionClosure (fun xStar => -((concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F)) xStar)) := by
    simpa only using
      (ERealConvex.biconjugate_eq_convexFunctionClosure
        (n := n) (f := fun xStar => -((concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F)) xStar))
        hconvNegDual)
  calc
    ERealConvex.fenchelConjugate (fun x => F.1 0 x)
      = ERealConvex.fenchelConjugate
          (ERealConvex.fenchelConjugate (fun xStar => -((concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F)) xStar))) := by
            rw [hPrimalSlice]
    _ = convexFunctionClosure (fun xStar => -((concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F)) xStar)) := hbiconj
    _ = (fun xStar => -(concaveClosure ((concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F))) xStar)) := by
          funext xStar
          simp [concaveClosure]
/-- For a convex bifunction `F : ℝ^m → ℝ^n`, the dual objective slice
`u* ↦ F*(0, u*)` is the concave conjugate of the concave function
`u ↦ - inf_{x ∈ ℝ^n} F(u, x)`, and its biconjugate is the negative of the closure of the convex
function `u ↦ inf_{x ∈ ℝ^n} F(u, x)`. If `F` is closed and proper, then the primal objective slice
`x ↦ F(0, x)` is the Fenchel conjugate of the convex function
`x* ↦ - sup_{u* ∈ ℝ^m} F*(x*, u*)`, and its Fenchel biconjugate is the negative of the closure of
`x* ↦ sup_{u* ∈ ℝ^m} F*(x*, u*)`. -/
theorem objectiveSection_conjugacies {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F}) :
    ERealConvex.concaveConjugate (fun u => -(convexProgramAssociatedWith F.1 u)) =
        (fun uStar => adjointOfConvexBifunction F 0 uStar) ∧
      ERealConvex.concaveConjugate (fun uStar => adjointOfConvexBifunction F 0 uStar) =
        (fun u => -(convexFunctionClosure (convexProgramAssociatedWith F.1) u)) ∧
      (ClosedConvexBifunction F.1 ∧ ProperConvexBifunction F.1 →
        ERealConvex.fenchelConjugate (fun xStar => -((concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F)) xStar)) =
            (fun x => F.1 0 x) ∧
          ERealConvex.fenchelConjugate (fun x => F.1 0 x) =
            (fun xStar => -(concaveClosure ((concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F))) xStar))) := by
    have hslice : ERealConvex.concaveConjugate (fun u => -(convexProgramAssociatedWith F.1 u)) =
        (fun uStar => adjointOfConvexBifunction F 0 uStar) := funext (concaveConjugate_neg_primalValue F)
    refine ⟨hslice, ?_, ?_⟩
    · rw [← hslice, ERealConvex.concaveBiconjugate_eq_closure (concave_neg_primalValue F)]
      exact concaveClosure_neg_primalValue F
    · rintro ⟨hc, hp⟩
      have hsection := dualValueConjugate_eq_primalSection F hc hp.2.1.1
      exact ⟨hsection, primalSectionConjugate_eq_negDualClosure F hsection⟩

/-- The dual optimal value at zero equals the closure of the primal infimum marginal
at zero for any convex bifunction. -/
theorem dualValueAtZero_eq_primalClosure {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F}) :
    concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F) 0 =
      convexFunctionClosure (convexProgramAssociatedWith F.1) 0 := by
  have h := congrFun (objectiveSection_conjugacies F).2.1 0
  rw [ERealConvex.concaveConjugate_zero] at h
  simpa only [neg_neg, concaveProgramAssociatedWith, adjointOfConvexBifunctionAsConcave,
    sSup_range] using congrArg (fun v : EReal => -v) h

/-- The Fenchel conjugate of the primal infimum marginal at `-uStar` equals
the negative adjoint objective at `uStar`. -/
theorem fenchelConjugate_primalValue_comp_neg_eq_negAdjoint {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F}) :
    (fun uStar => ERealConvex.fenchelConjugate (convexProgramAssociatedWith F.1) (-uStar)) =
      (fun uStar => -adjointOfConvexBifunction F 0 uStar) := by
  funext uStar
  simpa only [neg_neg, concaveConjugate_neg_primalValue F] using
    (congrFun (ERealConvex.neg_concaveConjugate_eq_fenchel_comp_neg
      (fun u => -(convexProgramAssociatedWith F.1 u))) uStar).symm

end Bifunction
