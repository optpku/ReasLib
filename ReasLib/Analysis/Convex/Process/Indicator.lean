/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Process
public import ReasLib.Analysis.Convex.ExtendedIndicator.Negative
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.Convex.Bifunction.Sections
public import ReasLib.Analysis.Convex.Bifunction.Domain
public import ReasLib.Topology.Semicontinuity.EReal
import ReasLib.Analysis.Convex.Function.LinearPreimage
import ReasLib.LinearAlgebra.FinAppend

/-!
# Indicator bifunctions of convex processes

Taking the extended-real indicator of each fiber gives a bifunction
whose uncurried form is the indicator of the graph. For a convex process
this bifunction is jointly convex and proper, and its projected effective
domain is the process domain. Its real epigraph is closed exactly when
the process is closed. The negative indicator uses negative infinity
outside each fiber.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 39.
-/

@[expose] public section

/-- The indicator bifunction of a set-valued map is the extended indicator of each fiber. -/
noncomputable def indicatorBifunctionSetValued {U X : Type*} (A : U → Set X) : U → X → EReal :=
  fun u x => extendedIndicator (A u) x

/-- The indicator bifunction at an input is the extended indicator of the corresponding fiber. -/
@[simp] theorem indicatorBifunctionSetValued_apply {U X : Type*} (A : U → Set X)
    (u : U) (x : X) : indicatorBifunctionSetValued A u x = extendedIndicator (A u) x := rfl

namespace SetValuedOperator

/-- Evaluating the fiberwise indicator at a pair gives the extended indicator of the graph. -/
theorem indicatorBifunction_apply_eq_graphIndicator {U X : Type*} (A : U → Set X)
    (p : U × X) :
    indicatorBifunctionSetValued A p.1 p.2 = extendedIndicator (graph A) p := rfl

/-- The domain of the fiberwise indicator is the set of inputs with nonempty fibers. -/
theorem bifunctionDomain_indicatorBifunction {U X : Type*} (A : U → Set X) :
    ERealFunction.bifunctionDomain (indicatorBifunctionSetValued A) = dom A := by
  ext u
  change (effective_domain (extendedIndicator (A u))).Nonempty ↔ (A u).Nonempty
  rw [effective_domain_extendedIndicator]

end SetValuedOperator

namespace ConvexProcess

/-- The indicator bifunction of a convex process is zero on each fiber and positive
infinity outside the fiber. -/
noncomputable def indicatorBifunction {m n : ℕ} (A : ConvexProcess m n) :
    (Fin m → ℝ) → (Fin n → ℝ) → EReal :=
  indicatorBifunctionSetValued A.toSetValued

/-- The negative indicator bifunction is zero on each fiber and negative infinity
outside the fiber. -/
noncomputable def negIndicatorBifunction {m n : ℕ} (A : ConvexProcess m n) :
    (Fin m → ℝ) → (Fin n → ℝ) → EReal :=
  fun u x => negIndicatorEReal (A.toSetValued u) x

/-- The uncurried indicator bifunction of a convex process is proper: it avoids bottom
and vanishes at the origin. -/
theorem indicatorBifunction_isProper {m n : ℕ} (A : ConvexProcess m n) :
    IsProperExtendedRealFunction
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) => A.indicatorBifunction p.1 p.2) := by
  refine ⟨?_, ?_⟩
  · intro p
    change extendedIndicator (A.toSetValued p.1) p.2 ≠ ⊥
    by_cases hp : p.2 ∈ A.toSetValued p.1
    · simp [extendedIndicator_of_mem hp]
    · simp [extendedIndicator_of_not_mem hp]
  · refine ⟨(0, 0), ?_⟩
    change extendedIndicator (A.toSetValued 0) 0 < ⊤
    simp [extendedIndicator_of_mem A.zero_mem]

/-- The indicator bifunction of a convex process is jointly convex and proper. Its
projected effective domain is the process domain, and its real epigraph is closed
exactly when the process is closed. -/
theorem indicatorBifunction_spec {m n : ℕ} (A : ConvexProcess m n) :
    Convex ℝ (realEpigraph
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) => A.indicatorBifunction p.1 p.2)) ∧
    IsProperExtendedRealFunction
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) => A.indicatorBifunction p.1 p.2) ∧
    ERealFunction.bifunctionDomain A.indicatorBifunction = A.dom ∧
    (_root_.IsClosed (realEpigraph
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) => A.indicatorBifunction p.1 p.2)) ↔ A.IsClosed) := by
  have hgraph : (fun p : (Fin m → ℝ) × (Fin n → ℝ) => A.indicatorBifunction p.1 p.2) =
      extendedIndicator (SetValuedOperator.graph A.toSetValued) :=
    funext (SetValuedOperator.indicatorBifunction_apply_eq_graphIndicator A.toSetValued)
  refine ⟨?_, indicatorBifunction_isProper A,
    SetValuedOperator.bifunctionDomain_indicatorBifunction A.toSetValued, ?_⟩
  · rw [hgraph, extendedIndicator_convex_real_epigraph_iff_convex, ← A.coe_graphCone]
    exact A.graphCone.convex
  · rw [hgraph]
    exact (extendedIndicator_isClosed_real_epigraph_iff_isClosed
      (SetValuedOperator.graph A.toSetValued)).trans (A.isClosed_graph_iff)

/-- A process indicator avoids negative infinity everywhere and is finite at some input-output pair. -/
private theorem indicatorProperFields {m n : ℕ}
    (A : ConvexProcess m n) :
    (∀ u x, ConvexProcess.indicatorBifunction A u x ≠ ⊥) ∧
      ∃ u x, ConvexProcess.indicatorBifunction A u x ≠ ⊤ := by
  -- Step 1: unpack the already established properness of the uncurried product indicator.
  obtain ⟨hbot, ⟨p, hp⟩⟩ := (isProperExtendedRealFunction_iff _).mp A.indicatorBifunction_isProper
  exact ⟨fun u x => hbot (u, x), p.1, p.2, mem_effective_domain_iff_ne_top.mp hp⟩

/-- At each fixed parameter, the process indicator is convex in the image variable. -/
lemma indicatorBifunction_slice_convex {m n : ℕ}
    (A : ConvexProcess m n) :
    ∀ u, IsERealConvex (ConvexProcess.indicatorBifunction A u) := by
  intro u
  change IsERealConvex (extendedIndicator (A.toSetValued u))
  simpa only [IsERealConvex, ERealEpigraph, realEpigraph] using
    (extendedIndicator_convex_real_epigraph_iff_convex (A.toSetValued u)).2
      (A.fiber_dom_range_inverse_spec.1 u)

/-- The effective parameter domain of a process indicator is the domain of the process. -/
lemma bifunctionDom_indicator_eq_dom {m n : ℕ} (A : ConvexProcess m n) :
    bifunctionDom (ConvexProcess.indicatorBifunction A) = A.dom := by
  calc
    bifunctionDom A.indicatorBifunction = ERealFunction.bifunctionDomain A.indicatorBifunction :=
      Set.ext fun _ => ERealFunction.mem_bifunctionDomain.symm
    _ = A.dom := A.indicatorBifunction_spec.2.2.1

/-- The indicator of a convex process is globally proper and convex in each image slice. -/
noncomputable abbrev indicatorFiberwiseProperConvex {m n : ℕ}
    (A : ConvexProcess m n) : FiberwiseProperConvexBifunction m n :=
  ⟨ConvexProcess.indicatorBifunction A,
    (by exact indicatorProperFields A),
    indicatorBifunction_slice_convex A⟩

/-- The indicator bifunction of a convex process is jointly convex in its parameter and image
variables. -/
lemma indicatorBifunction_convex {m n : ℕ}
    (A : ConvexProcess m n) :
    ConvexBifunction (ConvexProcess.indicatorBifunction A) := by
  unfold ConvexBifunction ConvexFunction ConvexFunctionOn
  rw [epigraph_univ_eq_realEpigraph]
  exact is_convex_function_precompose_linearMap (Fin.appendLinearEquiv m n).symm.toLinearMap
    (g := fun p => A.indicatorBifunction p.1 p.2)
    A.indicatorBifunction_spec.1

/-- Lower semicontinuity of the indicator on the product space implies closedness of the process. -/
lemma isClosed_of_indicatorBifunction_lowerSemicontinuous {m n : ℕ}
    (A : ConvexProcess m n)
    (hA :
      LowerSemicontinuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) => A.indicatorBifunction p.1 p.2)) :
    A.IsClosed := by
  exact (A.indicatorBifunction_spec.2.2.2).1 hA.isClosed_real_epigraph

end ConvexProcess
