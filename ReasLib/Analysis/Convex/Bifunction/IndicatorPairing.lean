/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Pairings for linear graph indicators

The convex graph indicator takes the value zero on the graph of a
linear map and positive infinity off it. Its infimum adjoint is the
concave graph indicator of the dual map, with value negative
infinity off the dual graph.

The infimum pairing on the primal graph evaluates the dual
functional on the image of the primal vector. The supremum pairing
on the dual graph has the same value by the defining identity of
the algebraic adjoint.
-/

@[expose] public section

/-- The convex indicator bifunction of a
linear map `A : U →ₗ[ℝ] X` is `0` on the graph `x = A u` and `+∞` off the graph. -/
noncomputable def convexIndicatorBifunctionLinear
    {U X : Type*} [AddCommMonoid U] [Module ℝ U] [AddCommMonoid X] [Module ℝ X]
    (A : U →ₗ[ℝ] X) : U → X → EReal :=
  open scoped Classical in
  fun u x ↦ if x = A u then 0 else ⊤

/-- The concave indicator bifunction of a linear map `A : X →ₗ[ℝ] U` on primal spaces: it is `0`
on the graph `u = A x` and `-∞` off the graph. -/
noncomputable def concaveIndicatorBifunctionLinear
    {U X : Type*} [AddCommMonoid U] [Module ℝ U] [AddCommMonoid X] [Module ℝ X]
    (A : X →ₗ[ℝ] U) : X → U → EReal :=
  open scoped Classical in
  fun x u ↦ if u = A x then 0 else ⊥

/-- The concave indicator bifunction of a linear map on dual spaces: it is `0` on the graph
`u* = A* x*` and `-∞` off the graph. -/
noncomputable def concaveIndicatorBifunction
    {U X : Type*} [AddCommMonoid U] [Module ℝ U] [AddCommMonoid X] [Module ℝ X]
    (Astar : Module.Dual ℝ X →ₗ[ℝ] Module.Dual ℝ U) :
    Module.Dual ℝ X → Module.Dual ℝ U → EReal :=
  concaveIndicatorBifunctionLinear Astar

/-- The adjoint of a bifunction `F : U → X → EReal`, defined by
`F* x* u* = inf_{u,x} (⟨x, x*⟩ - ⟨u, u*⟩ + F u x)` (in `EReal`), where the bracket denotes the
canonical pairing between a module and its dual. -/
noncomputable def bifunctionAdjoint
    {U X : Type*} [AddCommMonoid U] [Module ℝ U] [AddCommMonoid X] [Module ℝ X]
    (F : U → X → EReal) :
    Module.Dual ℝ X → Module.Dual ℝ U → EReal :=
  fun xStar uStar ↦
    ⨅ (u : U) (x : X),
      ((xStar x : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) + F u x

/-- The bracket `⟨F u, x*⟩` interpreted (for a bifunction
`F : U → X → EReal`) as `inf_x (⟨x, x*⟩ + F u x)` in `EReal`. -/
noncomputable def bifunctionLeftPairing
    {U X : Type*} [AddCommMonoid U] [Module ℝ U] [AddCommMonoid X] [Module ℝ X]
    (F : U → X → EReal) (u : U) (xStar : Module.Dual ℝ X) : EReal :=
  ⨅ x : X, ((xStar x : ℝ) : EReal) + F u x

/-- The bracket `⟨u, G x*⟩` interpreted (for a bifunction on duals
`G : X* → U* → EReal`) as `sup_{u*} (⟨u, u*⟩ + G x* u*)` in `EReal`. -/
noncomputable def bifunctionRightPairing
    {U X : Type*} [AddCommMonoid U] [Module ℝ U] [AddCommMonoid X] [Module ℝ X]
    (G : Module.Dual ℝ X → Module.Dual ℝ U → EReal) (xStar : Module.Dual ℝ X) (u : U) : EReal :=
  ⨆ uStar : Module.Dual ℝ U, ((uStar u : ℝ) : EReal) + G xStar uStar

variable {U X : Type*} [AddCommMonoid U] [Module ℝ U] [AddCommMonoid X] [Module ℝ X]

/-- The left pairing against the convex indicator bifunction
collapses to evaluation at the graph point `A u`. -/
theorem Bifunction.GraphIndicator.leftPairing_convexIndicator
    (A : U →ₗ[ℝ] X)
    (u : U) (xStar : Module.Dual ℝ X) :
    bifunctionLeftPairing (convexIndicatorBifunctionLinear A) u xStar = (xStar (A u) : EReal) := by
  apply le_antisymm
  · -- The graph point `x = A u` gives the matching upper bound.
    refine le_trans (iInf_le _ (A u)) ?_
    simp [convexIndicatorBifunctionLinear]
  · -- Off the graph the indicator is `+∞`, so every other term is above the graph value.
    rw [bifunctionLeftPairing]
    refine le_iInf ?_
    intro x
    by_cases hx : x = A u
    · rw [convexIndicatorBifunctionLinear, ite_eq_left hx]
      simp [hx]
    · have htop : ((xStar x : ℝ) : EReal) + convexIndicatorBifunctionLinear A u x = ⊤ := by
        rw [convexIndicatorBifunctionLinear, ite_eq_right hx]
        exact EReal.add_top_of_ne_bot (EReal.coe_ne_bot (xStar x))
      rw [htop]
      simp

/-- On the dual graph `u* = A* x*`, the adjoint value is `0`. -/
theorem Bifunction.GraphIndicator.adjoint_eq_zero_of_eq
    (A : U →ₗ[ℝ] X)
    (xStar : Module.Dual ℝ X) (uStar : Module.Dual ℝ U)
    (hEq : uStar = A.dualMap xStar) :
    bifunctionAdjoint (convexIndicatorBifunctionLinear A) xStar uStar = 0 := by
  subst hEq
  apply le_antisymm
  · -- Taking `u = 0` and `x = A 0` realizes the value `0`.
    refine le_trans (iInf_le _ (0 : U)) ?_
    refine le_trans (iInf_le _ (A 0)) ?_
    simp [convexIndicatorBifunctionLinear, LinearMap.dualMap_apply]
  · -- Every summand is either exactly `0` on the graph or `+∞` off the graph.
    rw [bifunctionAdjoint]
    refine le_iInf ?_
    intro u
    refine le_iInf ?_
    intro x
    by_cases hx : x = A u
    · rw [convexIndicatorBifunctionLinear, ite_eq_left hx]
      simp only [add_zero, hx, LinearMap.dualMap_apply]
      have hnonneg :
          (0 : EReal) ≤ (((xStar (A u) : ℝ) : EReal) - ((xStar (A u) : ℝ) : EReal)) := by
        rw [EReal.sub_self (EReal.coe_ne_top (xStar (A u))) (EReal.coe_ne_bot (xStar (A u)))]
      rw [sub_eq_add_neg] at hnonneg
      exact hnonneg
    · have hfinite :
          (((xStar x : ℝ) : EReal) + (-(((A.dualMap xStar) u : ℝ) : EReal))) ≠ ⊥ := by
        simp
      have htop :
          ((xStar x : ℝ) : EReal) + (-(((A.dualMap xStar) u : ℝ) : EReal)) +
            convexIndicatorBifunctionLinear A u x = ⊤ := by
        rw [convexIndicatorBifunctionLinear, ite_eq_right hx]
        exact EReal.add_top_of_ne_bot hfinite
      rw [htop]
      simp

/-- Off the dual graph `u* ≠ A* x*`, the adjoint value is
`-∞`. -/
theorem Bifunction.GraphIndicator.adjoint_eq_bot_of_ne
    (A : U →ₗ[ℝ] X)
    (xStar : Module.Dual ℝ X) (uStar : Module.Dual ℝ U)
    (hNe : uStar ≠ A.dualMap xStar) :
    bifunctionAdjoint (convexIndicatorBifunctionLinear A) xStar uStar = ⊥ := by
  rw [bifunctionAdjoint, iInf₂_eq_bot]
  intro b hb
  -- Choose a direction where `u*` and `A* x*` disagree.
  have hdiff : ∃ v : U, uStar v ≠ (A.dualMap xStar) v := by
    by_contra hdiff
    push Not at hdiff
    apply hNe
    exact LinearMap.ext fun v ↦ hdiff v
  rcases hdiff with ⟨v, hv⟩
  rcases EReal.lt_iff_exists_rat_btwn.mp hb with ⟨q, -, hqb⟩
  let c : ℝ := (A.dualMap xStar) v - uStar v
  let t : ℝ := (((q : ℝ) - 1) / c)
  have hc : c ≠ 0 := by
    intro hc0
    apply hv
    dsimp [c] at hc0 ⊢
    linarith
  -- Scale the disagreement direction so that the graph term becomes exactly `q - 1`.
  have hgraph :
      ((xStar (A (t • v)) : ℝ) : EReal) + (-((uStar (t • v) : ℝ) : EReal)) +
        convexIndicatorBifunctionLinear A (t • v) (A (t • v)) = (((q : ℝ) - 1 : ℝ) : EReal) := by
    have hscalar : t * c = (q : ℝ) - 1 := by
      dsimp [t]
      field_simp [hc]
    have hreal : xStar (A (t • v)) - uStar (t • v) = t * c := by
      dsimp [c]
      rw [show xStar (A (t • v)) = (A.dualMap xStar) (t • v) by rw [LinearMap.dualMap_apply]]
      simp [sub_eq_add_neg, t]
      ring
    calc
      ((xStar (A (t • v)) : ℝ) : EReal) + (-((uStar (t • v) : ℝ) : EReal)) +
          convexIndicatorBifunctionLinear A (t • v) (A (t • v))
          = ((xStar (A (t • v)) - uStar (t • v) : ℝ) : EReal) := by
              rw [convexIndicatorBifunctionLinear]
              simp [sub_eq_add_neg]
      _ = ((t * c : ℝ) : EReal) := by rw [hreal]
      _ = (((q : ℝ) - 1 : ℝ) : EReal) := by rw [hscalar]
  refine ⟨t • v, A (t • v), ?_⟩
  have hqminus : ((((q : ℝ) - 1 : ℝ) : EReal) < ((q : ℝ) : EReal)) := by
    exact_mod_cast (show (q : ℝ) - 1 < (q : ℝ) by linarith)
  have hgraph_lt_b : ((((q : ℝ) - 1 : ℝ) : EReal) < b) := lt_trans hqminus hqb
  calc
    ((xStar (A (t • v)) : ℝ) : EReal) + (-((uStar (t • v) : ℝ) : EReal)) +
        convexIndicatorBifunctionLinear A (t • v) (A (t • v)) = (((q : ℝ) - 1 : ℝ) : EReal) := hgraph
    _ < b := hgraph_lt_b

/-- The right pairing against the concave indicator bifunction
collapses to evaluation by `A* x*`. -/
theorem Bifunction.GraphIndicator.rightPairing_concaveIndicator
    (A : U →ₗ[ℝ] X)
    (u : U) (xStar : Module.Dual ℝ X) :
    bifunctionRightPairing (concaveIndicatorBifunction A.dualMap) xStar u =
      ((A.dualMap xStar) u : EReal) := by
  apply le_antisymm
  · -- Every term in the supremum is either the target value or `-∞`.
    rw [bifunctionRightPairing]
    refine iSup_le ?_
    intro uStar
    by_cases hEq : uStar = A.dualMap xStar
    · rw [concaveIndicatorBifunction, concaveIndicatorBifunctionLinear]
      simp [hEq]
    · rw [concaveIndicatorBifunction, concaveIndicatorBifunctionLinear]
      simp [hEq, EReal.add_bot]
  · -- The on-graph dual point realizes the required lower bound.
    rw [bifunctionRightPairing]
    refine le_iSup_of_le (A.dualMap xStar) ?_
    rw [concaveIndicatorBifunction, concaveIndicatorBifunctionLinear]
    simp

/-- Pairing `x*` with `A u` agrees with pairing `A* x*` with
`u`. -/
private lemma dualPairing_identity
    (A : U →ₗ[ℝ] X)
    (u : U) (xStar : Module.Dual ℝ X) :
    (xStar (A u) : EReal) = ((A.dualMap xStar) u : EReal) := by
  -- This is exactly the defining compatibility of `LinearMap.dualMap`.
  norm_num [LinearMap.dualMap_apply]

/-- The infimum adjoint of the graph indicator is the dual concave graph indicator,
and both graph pairings evaluate to the dual functional on the image. -/
theorem bifunctionAdjoint_convexIndicatorBifunction
    (A : U →ₗ[ℝ] X) :
    bifunctionAdjoint (convexIndicatorBifunctionLinear A) = concaveIndicatorBifunction A.dualMap ∧
      (∀ (u : U) (xStar : Module.Dual ℝ X),
        bifunctionLeftPairing (convexIndicatorBifunctionLinear A) u xStar = (xStar (A u) : EReal) ∧
          (xStar (A u) : EReal) = ((A.dualMap xStar) u : EReal) ∧
          ((A.dualMap xStar) u : EReal) =
            bifunctionRightPairing (bifunctionAdjoint (convexIndicatorBifunctionLinear A)) xStar u) :=
  by
    -- First identify the adjoint pointwise as the concave indicator of the dual map.
    have hadj :
        bifunctionAdjoint (convexIndicatorBifunctionLinear A) = concaveIndicatorBifunction A.dualMap := by
      funext xStar uStar
      by_cases hEq : uStar = A.dualMap xStar
      · rw [concaveIndicatorBifunction, concaveIndicatorBifunctionLinear]
        simp [hEq, Bifunction.GraphIndicator.adjoint_eq_zero_of_eq]
      · rw [concaveIndicatorBifunction, concaveIndicatorBifunctionLinear]
        simp [hEq, Bifunction.GraphIndicator.adjoint_eq_bot_of_ne]
    constructor
    · exact hadj
    · intro u xStar
      constructor
      · exact Bifunction.GraphIndicator.leftPairing_convexIndicator A u xStar
      constructor
      · -- This is the middle pairing identity `⟨A u, x*⟩ = ⟨u, A* x*⟩`.
        exact dualPairing_identity A u xStar
      · -- Rewrite the right pairing using the identified adjoint.
        rw [hadj]
        exact (Bifunction.GraphIndicator.rightPairing_concaveIndicator A u xStar).symm
