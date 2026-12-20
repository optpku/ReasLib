/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Composition
public import ReasLib.Analysis.Convex.Bifunction.Composition.Fenchel
public import ReasLib.Analysis.Convex.Bifunction.Orientation
import ReasLib.Analysis.Convex.ExtendedIndicator
import ReasLib.Analysis.Convex.ProperFunctionOn.Jensen
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Failure of Jensen convexity under infimal composition

The indicator of the open positive half-space and the first-coordinate functional
are jointly proper convex bifunctions. Their infimal composition is negative
infinity at positive parameters, where the intermediate coordinate is unbounded
below, and positive infinity at nonpositive parameters.

The composition has a convex real-height epigraph. At the midpoint of the
parameters `1` and `-1`, its value is positive infinity, while the extended-real
average of the endpoint values is negative infinity. This violates the two-point
Jensen inequality.

The indicator's primal middle marginal at the negative coordinate functional is
identically negative infinity. The first-coordinate kernel's dual middle marginal
at the coordinate functional is identically positive infinity. These give failures
of proper convexity and proper concavity, respectively, for the middle marginals.
-/

@[expose] public section

namespace Bifunction.Composition.Counterexample

/-- The bifunction that is zero when the first parameter coordinate is positive and
positive infinity otherwise, independently of the decision variable. -/
noncomputable def positiveIndicator
    (u : Fin 1 → ℝ) (_x : Fin 1 → ℝ) : EReal :=
  if 0 < u 0 then 0 else ⊤

/-- The real first coordinate of the parameter, viewed as an extended-real bifunction
independent of the decision variable. -/
noncomputable def firstCoordinate
    (x : Fin 1 → ℝ) (_y : Fin 1 → ℝ) : EReal :=
  ((x 0 : ℝ) : EReal)

private def positiveGraphDomain : Set (Fin 2 → ℝ) :=
  {z | 0 < z (Fin.castAdd 1 0)}

private lemma positiveIndicator_proper :
    (∀ u x, positiveIndicator u x ≠ ⊥) ∧
      ∃ u x, positiveIndicator u x ≠ ⊤ := by
  constructor
  · -- The half-space indicator only takes the values `0` and `⊤`, so `⊥` never appears.
    intro u x
    by_cases hu : 0 < u 0 <;>
      simp [positiveIndicator, hu]
  · -- Any point with positive first coordinate gives a finite witness.
    refine ⟨1, 0, ?_⟩
    simp [positiveIndicator]

private lemma positiveIndicator_slices :
    ∀ u, IsERealConvex (positiveIndicator u) := by
  intro u
  by_cases hu : 0 < u 0
  · -- On the positive half-space the slice is constantly zero.
    have hconv0 :
        ConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) (fun _ => (0 : EReal)) :=
      (properConvexFunctionOn_const (n := 1) (c := (0 : ℝ))).1
    have hEq :
        positiveIndicator u = fun _ => (0 : EReal) := by
      funext x
      simp [positiveIndicator, hu]
    simpa [IsERealConvex, ConvexFunctionOn, ERealEpigraph, epigraph_univ_eq_realEpigraph, hEq] using
      hconv0
  · -- Outside that half-space the slice is constantly `⊤`.
    have hconvTop :
        ConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) (fun _ => (⊤ : EReal)) :=
      convexFunctionOn_const_top (C := (Set.univ : Set (Fin 1 → ℝ)))
    have hEq :
        positiveIndicator u = fun _ => (⊤ : EReal) := by
      funext x
      simp [positiveIndicator, hu]
    simpa [IsERealConvex, ConvexFunctionOn, ERealEpigraph, epigraph_univ_eq_realEpigraph, hEq] using
      hconvTop

private lemma positiveGraphDomain_convex :
    Convex ℝ positiveGraphDomain := by
  intro p hp q hq a b ha hb hab
  -- Convex combinations preserve strict positivity of the first coordinate.
  change 0 < (a • p + b • q) (Fin.castAdd 1 0)
  have hp0 : 0 < p (Fin.castAdd 1 0) := hp
  have hq0 : 0 < q (Fin.castAdd 1 0) := hq
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by
      linarith
    simpa [ha0, hb1, Pi.smul_apply, smul_eq_mul] using hq0
  · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hfirst : 0 < a * p (Fin.castAdd 1 0) := mul_pos haPos hp0
    have hsecond : 0 ≤ b * q (Fin.castAdd 1 0) := mul_nonneg hb (le_of_lt hq0)
    have hpos : 0 < a * p (Fin.castAdd 1 0) + b * q (Fin.castAdd 1 0) := by
      linarith
    simpa [Pi.smul_apply, smul_eq_mul] using hpos

private lemma positiveIndicator_graph_eq :
    bifunctionGraphFunction positiveIndicator =
      extendedIndicator positiveGraphDomain := by
  funext z
  by_cases hz : 0 < z (Fin.castAdd 1 0)
  · -- On the half-space, both descriptions return `0`.
    have hm : z ∈ positiveGraphDomain := hz
    rw [extendedIndicator_of_mem hm]
    change (if 0 < z (Fin.castAdd 1 0) then (0 : EReal) else ⊤) = _
    rw [ite_eq_left hz]
  · -- Off the half-space, both descriptions return `⊤`.
    have hm : z ∉ positiveGraphDomain := hz
    rw [extendedIndicator_of_not_mem hm]
    change (if 0 < z (Fin.castAdd 1 0) then (0 : EReal) else ⊤) = _
    rw [ite_eq_right hz]

private lemma positiveIndicator_properConvex :
    ProperConvexBifunction positiveIndicator := by
  have hproperOn :
      ProperConvexFunctionOn (Set.univ : Set (Fin 2 → ℝ))
        (extendedIndicator positiveGraphDomain) := by
    -- The graph is the indicator of a nonempty convex half-space.
    refine properConvexFunctionOn_extendedIndicator_of_convex_of_nonempty
      positiveGraphDomain_convex ?_
    refine ⟨1, ?_⟩
    norm_num [positiveGraphDomain]
  have hproperGraphIndicator :
      ERealFunction.ProperJensenConvex
        (extendedIndicator positiveGraphDomain) :=
    ERealFunction.properJensenConvex_of_properConvexFunctionOn_univ
      (f := extendedIndicator positiveGraphDomain) hproperOn
  have hproperGraph :
      ERealFunction.ProperJensenConvex
        (bifunctionGraphFunction positiveIndicator) := by
    simpa [positiveIndicator_graph_eq] using
      hproperGraphIndicator
  have hgraphProperOn :
      ProperConvexFunctionOn (Set.univ : Set (Fin 2 → ℝ))
        (bifunctionGraphFunction positiveIndicator) :=
    ERealFunction.properConvexFunctionOn_univ_of_properJensenConvex
      (f := bifunctionGraphFunction positiveIndicator)
      hproperGraph
  refine ⟨?_, hproperGraph⟩
  simpa [ConvexBifunction, ConvexFunction] using hgraphProperOn.1

/-- The positive-half-space indicator with its global properness and convex output slices. -/
noncomputable def positiveIndicatorBifunction :
    FiberwiseProperConvexBifunction 1 1 where
  toFun := positiveIndicator
  proper := by exact positiveIndicator_proper
  convex := by exact positiveIndicator_slices

/-- The bundled positive-half-space indicator is jointly proper convex. -/
lemma positiveIndicatorBifunction_properConvex :
    ProperConvexBifunction positiveIndicatorBifunction.toFun := by
  simpa [positiveIndicatorBifunction] using
    positiveIndicator_properConvex

private lemma firstCoordinate_proper :
    (∀ u x, firstCoordinate u x ≠ ⊥) ∧
      ∃ u x, firstCoordinate u x ≠ ⊤ := by
  constructor
  · -- Real-valued affine functions never take the value `⊥`.
    intro u x
    exact EReal.coe_ne_bot (u 0)
  · -- The origin gives a finite witness.
    refine ⟨0, 0, ?_⟩
    simp [firstCoordinate]

private lemma firstCoordinate_slices :
    ∀ x, IsERealConvex (firstCoordinate x) := by
  intro x
  -- Each slice is the constant function with value `x₁`.
  have hconv :
      ConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) (fun _ => ((x 0 : ℝ) : EReal)) :=
    (properConvexFunctionOn_const (n := 1) (c := x 0)).1
  change Convex ℝ (realEpigraph (fun _ : Fin 1 → ℝ => (x 0 : EReal)))
  simpa [ConvexFunctionOn, ERealEpigraph, epigraph_univ_eq_realEpigraph] using hconv

private lemma firstCoordinate_graph_properJensen :
    ERealFunction.ProperJensenConvex
      (bifunctionGraphFunction firstCoordinate) := by
  constructor
  · constructor
    · -- The graph function is real-valued, so `⊥` never appears.
      intro z
      exact EReal.coe_ne_bot (z (Fin.castAdd 1 0))
    · -- The origin witnesses finiteness.
      refine ⟨0, ?_⟩
      simp [bifunctionGraphFunction, firstCoordinate]
  · -- The first-coordinate functional is affine, so the Jensen inequality holds with equality.
    intro z w a b ha hb hab
    change (((a • z + b • w) (Fin.castAdd 1 0) : ℝ) : EReal) ≤
      ((a : EReal) * ((z (Fin.castAdd 1 0) : ℝ) : EReal) +
        (b : EReal) * ((w (Fin.castAdd 1 0) : ℝ) : EReal))
    simp [Pi.smul_apply]

private lemma firstCoordinate_properConvex :
    ProperConvexBifunction firstCoordinate := by
  have hgraphProperOn :
      ProperConvexFunctionOn (Set.univ : Set (Fin 2 → ℝ))
        (bifunctionGraphFunction firstCoordinate) :=
    ERealFunction.properConvexFunctionOn_univ_of_properJensenConvex
      (f := bifunctionGraphFunction firstCoordinate)
      firstCoordinate_graph_properJensen
  refine ⟨?_, firstCoordinate_graph_properJensen⟩
  simpa [ConvexBifunction, ConvexFunction] using hgraphProperOn.1

/-- The first-coordinate bifunction with its global properness and constant, convex output slices. -/
noncomputable def firstCoordinateBifunction :
    FiberwiseProperConvexBifunction 1 1 where
  toFun := firstCoordinate
  proper := by exact firstCoordinate_proper
  convex := by exact firstCoordinate_slices

/-- The bundled first-coordinate bifunction is jointly proper convex. -/
lemma firstCoordinateBifunction_properConvex :
    ProperConvexBifunction firstCoordinateBifunction.toFun := by
  simpa [firstCoordinateBifunction] using
    firstCoordinate_properConvex

private def negOneVec : Fin 1 → ℝ := fun _ => (-1 : ℝ)

private lemma midpoint_eq_zero :
    ((1 / 2 : ℝ) • (1 : Fin 1 → ℝ) +
        (1 / 2 : ℝ) • negOneVec) =
      (0 : Fin 1 → ℝ) := by
  -- Check the unique coordinate directly.
  funext i
  fin_cases i
  norm_num [negOneVec]

private lemma zero_not_pos :
    ¬ 0 < (0 : Fin 1 → ℝ) 0 := by
  norm_num

private lemma negOneVec_not_pos :
    ¬ 0 < negOneVec 0 := by
  norm_num [negOneVec]

/-- The infimal composition is negative infinity for every output at a positive parameter: the
intermediate first coordinate is unrestricted and can be arbitrarily negative. -/
lemma compose_eq_bot_of_pos
    (u y : Fin 1 → ℝ) (hu : 0 < u 0) :
    bifunctionCompose firstCoordinateBifunction
        positiveIndicatorBifunction u y = ⊥ := by
  -- Rewrite the infimum and drive the linear second summand to `-∞` along the free `x`-direction.
  rw [bifunctionCompose, iInf_eq_bot]
  intro b hb
  rcases EReal.lt_iff_exists_rat_btwn.mp hb with ⟨q, -, hq⟩
  refine ⟨fun _ => (q - 1 : ℚ), ?_⟩
  have hlt : ((((q - 1 : ℚ) : ℝ) : EReal) < (b : EReal)) := by
    have hq' : ((((q - 1 : ℚ) : ℝ) : EReal) < (((q : ℚ) : ℝ) : EReal)) := by
      exact_mod_cast (show (q - 1 : ℚ) < q by linarith)
    exact lt_trans hq' hq
  simpa [positiveIndicatorBifunction,
    firstCoordinateBifunction,
    positiveIndicator,
    firstCoordinate, hu] using hlt

/-- For nonpositive parameter first coordinate, every intermediate summand is positive
infinity, so the infimal composition is positive infinity for every output. -/
lemma compose_eq_top_of_not_pos
    (u y : Fin 1 → ℝ) (hu : ¬ 0 < u 0) :
    bifunctionCompose firstCoordinateBifunction
        positiveIndicatorBifunction u y = ⊤ := by
  -- Every summand has its first factor equal to `⊤`, so the infimum cannot drop below `⊤`.
  have hlower :
      (⊤ : EReal) ≤
        ⨅ x : Fin 1 → ℝ,
          positiveIndicatorBifunction.toFun u x +
            firstCoordinateBifunction.toFun x y := by
    refine le_iInf ?_
    intro x
    simp [positiveIndicatorBifunction,
      firstCoordinateBifunction,
      positiveIndicator,
      firstCoordinate, hu]
  rw [bifunctionCompose]
  exact le_antisymm le_top hlower

/-- The infimal composition of the positive-half-space indicator and the first-coordinate
bifunction fails the two-point Jensen inequality on the whole product space. -/
lemma compose_not_jensenConvex :
    ¬ ERealFunction.IsJensenConvexOn Set.univ
      (Function.uncurry (bifunctionCompose firstCoordinateBifunction positiveIndicatorBifunction)) := by
  intro hConv
  have hIneq :=
    hConv (x := ((1 : Fin 1 → ℝ), 0)) (y := (negOneVec, 0))
      (Set.mem_univ _) (Set.mem_univ _) (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (Set.mem_univ _)
  have hmidpoint :
      (1 / 2 : ℝ) • ((1 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) +
          (1 / 2 : ℝ) • (negOneVec, (0 : Fin 1 → ℝ)) =
        (0, 0) := by
    change ((1 / 2 : ℝ) • (1 : Fin 1 → ℝ) + (1 / 2 : ℝ) • negOneVec,
      (1 / 2 : ℝ) • (0 : Fin 1 → ℝ) + (1 / 2 : ℝ) • (0 : Fin 1 → ℝ)) = (0, 0)
    rw [midpoint_eq_zero]
    simp
  rw [hmidpoint] at hIneq
  simp only [Function.uncurry] at hIneq
  have hmid :
      bifunctionCompose firstCoordinateBifunction
          positiveIndicatorBifunction
          (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) = ⊤ :=
    compose_eq_top_of_not_pos
      (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ)
      zero_not_pos
  have hone :
      bifunctionCompose firstCoordinateBifunction
          positiveIndicatorBifunction
          (1 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) = ⊥ :=
    compose_eq_bot_of_pos
      (1 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) (by
        norm_num)
  have hneg :
      bifunctionCompose firstCoordinateBifunction
          positiveIndicatorBifunction
          negOneVec (0 : Fin 1 → ℝ) = ⊤ :=
    compose_eq_top_of_not_pos
      negOneVec (0 : Fin 1 → ℝ)
      negOneVec_not_pos
  rw [hmid, hone, hneg] at hIneq
  rw [EReal.mul_bot_of_pos (by norm_num), EReal.mul_top_of_pos (by norm_num)] at hIneq
  simp at hIneq

/-- The bundled positive-half-space indicator has kernel `positiveIndicator`. -/
@[simp] theorem positiveIndicatorBifunction_toFun :
    positiveIndicatorBifunction.toFun = positiveIndicator :=
  rfl

/-- The bundled first-coordinate bifunction has kernel `firstCoordinate`. -/
@[simp] theorem firstCoordinateBifunction_toFun :
    firstCoordinateBifunction.toFun = firstCoordinate :=
  rfl

/-- Evaluate the half-space indicator by testing whether the first parameter coordinate is positive. -/
@[simp] theorem positiveIndicator_apply (u x : Fin 1 → ℝ) :
    positiveIndicator u x = if 0 < u 0 then 0 else ⊤ :=
  rfl

/-- Evaluate the first-coordinate kernel as a real value in the extended reals. -/
@[simp] theorem firstCoordinate_apply (x y : Fin 1 → ℝ) :
    firstCoordinate x y = (x 0 : EReal) :=
  rfl

/-- The infimal composition of the positive-half-space indicator and the first-coordinate
kernel has a convex real-height epigraph. -/
lemma compose_convexBifunction :
    ConvexBifunction
      (bifunctionCompose firstCoordinateBifunction
        positiveIndicatorBifunction) := by
  exact
    Bifunction.convexBifunction_compose
      positiveIndicatorBifunction
      firstCoordinateBifunction
      positiveIndicatorBifunction_properConvex
      firstCoordinateBifunction_properConvex

/-- The composition of the two one-dimensional factors has a convex real-height epigraph and
fails the global Jensen inequality at the midpoint of opposite first coordinates. -/
lemma compose_convexBifunction_and_not_jensenConvex :
    ConvexBifunction
        (bifunctionCompose firstCoordinateBifunction
          positiveIndicatorBifunction) ∧
      ¬ ERealFunction.IsJensenConvexOn Set.univ
        (Function.uncurry (bifunctionCompose firstCoordinateBifunction positiveIndicatorBifunction)) := by
  exact ⟨compose_convexBifunction, compose_not_jensenConvex⟩

/-- Graph convexity of infimal composition does not imply the global Jensen inequality, even
when both factor graphs are proper convex. -/
lemma not_forall_jensenConvex_compose :
    ¬ ∀ {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
        (G : FiberwiseProperConvexBifunction n p),
      ProperConvexBifunction F.toFun →
      ProperConvexBifunction G.toFun →
      ConvexBifunction (bifunctionCompose G F) →
      ERealFunction.IsJensenConvexOn Set.univ (Function.uncurry (bifunctionCompose G F)) := by
  intro hBridge
  exact compose_not_jensenConvex
    (hBridge positiveIndicatorBifunction firstCoordinateBifunction
      positiveIndicatorBifunction_properConvex firstCoordinateBifunction_properConvex
      compose_convexBifunction)

/-- The linear functional taking the negative of the first coordinate. -/
def negFirstCoordinateDual :
    Module.Dual ℝ (Fin 1 → ℝ) :=
  -(LinearMap.proj (R := ℝ) (0 : Fin 1))

/-- At the negative first-coordinate slope, the primal middle marginal of the
positive-half-space indicator is identically negative infinity. -/
lemma primalMiddle_eq_bot
    (x : Fin 1 → ℝ) :
    Bifunction.primalMiddle
        positiveIndicatorBifunction
        negFirstCoordinateDual x =
      ⊥ := by
  rw [Bifunction.primalMiddle, bifunctionLeftPairing, iInf_eq_bot]
  intro b hb
  rcases EReal.lt_iff_exists_rat_btwn.mp hb with ⟨q, -, hq⟩
  let u : Fin 1 → ℝ := fun _ => |(q : ℝ)| + 1
  have hu_pos : 0 < u 0 := by
    have habs : 0 ≤ |(q : ℝ)| := abs_nonneg (q : ℝ)
    dsimp [u]
    linarith
  have hq' : ((((q : ℚ) : ℝ) : EReal) < b) := by
    simpa using hq
  have hnegAbsLe : -|(q : ℝ)| ≤ (q : ℝ) := by
    exact neg_abs_le (q : ℝ)
  have hltReal : -( |(q : ℝ)| + 1) < (q : ℝ) := by
    linarith
  refine ⟨u, ?_⟩
  have hltEReal : (((-( |(q : ℝ)| + 1) : ℝ)) : EReal) < b := by
    exact lt_trans (by exact_mod_cast hltReal) hq'
  simpa [u, negFirstCoordinateDual,
    positiveIndicatorBifunction,
    positiveIndicator, hu_pos] using hltEReal

/-- The primal middle marginal at the negative first-coordinate slope fails proper convexity
because it is identically negative infinity. -/
lemma not_properConvex_primalMiddle :
    ¬ ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ))
      (Bifunction.primalMiddle
        positiveIndicatorBifunction
        negFirstCoordinateDual) := by
  intro hProper
  exact hProper.2.2 0 (Set.mem_univ _) (primalMiddle_eq_bot 0)

/-- Joint proper convexity of a factor does not guarantee proper convexity of its primal
middle marginal at every slope. -/
lemma not_forall_properConvex_primalMiddle :
    ¬ ∀ {m n : Nat} (F : FiberwiseProperConvexBifunction m n),
        ProperConvexBifunction F.toFun →
        ∀ uStar : Module.Dual ℝ (Fin m → ℝ),
          ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
            (Bifunction.primalMiddle F uStar) := by
  intro hPackage
  have hProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ))
        (Bifunction.primalMiddle
          positiveIndicatorBifunction
          negFirstCoordinateDual) :=
    hPackage positiveIndicatorBifunction
      positiveIndicatorBifunction_properConvex
      negFirstCoordinateDual
  exact
    not_properConvex_primalMiddle
      hProper

/-- The linear functional evaluating the first coordinate. -/
def firstCoordinateDual :
    Module.Dual ℝ (Fin 1 → ℝ) :=
  LinearMap.proj (R := ℝ) (0 : Fin 1)

/-- At the first-coordinate slope, the dual middle marginal of the first-coordinate kernel
is identically positive infinity. -/
lemma dualMiddle_eq_top
    (x : Fin 1 → ℝ) :
    Bifunction.dualMiddle
        firstCoordinateBifunction
        firstCoordinateDual x =
      ⊤ := by
  rw [Bifunction.dualMiddle, iSup_eq_top]
  intro b hb
  rcases EReal.lt_iff_exists_rat_btwn.mp hb with ⟨q, hq, -⟩
  let y : Fin 1 → ℝ := fun _ => x 0 + q + 1
  refine ⟨y, ?_⟩
  have hltReal : (q : ℝ) < y 0 - x 0 := by
    dsimp [y]
    linarith
  have hltEReal : (((q : ℚ) : ℝ) : EReal) <
      (((firstCoordinateDual y : ℝ)) : EReal) +
        (-firstCoordinateBifunction.toFun x y) := by
    simpa [y, firstCoordinateDual,
      firstCoordinateBifunction,
      firstCoordinate, sub_eq_add_neg] using
      (by exact_mod_cast hltReal :
        (((q : ℚ) : ℝ) : EReal) < (((y 0 - x 0 : ℝ)) : EReal))
  exact lt_trans hq hltEReal

/-- The dual middle marginal at the first-coordinate slope fails proper concavity because
its negative is identically negative infinity. -/
lemma not_properConcave_dualMiddle :
    ¬ ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ))
      (fun x => -Bifunction.dualMiddle firstCoordinateBifunction firstCoordinateDual x) := by
  intro hProper
  exact hProper.2.2 0 (Set.mem_univ _) (by simp [dualMiddle_eq_top])

/-- Joint proper convexity of a factor does not guarantee proper concavity of its dual
middle marginal at every slope. -/
lemma not_forall_properConcave_dualMiddle :
    ¬ ∀ {n p : Nat} (G : FiberwiseProperConvexBifunction n p),
        ProperConvexBifunction G.toFun →
        ∀ yStar : Module.Dual ℝ (Fin p → ℝ),
          ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
            (fun x => -Bifunction.dualMiddle G yStar x) := by
  intro hPackage
  have hProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ))
        (fun x => -Bifunction.dualMiddle firstCoordinateBifunction firstCoordinateDual x) :=
    hPackage firstCoordinateBifunction
      firstCoordinateBifunction_properConvex
      firstCoordinateDual
  exact
    not_properConcave_dualMiddle
      hProper

end Bifunction.Composition.Counterexample
