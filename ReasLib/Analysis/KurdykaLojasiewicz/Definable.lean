/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.ModelTheory.FixedRealPower
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct.Curves
public import ReasLib.Analysis.KurdykaLojasiewicz.Power
public import ReasLib.Analysis.SpecialFunctions.MonomialChart
public import Mathlib.ModelTheory.Complexity
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Order.Filter.EventuallyConst
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Power Kurdyka–Łojasiewicz inequalities for definable objectives

In the fixed-real-power language, an extended-real objective with definable
finite graph in a Euclidean chart admits a power desingularizer under unary
stabilization, regularity and power decay assumptions. The proof selects
points and nearly minimal Fréchet subgradients on positive value levels.
The decay of the ratio of the level gap to the selected subgradient norm
gives a power lower bound on the slope, which passes to limiting
subgradients. Positive monomial asymptotics furnish the required unary
power decay.
-/

public section

open scoped BigOperators Topology

namespace FixedRealPower

open FirstOrder

open scoped RealInnerProductSpace in
/-- The Fréchet support test at a finite value is invariant under a
linear isometry chart and only compares against other finite graph points. -/
private lemma chartFrechet_iff {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (chart : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] E) (F : E → WithTop ℝ)
    (x v : ι → ℝ) (a : ℝ) (ha : F (chart (WithLp.toLp 2 x)) = (a : WithTop ℝ)) :
    chart (WithLp.toLp 2 v) ∈ Subdifferential.frechet (WithBot.some ∘ F)
        (chart (WithLp.toLp 2 x)) ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y (b : ℝ),
        F (chart (WithLp.toLp 2 y)) = (b : WithTop ℝ) → ‖WithLp.toLp 2 (fun i ↦ y i - x i)‖ < δ →
        a + (⟪WithLp.toLp 2 v, WithLp.toLp 2 (fun i ↦ y i - x i)⟫ -
          ε * ‖WithLp.toLp 2 (fun i ↦ y i - x i)‖) ≤ b := by
  -- The chart identifies the distances, displacement norms, and inner products.
  have hSurj : Function.Surjective (fun y : ι → ℝ ↦ chart (WithLp.toLp 2 y)) :=
    chart.surjective.comp (WithLp.equiv 2 (ι → ℝ)).symm.surjective
  have hSub (y : ι → ℝ) : y - x = (fun i ↦ y i - x i) := by
    funext i
    rfl
  rw [Subdifferential.mem_frechet_finite_support_iff ha]
  refine forall_congr' fun ε ↦ imp_congr_right fun _ ↦ ?_
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h y b
    simpa only [dist_eq_norm, ← map_sub, chart.norm_map, chart.inner_map_map, ← WithLp.toLp_sub,
      hSub] using h (chart (WithLp.toLp 2 y)) b
  · intro h y b
    obtain ⟨u, rfl⟩ := hSurj y
    simpa only [dist_eq_norm, ← map_sub, chart.norm_map, chart.inner_map_map, ← WithLp.toLp_sub,
      hSub] using h u b

open scoped RealInnerProductSpace in
/-- Finite value and Fréchet membership together form a definable
relation after substitution of definable point, slope, and value coordinates. -/
private lemma definableFrechet {ι κ E : Type*} [Fintype ι] [Finite κ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (chart : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] E) {F : E → WithTop ℝ}
    (hF : (Set.univ : Set ℝ).Definable language
      (Function.finiteGraph (fun y ↦ F (chart (WithLp.toLp 2 y)))))
    {x v : (κ → ℝ) → ι → ℝ} {a : (κ → ℝ) → ℝ}
    (hx : (Set.univ : Set ℝ).DefinableMap language x)
    (hv : (Set.univ : Set ℝ).DefinableMap language v)
    (ha : (Set.univ : Set ℝ).DefinableFun language a) :
    (Set.univ : Set ℝ).Definable language {w | F (chart (WithLp.toLp 2 (x w))) = (a w : WithTop ℝ) ∧
      chart (WithLp.toLp 2 (v w)) ∈ Subdifferential.frechet (WithBot.some ∘ F)
        (chart (WithLp.toLp 2 (x w)))} := by
  -- Express the support test using two scalar quantifiers and one finite graph tuple.
  let G (y : ι → ℝ) := F (chart (WithLp.toLp 2 y))
  let P (w : κ → ℝ) (ε δ : ℝ) (u : Option ι → ℝ) : Prop :=
    let dy (i : ι) := u (some i) - x w i
    G (u ∘ some) = (u none : WithTop ℝ) → ‖WithLp.toLp 2 dy‖ < δ →
    a w + (⟪WithLp.toLp 2 (v w), WithLp.toLp 2 dy⟫ - ε * ‖WithLp.toLp 2 dy‖) ≤ u none
  have hSupport : (Set.univ : Set ℝ).Definable language
      {w | ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u, P w ε δ u} := by
    apply definableForallReal
    refine definableImplies (definableLt (definableConst 0) (Set.DefinableFun.proj language)) ?_
    apply definableExistsReal
    refine definableAnd
      (definableLt (definableConst 0) (Set.DefinableFun.proj language)) ?_
    apply definableForallTuple
    let project (z : ((κ ⊕ Unit) ⊕ Unit) ⊕ Option ι → ℝ) : κ → ℝ :=
      z ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl
    let u (z : ((κ ⊕ Unit) ⊕ Unit) ⊕ Option ι → ℝ) (i : ι) := z (Sum.inr (some i))
    have hProject : (Set.univ : Set ℝ).DefinableMap language project :=
      fun _ ↦ Set.DefinableFun.proj language
    have hu : (Set.univ : Set ℝ).DefinableMap language u :=
      fun _ ↦ Set.DefinableFun.proj language
    have hNorm := definableNorm (fun i ↦ definableSub (hu i) ((hx i).comp hProject))
    have hInner := definableInner (fun i ↦ (hv i).comp hProject)
      (fun i ↦ definableSub (hu i) ((hx i).comp hProject))
    exact definableImplies (definableFiniteValue hF hu (Set.DefinableFun.proj language))
      (definableImplies (definableLt hNorm (Set.DefinableFun.proj language))
        (definableLe (definableAdd (ha.comp hProject) (definableSub hInner
          (definableMul (Set.DefinableFun.proj language) hNorm))) (Set.DefinableFun.proj language)))
  have hDef := (definableFiniteValue hF hx ha).inter hSupport
  convert hDef using 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  refine and_congr_right fun hw ↦ (chartFrechet_iff chart F (x w) (v w) (a w) hw).trans ?_
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hTest⟩ := h ε hε
    exact ⟨δ, hδ, fun u ↦ hTest (u ∘ some) (u none)⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hTest⟩ := h ε hε
    refine ⟨δ, hδ, fun y b ↦ ?_⟩
    specialize hTest (fun i : Option ι ↦ Option.casesOn i b y)
    simpa only [P, G, Function.comp_def] using hTest

/-- A charted level pair consists of a point in `U` with value `a + t`
and a Fréchet subgradient there. -/
private def levelPair {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (chart : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] E) (F : E → WithTop ℝ) (U : Set E)
    (a t : ℝ) (x v : ι → ℝ) : Prop :=
  chart (WithLp.toLp 2 x) ∈ U ∧ F (chart (WithLp.toLp 2 x)) = ((a + t : ℝ) : WithTop ℝ) ∧
    chart (WithLp.toLp 2 v) ∈ Subdifferential.frechet (WithBot.some ∘ F) (chart (WithLp.toLp 2 x))

/-- On a positive gap level, the selected slope norm is within the gap
of every eligible slope norm on that level. -/
private def nearMinimalLevelPair {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (chart : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] E) (F : E → WithTop ℝ) (U : Set E)
    (a t : ℝ) (x v : ι → ℝ) : Prop :=
  0 < t ∧ levelPair chart F U a t x v ∧
    ∀ y w, levelPair chart F U a t y w → ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 w‖ + t

/-- A definable finite graph and a definable search region give a
definable level relation under substitution of the point, slope, and gap coordinates. -/
private lemma definableLevelPair {ι κ E : Type*} [Fintype ι] [Finite κ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (chart : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] E) {F : E → WithTop ℝ} {U : Set E}
    (hF : (Set.univ : Set ℝ).Definable language
      (Function.finiteGraph (fun y ↦ F (chart (WithLp.toLp 2 y)))))
    (hU : (Set.univ : Set ℝ).Definable language {y | chart (WithLp.toLp 2 y) ∈ U})
    (a : ℝ) {x v : (κ → ℝ) → ι → ℝ} {t : (κ → ℝ) → ℝ}
    (hx : (Set.univ : Set ℝ).DefinableMap language x)
    (hv : (Set.univ : Set ℝ).DefinableMap language v)
    (ht : (Set.univ : Set ℝ).DefinableFun language t) :
    (Set.univ : Set ℝ).Definable language {w | levelPair chart F U a (t w) (x w) (v w)} := by
  -- Intersect the finite Fréchet relation with the search region at the point coordinate.
  exact (hU.preimage_map hx).inter
    (definableFrechet chart hF hx hv (definableAdd (definableConst a) ht))

/-- Near-minimal positive-level Fréchet pairs are definable without
requiring attainment of a minimum on the level. -/
private lemma definableNearMinimalLevelPair {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (chart : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] E) {F : E → WithTop ℝ} {U : Set E}
    (hF : (Set.univ : Set ℝ).Definable language
      (Function.finiteGraph (fun y ↦ F (chart (WithLp.toLp 2 y)))))
    (hU : (Set.univ : Set ℝ).Definable language {y | chart (WithLp.toLp 2 y) ∈ U}) (a : ℝ) :
    (Set.univ : Set ℝ).Definable language {w : Unit ⊕ (ι ⊕ ι) → ℝ |
      nearMinimalLevelPair chart F U a (w (Sum.inl ()))
        (fun i ↦ w (Sum.inr (Sum.inl i))) (fun i ↦ w (Sum.inr (Sum.inr i)))} := by
  -- First restrict to positive gaps and qualifying pairs, then compare against all competitors.
  unfold nearMinimalLevelPair
  refine definableAnd (definableLt (definableConst 0) (Set.DefinableFun.proj language)) ?_
  refine definableAnd (definableLevelPair chart hF hU a (fun _ ↦ Set.DefinableFun.proj language)
    (fun _ ↦ Set.DefinableFun.proj language) (Set.DefinableFun.proj language)) ?_
  apply definableForallTuple
  apply definableForallTuple
  refine definableImplies (definableLevelPair chart hF hU a (fun _ ↦ Set.DefinableFun.proj language)
    (fun _ ↦ Set.DefinableFun.proj language) (Set.DefinableFun.proj language)) ?_
  exact definableLe (definableNorm (fun _ ↦ Set.DefinableFun.proj language))
    (definableAdd (definableNorm (fun _ ↦ Set.DefinableFun.proj language))
      (Set.DefinableFun.proj language))

/-- The positive gap projection of the near-minimal relation contains
exactly the levels that admit a Fréchet subgradient in the search region. -/
private lemma nearMinimalLevelPair_nonempty_iff {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (chart : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] E) {F : E → WithTop ℝ} {U : Set E}
    {a t : ℝ} (ht : 0 < t) :
    (∃ x v, nearMinimalLevelPair chart F U a t x v) ↔
      ∃ y ∈ U, (WithBot.some ∘ F : E → EReal) y = ((a + t : ℝ) : EReal) ∧
        (Subdifferential.frechet (WithBot.some ∘ F) y).Nonempty := by
  have hSurj : Function.Surjective (fun y : ι → ℝ ↦ chart (WithLp.toLp 2 y)) :=
    chart.surjective.comp (WithLp.equiv 2 (ι → ℝ)).symm.surjective
  constructor
  · -- Each selected pair itself witnesses nonemptiness at its level.
    rintro ⟨x, v, _, ⟨hx, hVal, hv⟩, _⟩
    exact ⟨_, hx, congrArg WithBot.some hVal, _, hv⟩
  · -- A nonempty fiber has a slope within the prescribed positive slack of the infimum.
    intro hFiber
    obtain ⟨y, hy, w, hw, hVal, hMin⟩ := Subdifferential.exists_near_minimal_frechet_at_level ht hFiber
    obtain ⟨x, rfl⟩ := hSurj y
    obtain ⟨v, rfl⟩ := hSurj w
    refine ⟨x, v, ht, ⟨hy, WithBot.coe_injective hVal, hw⟩, ?_⟩
    intro u z hPair
    obtain ⟨hu, huVal, hz⟩ := hPair
    simpa only [chart.norm_map] using hMin _ hu _ hz (congrArg WithBot.some huVal)

/-- Open balls have definable chart coordinates in the fixed-power language. -/
private lemma definableChartBall {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (chart : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] E) (z : E) (r : ℝ) :
    (Set.univ : Set ℝ).Definable language {x | chart (WithLp.toLp 2 x) ∈ Metric.ball z r} := by
  -- Pull the center back to coordinates; the chart preserves the displacement norm.
  let center := (chart.symm z).ofLp
  have hSet : {x | chart (WithLp.toLp 2 x) ∈ Metric.ball z r} =
      {x | ‖WithLp.toLp 2 (fun i ↦ x i - center i)‖ < r} := by
    ext x
    have hz : chart (WithLp.toLp 2 center) = z := chart.apply_symm_apply z
    rw [Set.mem_ofPred_eq, Metric.mem_ball, ← hz, chart.dist_map, dist_eq_norm, ← WithLp.toLp_sub]
    rfl
  rw [hSet]
  exact definableLt (definableNorm (fun i ↦ definableSub (Set.DefinableFun.proj language)
    (definableConst (center i)))) (definableConst r)

/-- Unary definable sets eventually contain or avoid a right window. -/
@[expose] def UnaryStabilization : Prop :=
  ∀ {S : Set ℝ}, (Set.univ : Set ℝ).Definable language {w : Unit → ℝ | w () ∈ S} →
    ∀ a : ℝ, (∀ᶠ t in 𝓝[>] a, t ∈ S) ∨ ∀ᶠ t in 𝓝[>] a, t ∉ S

/-- Substitution of definable functions into a scalar relation
preserves definability. -/
private lemma definableRealPullback {ι κ : Type*} [Finite κ]
    {P : (κ → ℝ) → ℝ → Prop} {f : (ι → ℝ) → κ → ℝ} {g : (ι → ℝ) → ℝ}
    (hP : (Set.univ : Set ℝ).Definable language {w | P (w ∘ Sum.inl) (w (Sum.inr ()))})
    (hf : (Set.univ : Set ℝ).DefinableMap language f)
    (hg : (Set.univ : Set ℝ).DefinableFun language g) :
    (Set.univ : Set ℝ).Definable language {w | P (f w) (g w)} := by
  -- Combine the substituted variables into the two blocks of the original tuple.
  have hMap : (Set.univ : Set ℝ).DefinableMap language
      (fun w ↦ Sum.elim (f w) (fun _ : Unit ↦ g w))
    | Sum.inl i => hf i
    | Sum.inr _ => hg
  simpa only [Set.preimage_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr] using
    hP.preimage_map hMap

/-- A disjunction of definable predicates is definable. -/
private lemma definableOr {ι : Type*} {P Q : (ι → ℝ) → Prop}
    (hP : (Set.univ : Set ℝ).Definable language {x | P x})
    (hQ : (Set.univ : Set ℝ).Definable language {x | Q x}) :
    (Set.univ : Set ℝ).Definable language {x | P x ∨ Q x} := by
  -- The disjunction defines the union of the two loci.
  rw [Set.ofPred_or]
  exact hP.union hQ

/-- The greatest lower bound relation on the fibers of a definable
family is definable. -/
private lemma definableGreatestLowerBound {ι : Type*} [Finite ι] {P : (ι → ℝ) → ℝ → Prop}
    (hP : (Set.univ : Set ℝ).Definable language {w | P (w ∘ Sum.inl) (w (Sum.inr ()))}) :
    (Set.univ : Set ℝ).Definable language
      {w | IsGLB {z | P (w ∘ Sum.inl) z} (w (Sum.inr ()))} := by
  -- First define the lower bounds; then place every lower bound below the candidate.
  have hLower : (Set.univ : Set ℝ).Definable language
      {w | w (Sum.inr ()) ∈ lowerBounds {z | P (w ∘ Sum.inl) z}} := by
    refine definableForallReal (definableImplies ?_ (definableLe (.proj language) (.proj language)))
    exact definableRealPullback hP
      (fun i ↦ .proj language (i := Sum.inl (Sum.inl i))) (.proj language (i := Sum.inr ()))
  refine definableAnd hLower
    (definableForallReal (definableImplies ?_ (definableLe (.proj language) (.proj language))))
  exact definableRealPullback (P := fun x r ↦ r ∈ lowerBounds {z | P x z}) hLower
    (fun i ↦ .proj language (i := Sum.inl (Sum.inl i))) (.proj language (i := Sum.inr ()))

/-- If a stable right germ omits its infimum, the midpoint
between the infimum and its first right gap belongs to the set. -/
private lemma memMidpoint_of_stableRight {S : Set ℝ} {a : ℝ} (ha : IsGLB S a)
    (ha' : a ∉ S) (hStable : (∀ᶠ t in 𝓝[>] a, t ∈ S) ∨ ∀ᶠ t in 𝓝[>] a, t ∉ S) :
    ∃ b, IsGLB {z | a < z ∧ (z ∉ S ∨ a + 2 ≤ z)} b ∧ (a + b) / 2 ∈ S := by
  -- A right window disjoint from the fiber would contradict the greatest lower bound.
  have hFull : ∀ᶠ t in 𝓝[>] a, t ∈ S := by
    refine hStable.resolve_right fun hEmpty ↦ ?_
    obtain ⟨d, hd, hAvoid⟩ := (nhdsGT_basis a).mem_iff.mp hEmpty
    have hdLower : d ∈ lowerBounds S := by
      intro z hz
      have haz := lt_of_le_of_ne (ha.1 hz) (fun e ↦ ha' (e ▸ hz))
      exact le_of_not_gt fun hzd ↦ hAvoid ⟨haz, hzd⟩ hz
    exact (not_le_of_gt hd) (ha.2 hdLower)
  obtain ⟨d, hd, hInside⟩ := (nhdsGT_basis a).mem_iff.mp hFull
  -- The cap makes the first gap finite, and the full window puts it beyond `a`.
  let B : Set ℝ := {z | a < z ∧ (z ∉ S ∨ a + 2 ≤ z)}
  have hCap : a < a + 2 := lt_add_of_pos_right a two_pos
  have hFirst : IsGLB B (sInf B) := isGLB_csInf ⟨a + 2, hCap, Or.inr le_rfl⟩
    ⟨a, fun _ hz ↦ hz.1.le⟩
  have hSep : min d (a + 2) ∈ lowerBounds B := by
    intro z hz
    rcases hz.2 with hOut | hCapLe
    · exact (min_le_left ..).trans (le_of_not_gt fun hzd ↦ hOut (hInside ⟨hz.1, hzd⟩))
    · exact (min_le_right ..).trans hCapLe
  have hStrict := (lt_min hd hCap).trans_le (hFirst.2 hSep)
  have hLeft : a < (a + sInf B) / 2 := by linarith
  have hRight : (a + sInf B) / 2 < sInf B := by linarith
  refine ⟨sInf B, hFirst, ?_⟩
  by_contra hOut
  exact (not_le_of_gt hRight) (hFirst.1 ⟨hLeft, Or.inl hOut⟩)

/-- A total single-valued definable scalar relation is the graph
of a definable function of its parameters. -/
private lemma definableFun_of_existsUnique {ι : Type*} {P : (ι → ℝ) → ℝ → Prop}
    (hP : (Set.univ : Set ℝ).Definable language {w | P (w ∘ Sum.inl) (w (Sum.inr ()))})
    (hUnique : ∀ x, ∃! r, P x r) :
    ∃ f : (ι → ℝ) → ℝ, (Set.univ : Set ℝ).DefinableFun language f ∧ ∀ x, P x (f x) := by
  -- Realize the single-valued graph by choosing its unique element in each fiber.
  classical
  choose f hf hUniq using hUnique
  refine ⟨f, ?_, hf⟩
  have hGraph : Function.tupleGraph f =
      (fun w : Option ι → ℝ ↦ w ∘ Sum.elim some (fun _ : Unit ↦ none)) ⁻¹'
        {w | P (w ∘ Sum.inl) (w (Sum.inr ()))} := by
    ext w
    simp only [Function.tupleGraph, Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply,
      Sum.elim_inr]
    exact ⟨fun h ↦ h ▸ hf _, fun h ↦ (hUniq _ _ h).symm⟩
  rw [Set.DefinableFun, hGraph]
  exact hP.preimage_comp _

/-- A definable family of bounded-below real fibers admits a
definable selector under right stabilization of unary definable sets. -/
private lemma existsDefinableSection_of_bddBelow {ι : Type*} [Finite ι]
    (hStable : UnaryStabilization) {P : (ι → ℝ) → ℝ → Prop}
    (hP : (Set.univ : Set ℝ).Definable language {w | P (w ∘ Sum.inl) (w (Sum.inr ()))})
    (hBdd : ∀ x, BddBelow {z | P x z}) :
    ∃ f : (ι → ℝ) → ℝ, (Set.univ : Set ℝ).DefinableFun language f ∧
      ∀ x, (∃ r, P x r) → P x (f x) := by
  classical
  -- Where the infimum is attained, select it. Otherwise select the midpoint
  -- to the first gap (capped at distance two). Both endpoints have definable graphs.
  let Q (x : ι → ℝ) (r : ℝ) : Prop :=
    (¬ ∃ z, P x z) ∧ r = 0 ∨
      ∃ a, IsGLB {z | P x z} a ∧ (P x a ∧ r = a ∨ ¬ P x a ∧
        ∃ b, IsGLB {z | a < z ∧ (¬ P x z ∨ a + 2 ≤ z)} b ∧ r = (a + b) / 2)
  have hDomain := definableExistsReal hP
  have hInf := definableGreatestLowerBound hP
  have hGap : (Set.univ : Set ℝ).Definable language
      {w : (ι ⊕ Unit) ⊕ Unit → ℝ | w (Sum.inl (Sum.inr ())) < w (Sum.inr ()) ∧
        (¬ P ((w ∘ Sum.inl) ∘ Sum.inl) (w (Sum.inr ())) ∨
          w (Sum.inl (Sum.inr ())) + 2 ≤ w (Sum.inr ()))} := by
    refine definableAnd (definableLt (.proj language) (.proj language)) ?_
    exact ((definableRealPullback hP (fun i ↦ .proj language (i := Sum.inl (Sum.inl i)))
      (.proj language (i := Sum.inr ()))).compl).union
      (definableLe (definableAdd (.proj language) (definableConst 2)) (.proj language))
  have hGapInf := definableGreatestLowerBound
    (P := fun u z ↦ u (Sum.inr ()) < z ∧ (¬ P (u ∘ Sum.inl) z ∨ u (Sum.inr ()) + 2 ≤ z)) hGap
  have hQ : (Set.univ : Set ℝ).Definable language {w | Q (w ∘ Sum.inl) (w (Sum.inr ()))} := by
    refine definableOr (definableAnd (hDomain.compl.preimage_comp Sum.inl)
      ((.proj language : (Set.univ : Set ℝ).DefinableFun language
        (fun w : ι ⊕ Unit → ℝ ↦ w (Sum.inr ()))).ofPred_eq (definableConst 0))) ?_
    refine definableExistsReal (definableAnd ?_ ?_)
    · exact hInf.preimage_comp (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)
    have hAt : (Set.univ : Set ℝ).Definable language
        {w : (ι ⊕ Unit) ⊕ Unit → ℝ | P ((w ∘ Sum.inl) ∘ Sum.inl) (w (Sum.inr ()))} :=
      hP.preimage_comp (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)
    refine definableOr (definableAnd hAt ((Set.DefinableFun.proj language).ofPred_eq
      (Set.DefinableFun.proj language))) (definableAnd hAt.compl (definableExistsReal ?_))
    refine definableAnd (hGapInf.preimage_comp (Sum.elim
      (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr)) Sum.inr)) ?_
    simp only [Function.comp_apply, div_eq_mul_inv]
    exact (Set.DefinableFun.proj language).ofPred_eq (definableMul
      (definableAdd (Set.DefinableFun.proj language) (Set.DefinableFun.proj language))
      (definableConst ((2 : ℝ)⁻¹)))
  -- Uniqueness of the two lower bounds makes the graph single valued.
  have hInfUnique (x : ι → ℝ) (a r : ℝ) (ha : IsGLB {z | P x z} a)
      (hPick : P x a ∧ r = a ∨ ¬ P x a ∧
        ∃ b, IsGLB {z | a < z ∧ (¬ P x z ∨ a + 2 ≤ z)} b ∧ r = (a + b) / 2) :
      ∀ y, Q x y → y = r := by
    intro y hy
    rcases hy with ⟨hempty, _⟩ | ⟨a', ha', hPick'⟩
    · exact False.elim ((not_le_of_gt (lt_add_one a))
        (ha.2 (fun z hz ↦ False.elim (hempty ⟨z, hz⟩))))
    have he := ha'.unique ha
    subst a'
    rcases hPick with ⟨hIn, rfl⟩ | ⟨hOut, b, hb, rfl⟩
    · exact (hPick'.resolve_right fun h ↦ h.1 hIn).2
    · obtain ⟨_, b', hb', rfl⟩ := hPick'.resolve_left fun h ↦ hOut h.1
      rw [hb'.unique hb]
  have hChoose (x : ι → ℝ) : ∃ r, Q x r ∧ ((∃ z, P x z) → P x r) := by
    by_cases h : ∃ z, P x z
    · let a := sInf {z | P x z}
      have ha : IsGLB {z | P x z} a := isGLB_csInf h (hBdd x)
      by_cases hIn : P x a
      · exact ⟨a, Or.inr ⟨a, ha, Or.inl ⟨hIn, rfl⟩⟩, fun _ ↦ hIn⟩
      have hFiber : (Set.univ : Set ℝ).Definable language {w : Unit → ℝ | P x (w ())} :=
        definableRealPullback hP (fun i ↦ definableConst (x i)) (.proj language)
      obtain ⟨b, hb, hMid⟩ := memMidpoint_of_stableRight ha hIn (hStable hFiber a)
      exact ⟨_, Or.inr ⟨a, ha, Or.inr ⟨hIn, b, hb, rfl⟩⟩, fun _ ↦ hMid⟩
    · exact ⟨0, Or.inl ⟨h, rfl⟩, fun h' ↦ False.elim (h h')⟩
  have hUnique (x : ι → ℝ) : ∃! r, Q x r := by
    obtain ⟨r, hr, _⟩ := hChoose x
    refine ⟨r, hr, fun y hy ↦ ?_⟩
    rcases hr with ⟨hEmpty, rfl⟩ | ⟨a, ha, hPick⟩
    · rcases hy with ⟨_, hy⟩ | ⟨a, ha, hPick⟩
      · exact hy
      · exact (hInfUnique x a y ha hPick 0 (Or.inl ⟨hEmpty, rfl⟩)).symm
    · exact hInfUnique x a r ha hPick y hy
  obtain ⟨f, hf, hSpec⟩ := definableFun_of_existsUnique hQ hUnique
  refine ⟨f, hf, fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hMem⟩ := hChoose x
  obtain ⟨s, _, hOnly⟩ := hUnique x
  rw [(hOnly _ (hSpec x)).trans (hOnly _ hr).symm]
  exact hMem hx

/-- Negating a definable map preserves definability. -/
private lemma definableNeg {ι : Type*} {f : (ι → ℝ) → ℝ}
    (hf : (Set.univ : Set ℝ).DefinableFun language f) :
    (Set.univ : Set ℝ).DefinableFun language (fun x ↦ -f x) := by
  -- Negation is subtraction from zero.
  simpa only [zero_sub] using definableSub (definableConst 0) hf

/-- Under unary stabilization, a definable family of real fibers
admits a definable selection on its nonempty fibers. -/
private lemma existsDefinableScalarSection {ι : Type*} [Finite ι]
    (hStable : UnaryStabilization) {P : (ι → ℝ) → ℝ → Prop}
    (hP : (Set.univ : Set ℝ).Definable language {w | P (w ∘ Sum.inl) (w (Sum.inr ()))}) :
    ∃ f : (ι → ℝ) → ℝ, (Set.univ : Set ℝ).DefinableFun language f ∧
      ∀ x, (∃ r, P x r) → P x (f x) := by
  classical
  -- Select a magnitude in the nonnegative half-line and recover its sign by membership.
  let M (x : ι → ℝ) (r : ℝ) := 0 ≤ r ∧ (P x r ∨ P x (-r))
  have hM : (Set.univ : Set ℝ).Definable language {w | M (w ∘ Sum.inl) (w (Sum.inr ()))} :=
    definableAnd (definableLe (definableConst 0) (.proj language))
      (definableOr hP (definableRealPullback hP (fun _ ↦ .proj language)
        (definableNeg (.proj language))))
  have hBdd (x : ι → ℝ) : BddBelow {r | M x r} := ⟨0, fun _ hr ↦ hr.1⟩
  obtain ⟨m, hm, hSelect⟩ := existsDefinableSection_of_bddBelow hStable hM hBdd
  refine ⟨fun x ↦ if P x (m x) then m x else -m x,
    hm.ite (definableRealPullback hP (fun i ↦ .proj language (i := i)) hm) (definableNeg hm), ?_⟩
  intro x hx
  obtain ⟨r, hr⟩ := hx
  have hMagnitude : ∃ s, M x s := by
    rcases le_total 0 r with h | h
    · exact ⟨r, h, Or.inl hr⟩
    · refine ⟨-r, neg_nonneg.mpr h, Or.inr ?_⟩
      simpa only [neg_neg] using hr
  by_cases hp : P x (m x)
  · simpa only [ite_eq_left hp] using hp
  · simpa only [ite_eq_right hp] using (hSelect x hMagnitude).2.resolve_left hp

/-- Unary stabilization yields definable choice for finite real
tuples by projecting away one coordinate at a time. -/
private lemma existsDefinableSection_of_unaryStabilization {ι κ : Type*} [Finite ι] [Finite κ]
    (hStable : UnaryStabilization) {P : (ι → ℝ) → (κ → ℝ) → Prop}
    (hP : (Set.univ : Set ℝ).Definable language {w | P (w ∘ Sum.inl) (w ∘ Sum.inr)}) :
    ∃ F : (ι → ℝ) → κ → ℝ, (Set.univ : Set ℝ).DefinableMap language F ∧
      ∀ x, (∃ y, P x y) → P x (F x) := by
  classical
  revert P
  induction κ using Finite.induction_empty_option with
  | of_equiv e ih =>
      intro P hP
      -- A coordinate relabeling carries both the relation and its section.
      have hRel : (Set.univ : Set ℝ).Definable language
          {w | P (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ e.symm)} :=
        hP.preimage_comp (Sum.map id e.symm)
      obtain ⟨g, hg, hSelect⟩ := ih (P := fun x y ↦ P x (y ∘ e.symm)) hRel
      refine ⟨fun x ↦ g x ∘ e.symm, fun i ↦ hg (e.symm i), fun x hx ↦ hSelect x ?_⟩
      obtain ⟨y, hy⟩ := hx
      refine ⟨y ∘ e, ?_⟩
      simpa only [Function.comp_assoc, e.self_comp_symm, Function.comp_id] using hy
  | h_empty =>
      intro P _
      -- The empty tuple is the only possible witness.
      refine ⟨fun _ i ↦ i.elim, fun i ↦ i.elim, fun x ⟨y, hy⟩ ↦ ?_⟩
      rw [Subsingleton.elim (fun i ↦ i.elim) y]
      exact hy
  | h_option ih =>
      intro P hP
      -- First choose the retained tuple, then choose a scalar in its remaining fiber.
      rename_i κ _
      have hLast : (Set.univ : Set ℝ).Definable language
          {w : (ι ⊕ κ) ⊕ Unit → ℝ | P ((w ∘ Sum.inl) ∘ Sum.inl)
            (Option.elim' (w (Sum.inr ())) ((w ∘ Sum.inl) ∘ Sum.inr))} := by
        convert hP.preimage_comp (Sum.elim (Sum.inl ∘ Sum.inl)
          (Option.elim' (Sum.inr ()) (Sum.inl ∘ Sum.inr))) using 1
        ext w
        have hOption : (w ∘ Sum.elim (Sum.inl ∘ Sum.inl)
            (Option.elim' (Sum.inr ()) (Sum.inl ∘ Sum.inr))) ∘ Sum.inr =
              Option.elim' (w (Sum.inr ())) ((w ∘ Sum.inl) ∘ Sum.inr) := by
          funext i
          cases i <;> rfl
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, hOption, Function.comp_assoc,
          Sum.elim_comp_inl]
      obtain ⟨g, hg, hSelect⟩ := ih (P := fun x y ↦ ∃ s, P x (Option.elim' s y))
        (definableExistsReal (P := fun u s ↦ P (u ∘ Sum.inl) (Option.elim' s (u ∘ Sum.inr))) hLast)
      have hScalar : (Set.univ : Set ℝ).Definable language
          {w | P (w ∘ Sum.inl) (Option.elim' (w (Sum.inr ())) (g (w ∘ Sum.inl)))} := by
        have hMap : (Set.univ : Set ℝ).DefinableMap language
            (fun w : ι ⊕ Unit → ℝ ↦ Sum.elim (w ∘ Sum.inl) (g (w ∘ Sum.inl)))
          | Sum.inl _ => .proj language
          | Sum.inr i => (hg i).comp (fun j ↦ .proj language (i := Sum.inl j))
        simpa only [Sum.elim_comp_inl, Sum.elim_comp_inr] using
          definableRealPullback (P := fun u s ↦ P (u ∘ Sum.inl) (Option.elim' s (u ∘ Sum.inr)))
            hLast hMap (.proj language (i := Sum.inr ()))
      obtain ⟨f, hf, hFiber⟩ := existsDefinableScalarSection hStable
        (P := fun x s ↦ P x (Option.elim' s (g x))) hScalar
      refine ⟨fun x ↦ Option.elim' (f x) (g x), ?_, fun x hx ↦ hFiber x (hSelect x ?_)⟩
      · intro i
        cases i with
        | none => exact hf
        | some j => exact hg j
      · obtain ⟨y, hy⟩ := hx
        refine ⟨y ∘ some, y none, ?_⟩
        have hEta : Option.elim' (y none) (y ∘ some) = y := by
          funext i
          cases i <;> rfl
        rwa [hEta]

/-- Unary definable functions are differentiable and either
monotone or antitone on a right window of zero. -/
@[expose] def UnaryRegularity : Prop :=
  ∀ {f : ℝ → ℝ}, (Set.univ : Set ℝ).DefinableFun language (fun w : Unit → ℝ ↦ f (w ())) →
    ∃ ε > (0 : ℝ), (∀ t ∈ Set.Ioo 0 ε, DifferentiableAt ℝ f t) ∧
      (MonotoneOn f (Set.Ioo 0 ε) ∨ AntitoneOn f (Set.Ioo 0 ε))

/-- A positive unary definable right germ has a nonzero monomial
asymptotic. -/
@[expose] def PositiveUnaryAsymptotic : Prop :=
  ∀ {f : ℝ → ℝ}, (Set.univ : Set ℝ).DefinableFun language (fun w : Unit → ℝ ↦ f (w ())) →
    (∀ᶠ t in 𝓝[>] 0, 0 < f t) →
    ∃ r c : ℝ, c ≠ 0 ∧ Filter.Tendsto (fun t ↦ f t / t ^ r) (𝓝[>] 0) (𝓝 c)

/-- Total division of definable real functions is definable. -/
private lemma definableDiv {ι : Type*} [Finite ι] {f g : (ι → ℝ) → ℝ}
    (hf : (Set.univ : Set ℝ).DefinableFun language f)
    (hg : (Set.univ : Set ℝ).DefinableFun language g) :
    (Set.univ : Set ℝ).DefinableFun language (fun x ↦ f x / g x) := by
  -- Clear the denominator on its nonzero locus and assign zero elsewhere.
  have hf' : (Set.univ : Set ℝ).DefinableFun language (fun w : Option ι → ℝ ↦ f (w ∘ some)) :=
    hf.comp fun _ ↦ .proj language
  have hg' : (Set.univ : Set ℝ).DefinableFun language (fun w : Option ι → ℝ ↦ g (w ∘ some)) :=
    hg.comp fun _ ↦ .proj language
  have hZero := hg'.ofPred_eq (definableConst 0)
  have hOut := (Set.DefinableFun.proj language (i := (none : Option ι))).ofPred_eq
    (definableConst 0)
  have hMul := hf'.ofPred_eq (definableMul (Set.DefinableFun.proj language (i := none)) hg')
  unfold Set.DefinableFun
  convert definableOr (definableAnd hZero hOut) (definableAnd hZero.compl hMul) using 1
  ext w
  simp only [Function.tupleGraph, Set.mem_ofPred_eq]
  by_cases h : g (w ∘ some) = 0
  · simp only [h, div_zero, true_and, not_true_eq_false, false_and, or_false, eq_comm]
  · simp only [h, false_and, not_false_eq_true, true_and, false_or, div_eq_iff h]

/-- Every unary definable function has an eventual polynomial
bound at positive infinity. -/
private def UnaryPolynomialBounded : Prop :=
  ∀ {f : ℝ → ℝ}, (Set.univ : Set ℝ).DefinableFun language (fun w : Unit → ℝ ↦ f (w ())) →
    ∃ N : ℕ, ∀ᶠ s in Filter.atTop, |f s| ≤ s ^ N

/-- A function eventually covered by finitely many polynomially
bounded functions is itself polynomially bounded at positive infinity. -/
private lemma _root_.Real.existsNatPowerBoundOfFiniteCover {κ : Type*} {terms : Finset κ}
    {values : κ → ℝ → ℝ} {f : ℝ → ℝ}
    (hCover : ∀ᶠ s in Filter.atTop, ∃ term ∈ terms, f s = values term s)
    (hBounds : ∀ term ∈ terms, ∃ N : ℕ, ∀ᶠ s in Filter.atTop, |values term s| ≤ s ^ N) :
    ∃ N : ℕ, ∀ᶠ s in Filter.atTop, |f s| ≤ s ^ N := by
  classical
  -- Choose an exponent per term and intersect the finitely many tails.
  have hExponents (term : κ) : ∃ N : ℕ, term ∈ terms →
      ∀ᶠ s in Filter.atTop, |values term s| ≤ s ^ N := by
    by_cases hMem : term ∈ terms
    · obtain ⟨N, hBound⟩ := hBounds term hMem
      exact ⟨N, fun _ ↦ hBound⟩
    · exact ⟨0, fun h ↦ (hMem h).elim⟩
  choose exponent hExponent using hExponents
  have hAll := terms.eventually_all.mpr hExponent
  -- On the common tail, compare the exponent of a covering term to the maximum.
  refine ⟨terms.sup exponent, ?_⟩
  filter_upwards [hCover, hAll, Filter.eventually_ge_atTop (1 : ℝ)] with s hsCover hsBounds hs
  obtain ⟨term, hMem, hEq⟩ := hsCover
  rw [hEq]
  exact (hsBounds term hMem).trans (pow_le_pow_right₀ hs (Finset.le_sup hMem))

/-- Eventual membership dichotomy at positive infinity for
unary fixed-power definable sets implies right-neighborhood stabilization. -/
private lemma unaryStabilizationOfAtTop
    (hTails : ∀ {S : Set ℝ}, (Set.univ : Set ℝ).Definable language
      {w : Unit → ℝ | w () ∈ S} →
      (∀ᶠ s in Filter.atTop, s ∈ S) ∨ ∀ᶠ s in Filter.atTop, s ∉ S) :
    UnaryStabilization := by
  intro S hS a
  -- The map `s ↦ a + s⁻¹` pulls a right germ back to a definable tail.
  let T : Set ℝ := (fun s : ℝ ↦ a + s⁻¹) ⁻¹' S
  have hArg : (Set.univ : Set ℝ).DefinableFun language (fun w : Unit → ℝ ↦ a + (w ())⁻¹) := by
    simpa only [one_div] using definableAdd (definableConst a)
      (definableDiv (definableConst 1) (Set.DefinableFun.proj language (i := ())))
  have hT : (Set.univ : Set ℝ).Definable language {w : Unit → ℝ | w () ∈ T} :=
    hS.preimage_map fun _ ↦ hArg
  have hInv : Filter.Tendsto (fun t : ℝ ↦ (t - a)⁻¹) (𝓝[>] a) Filter.atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hSub : Filter.Tendsto (fun t : ℝ ↦ t - a) (𝓝[>] a) (𝓝 (a - a)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).sub tendsto_const_nhds
      simpa only [sub_self] using hSub
    · have hRight : ∀ᶠ t in 𝓝[>] a, a < t := self_mem_nhdsWithin
      exact hRight.mono fun _ ht ↦ sub_pos.mpr ht
  have hPull (t : ℝ) : (t - a)⁻¹ ∈ T ↔ t ∈ S := by
    simp only [T, Set.mem_preimage, inv_inv, add_sub_cancel]
  -- Transport the eventual dichotomy back along `t ↦ (t - a)⁻¹`.
  rcases hTails hT with hIn | hOut
  · exact Or.inl ((hInv.eventually hIn).mono fun t ht ↦ (hPull t).mp ht)
  · exact Or.inr ((hInv.eventually hOut).mono fun t ht ↦ (hPull t).not.mp ht)

/-- Unary monomial asymptotics at positive infinity in the
fixed-power expansion with real parameters. -/
private def UnaryMonomialTails : Prop :=
  ∀ {f : ℝ → ℝ}, (Set.univ : Set ℝ).DefinableFun language (fun w : Unit → ℝ ↦ f (w ())) →
    (∀ᶠ s in Filter.atTop, f s = 0) ∨
      ∃ q c : ℝ, c ≠ 0 ∧ Filter.Tendsto (fun s ↦ f s / s ^ q) Filter.atTop (𝓝 c)

/-- Monomial tails stabilize unary sets on every right germ. -/
private lemma unaryStabilizationOfMonomialTails
    (hTails : UnaryMonomialTails) : UnaryStabilization := by
  classical
  refine unaryStabilizationOfAtTop ?_
  intro S hS
  -- Apply monomial asymptotics to the indicator of the given definable set.
  let indicator (s : ℝ) : ℝ := if s ∈ S then 1 else 0
  have hInd : (Set.univ : Set ℝ).DefinableFun language (fun w : Unit → ℝ ↦ indicator (w ())) :=
    Set.DefinableFun.ite hS (definableConst 1) (definableConst 0)
  -- An eventually zero indicator excludes membership; a nonzero limit forces membership.
  rcases hTails hInd with hZero | ⟨q, c, hc, hLim⟩
  · right
    filter_upwards [hZero] with t ht
    intro hMem
    simp only [indicator, ite_eq_left hMem, one_ne_zero] at ht
  · left
    filter_upwards [hLim.eventually (eventually_ne_nhds hc)] with t ht
    by_contra hMem
    have hQuotZero : indicator t / t ^ q = 0 := by
      simp only [indicator, ite_eq_right hMem, zero_div]
    exact ht hQuotZero

/-- A monomial asymptotic gives a coefficient-free bound by
an integer power on a sufficiently late tail. -/
private lemma unaryPolynomialBoundedOfMonomialTails
    (hTails : UnaryMonomialTails) : UnaryPolynomialBounded := by
  intro f hf
  rcases hTails hf with hZero | ⟨q, c, _, hLim⟩
  · refine ⟨0, hZero.mono ?_⟩
    intro s hs
    rw [hs, abs_zero, pow_zero]
    exact zero_le_one
  -- Bound the quotient by |c| + 1 and absorb that coefficient into one extra power.
  obtain ⟨N, hN⟩ := exists_nat_gt (q + 1)
  refine ⟨N, ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp hLim) 1 zero_lt_one,
    Filter.eventually_ge_atTop (max 1 (|c| + 1))] with s hs hLarge
  have hsOne : 1 ≤ s := (le_max_left ..).trans hLarge
  have hsPos : 0 < s := zero_lt_one.trans_le hsOne
  have hQuot : |f s / s ^ q| ≤ |c| + 1 := by
    rw [Real.dist_eq] at hs
    calc
      |f s / s ^ q| ≤ |f s / s ^ q - c| + |c| := by
        simpa only [sub_zero] using abs_sub_le (f s / s ^ q) c 0
      _ ≤ |c| + 1 := by linarith
  have hPowerPos : 0 < s ^ q := Real.rpow_pos_of_pos hsPos q
  rw [abs_div, abs_of_pos hPowerPos, div_le_iff₀ hPowerPos] at hQuot
  calc
    |f s| ≤ (|c| + 1) * s ^ q := hQuot
    _ ≤ s * s ^ q := mul_le_mul_of_nonneg_right ((le_max_right ..).trans hLarge) hPowerPos.le
    _ = s ^ (q + 1) := by rw [Real.rpow_add hsPos, Real.rpow_one, mul_comm]
    _ ≤ s ^ N := Real.rpow_natCast s N ▸ Real.rpow_le_rpow_of_exponent_le hsOne hN.le

/-- In a polynomially bounded model with unary stabilization,
a definable function tending to zero from the right is eventually bounded above by
`t ^ q` for some `q ∈ Set.Ioo (0 : ℝ) 1`. -/
private lemma existsPowerUpperOfPolynomialBound (hStable : UnaryStabilization)
    (hGrowth : UnaryPolynomialBounded) {f : ℝ → ℝ}
    (hf : (Set.univ : Set ℝ).DefinableFun language (fun w : Unit → ℝ ↦ f (w ())))
    (hLimit : Filter.Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ᶠ t in 𝓝[>] 0, f t ≤ t ^ q := by
  -- Select a positive radius on which the function stays below the requested tolerance.
  let P (w : Unit → ℝ) (r : ℝ) := 0 < r ∧ ∀ t, 0 < t ∧ t < r → f t ≤ 1 / w ()
  have hP : (Set.univ : Set ℝ).Definable language {w | P (w ∘ Sum.inl) (w (Sum.inr ()))} := by
    refine definableAnd (definableLt (definableConst 0) (.proj language))
      (definableForallReal (definableImplies (definableAnd
        (definableLt (definableConst 0) (.proj language))
        (definableLt (.proj language) (.proj language))) (definableLe ?_ ?_)))
    · exact hf.comp fun _ ↦ .proj language
    · exact definableDiv (definableConst 1) (.proj language)
  obtain ⟨r, hr, hSelect⟩ := existsDefinableScalarSection hStable hP
  let radius (s : ℝ) := r (fun _ ↦ s)
  have hRadius (s : ℝ) (hs : 0 < s) : P (fun _ ↦ s) (radius s) := by
    refine hSelect _ ?_
    have hSmall : ∀ᶠ t in 𝓝[>] 0, f t < 1 / s :=
      hLimit.eventually (Iio_mem_nhds (one_div_pos.mpr hs))
    obtain ⟨b, hb, hWindow⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hSmall
    exact ⟨b, hb, fun t ht ↦ (hWindow ht).le⟩
  have hRadiusDef : (Set.univ : Set ℝ).DefinableFun language
      (fun w : Unit → ℝ ↦ radius (w ())) :=
    hr.comp fun _ ↦ .proj language
  have hInvDef : (Set.univ : Set ℝ).DefinableFun language
      (fun w : Unit → ℝ ↦ (radius (w ()))⁻¹) := by
    simpa only [one_div] using definableDiv (definableConst 1) hRadiusDef
  obtain ⟨N, hN⟩ := hGrowth (f := fun s ↦ (radius s)⁻¹) hInvDef
  -- With `s = t ^ (-q)`, the reciprocal-radius bound places `t` inside its window.
  let q : ℝ := 1 / ((N : ℝ) + 2)
  have hDen : 0 < (N : ℝ) + 2 := by positivity
  have hq : 0 < q := one_div_pos.mpr hDen
  have hqOne : q < 1 := by
    dsimp only [q]
    rw [div_lt_iff₀ hDen, one_mul]
    exact lt_of_lt_of_le one_lt_two (le_add_of_nonneg_left (Nat.cast_nonneg N))
  have hNq : (N : ℝ) * q < 1 := by
    dsimp only [q]
    rw [mul_one_div, div_lt_iff₀ hDen, one_mul]
    exact lt_add_of_pos_right _ two_pos
  refine ⟨q, hq, hqOne, ?_⟩
  have hTop : Filter.Tendsto (fun t : ℝ ↦ t ^ (-q)) (𝓝[>] 0) Filter.atTop :=
    tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hq)
  have hBound : ∀ᶠ t in 𝓝[>] 0, |(radius (t ^ (-q)))⁻¹| ≤ (t ^ (-q)) ^ N :=
    hTop.eventually hN
  have hWindow : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [hBound, hWindow] with t htN ht
  have hs : 0 < t ^ (-q) := Real.rpow_pos_of_pos ht.1 _
  obtain ⟨hrPos, hInside⟩ := hRadius _ hs
  have hLower : ((t ^ (-q)) ^ N)⁻¹ ≤ radius (t ^ (-q)) :=
    (inv_le_comm₀ (pow_pos hs N) hrPos).mpr ((le_abs_self _).trans htN)
  have hPower : ((t ^ (-q)) ^ N)⁻¹ = t ^ ((N : ℝ) * q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le, ← Real.rpow_neg ht.1.le,
      neg_mul, neg_neg, mul_comm q (N : ℝ)]
  rw [hPower] at hLower
  have htPow : t < t ^ ((N : ℝ) * q) := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt ht.1 ht.2 hNq
  simpa only [one_div, ← Real.rpow_neg ht.1.le, neg_neg] using
    hInside t ⟨ht.1, htPow.trans_le hLower⟩

/-- A real derivative is characterized by the punctured
ε-δ limit of its difference quotients. -/
private lemma hasDerivAt_iff_differenceQuotient {f : ℝ → ℝ} {x d : ℝ} :
    HasDerivAt f d x ↔ ∀ ε > 0, ∃ δ > 0, ∀ y, y ≠ x ∧ |y - x| < δ →
      |(f y - f x) / (y - x) - d| < ε := by
  -- Rewrite the slope limit as a metric limit on the punctured neighborhood.
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  simp only [slope_def_field, Real.dist_eq, Set.mem_compl_iff, Set.mem_singleton_iff, and_imp]

/-- The graph of the derivative on its differentiability domain
is definable by the difference-quotient test. -/
private lemma definableHasDerivAt {f : ℝ → ℝ}
    (hf : (Set.univ : Set ℝ).DefinableFun language (fun w : Unit → ℝ ↦ f (w ()))) :
    (Set.univ : Set ℝ).Definable language
      {w : Unit ⊕ Unit → ℝ | HasDerivAt f (w (Sum.inr ())) (w (Sum.inl ()))} := by
  -- Express the convergence test using real quantifiers and comparisons.
  have hFormula : (Set.univ : Set ℝ).Definable language
      {w : Unit ⊕ Unit → ℝ | ∀ ε > 0, ∃ δ > 0, ∀ y,
        y ≠ w (Sum.inl ()) ∧ |y - w (Sum.inl ())| < δ →
        |(f y - f (w (Sum.inl ()))) / (y - w (Sum.inl ())) - w (Sum.inr ())| < ε} := by
    refine definableForallReal (definableImplies
      (definableLt (definableConst 0) (.proj language))
      (definableExistsReal (definableAnd (definableLt (definableConst 0) (.proj language))
        (definableForallReal (definableImplies (definableAnd ?_ ?_) ?_)))))
    · exact ((Set.DefinableFun.proj language).ofPred_eq (.proj language)).compl
    · exact definableLt (definableAbs (definableSub (.proj language) (.proj language)))
        (.proj language)
    · exact definableLt (definableAbs (definableSub
        (definableDiv (definableSub (hf.comp fun _ ↦ .proj language)
          (hf.comp fun _ ↦ .proj language)) (definableSub (.proj language) (.proj language)))
        (.proj language))) (.proj language)
  simpa only [← hasDerivAt_iff_differenceQuotient] using hFormula

/-- The differentiability locus of a unary definable function
is a unary definable set. -/
private lemma definableDifferentiabilitySet {f : ℝ → ℝ}
    (hf : (Set.univ : Set ℝ).DefinableFun language (fun w : Unit → ℝ ↦ f (w ()))) :
    (Set.univ : Set ℝ).Definable language {w : Unit → ℝ | DifferentiableAt ℝ f (w ())} := by
  -- Project the derivative graph onto its input.
  convert definableExistsReal (P := fun w d ↦ HasDerivAt f d (w ())) (definableHasDerivAt hf)
    using 1
  ext w
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨deriv f (w ()), h.hasDerivAt⟩, fun ⟨_, h⟩ ↦ h.differentiableAt⟩

/-- A set with a right gap at every member is countable. -/
private lemma countableOfRightGaps {S : Set ℝ}
    (hGap : ∀ x ∈ S, ∃ b > x, ∀ y ∈ Set.Ioo x b, y ∉ S) : S.Countable := by
  classical
  -- The rational chosen in each gap precedes every later member of the set.
  choose b hb hAvoid using fun x : S ↦ hGap x x.property
  choose q hLeft hRight using fun x : S ↦ exists_rat_btwn (hb x)
  have hOrder {x y : S} (hxy : x.val < y.val) : q x < q y := by
    have hy : b x ≤ y.val := le_of_not_gt fun hy ↦ hAvoid x y ⟨hxy, hy⟩ y.property
    exact_mod_cast (hRight x).trans_le hy |>.trans (hLeft y)
  have hInj : Function.Injective q := by
    intro x y hEq
    rcases lt_trichotomy x.val y.val with hxy | hxy | hyx
    · exact ((hOrder hxy).ne hEq).elim
    · exact Subtype.ext hxy
    · exact ((hOrder hyx).ne hEq.symm).elim
  exact hInj.countable

/-- A unary definable set under stabilization either has an
open subinterval or is countable. -/
private lemma countableOfNoInterval (hStable : UnaryStabilization) {S : Set ℝ}
    (hS : (Set.univ : Set ℝ).Definable language {w : Unit → ℝ | w () ∈ S})
    (hNo : ¬ ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ S) : S.Countable := by
  -- The containment branch would give an interval, so every member has a right gap.
  refine countableOfRightGaps fun x _ ↦ ?_
  rcases hStable hS x with hInside | hOutside
  · obtain ⟨b, hb, hSub⟩ := (nhdsGT_basis x).mem_iff.mp hInside
    exact (hNo ⟨x, b, hb, hSub⟩).elim
  · exact (nhdsGT_basis x).mem_iff.mp hOutside

/-- Every nonempty open interval contains a subinterval on
which a unary function definable in a stabilizing expansion is monotone or antitone. -/
private lemma existsMonotoneSubinterval (hStable : UnaryStabilization) {f : ℝ → ℝ}
    (hf : (Set.univ : Set ℝ).DefinableFun language (fun w : Unit → ℝ ↦ f (w ())))
    {a b : ℝ} (hab : a < b) :
    ∃ c d : ℝ, c < d ∧ Set.Ioo c d ⊆ Set.Ioo a b ∧
      (MonotoneOn f (Set.Ioo c d) ∨ AntitoneOn f (Set.Ioo c d)) := by
  classical
  let g (inc : Bool) (x : ℝ) : ℝ := if inc then f x else -f x
  let radius (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  let A (inc : Bool) (n : ℕ) : Set ℝ :=
    {x ∈ Set.Ioo a b | ∀ y ∈ Set.Ioo x (x + radius n), g inc x ≤ g inc y}
  have hA (inc : Bool) (n : ℕ) :
      (Set.univ : Set ℝ).Definable language {w : Unit → ℝ | w () ∈ A inc n} := by
    have hg : (Set.univ : Set ℝ).DefinableFun language (fun w : Unit → ℝ ↦ g inc (w ())) := by
      cases inc
      · exact definableNeg hf
      · exact hf
    exact definableAnd (definableAnd (definableLt (definableConst a) (.proj language))
      (definableLt (.proj language) (definableConst b)))
      (definableForallReal (definableImplies (definableAnd (definableLt (.proj language)
        (.proj language)) (definableLt (.proj language)
        (definableAdd (.proj language) (definableConst (radius n)))))
        (definableLe (hg.comp fun _ ↦ .proj language) (hg.comp fun _ ↦ .proj language))))
  -- At each point stabilization chooses a comparison direction and a positive radius.
  have hCover : Set.Ioo a b ⊆ ⋃ inc, ⋃ n, A inc n := by
    intro x hx
    have hCompare := hStable (S := {y | f x ≤ f y}) (definableLe (definableConst (f x)) hf) x
    have hLocal : ∃ inc : Bool, ∀ᶠ y in 𝓝[>] x, g inc x ≤ g inc y := by
      rcases hCompare with hInc | hDec
      · exact ⟨true, hInc⟩
      · exact ⟨false, hDec.mono fun _ hy ↦ neg_le_neg (lt_of_not_ge hy).le⟩
    obtain ⟨inc, hLocal⟩ := hLocal
    obtain ⟨r, hr, hWindow⟩ := (nhdsGT_basis x).mem_iff.mp hLocal
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hr)
    refine Set.mem_iUnion.mpr ⟨inc, Set.mem_iUnion.mpr ⟨n, hx, fun y hy ↦ hWindow ?_⟩⟩
    exact ⟨hy.1, hy.2.trans (lt_sub_iff_add_lt'.mp hn)⟩
  -- A positive-volume interval cannot be covered by countably many countable pieces.
  have hPiece : ∃ inc n c d, c < d ∧ Set.Ioo c d ⊆ A inc n := by
    by_contra hNone
    have hCount (inc : Bool) (n : ℕ) : (A inc n).Countable :=
      countableOfNoInterval hStable (hA inc n) fun ⟨c, d, hcd, hSub⟩ ↦
        hNone ⟨inc, n, c, d, hcd, hSub⟩
    have hNull := ((Set.countable_iUnion fun inc ↦ Set.countable_iUnion (hCount inc)).mono
      hCover).measure_zero MeasureTheory.volume
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hNull
    exact (not_le_of_gt (sub_pos.mpr hab)) hNull
  obtain ⟨inc, n, c, d, hcd, hSub⟩ := hPiece
  -- Shrink the interval so that one comparison window covers any two of its points.
  have hPos : 0 < radius n := by
    unfold radius
    positivity
  let e := min d (c + radius n)
  have hce : c < e := lt_min hcd (lt_add_of_pos_right c hPos)
  have hA' : Set.Ioo c e ⊆ A inc n := fun _ hx ↦ hSub ⟨hx.1, hx.2.trans_le (min_le_left ..)⟩
  refine ⟨c, e, hce, fun _ hx ↦ (hA' hx).1, ?_⟩
  have hMono : MonotoneOn (g inc) (Set.Ioo c e) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hA' hx).2 y ⟨hlt, hy.2.trans_le ((min_le_right ..).trans
        (add_le_add_left hx.1.le _))⟩
  cases inc
  · exact Or.inr fun _ hx _ hy hxy ↦ neg_le_neg_iff.mp (hMono hx hy hxy)
  · exact Or.inl hMono

/-- Stabilization implies eventual differentiability for
unary definable right germs. -/
private lemma eventuallyDifferentiableOfUnaryStabilization (hStable : UnaryStabilization)
    {f : ℝ → ℝ} (hf : (Set.univ : Set ℝ).DefinableFun language (fun w : Unit → ℝ ↦ f (w ()))) :
    ∀ᶠ t in 𝓝[>] 0, DifferentiableAt ℝ f t := by
  refine (hStable (S := {t | DifferentiableAt ℝ f t}) (definableDifferentiabilitySet hf) 0)
    |>.resolve_right ?_
  intro hBad
  obtain ⟨b, hb, hWindow⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hBad
  obtain ⟨c, d, hcd, hSub, hMono⟩ := existsMonotoneSubinterval hStable hf hb
  -- On a monotonicity interval the bad set is null, contradicting the entire bad window.
  have hAE : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo c d → DifferentiableAt ℝ f t := by
    rcases hMono with hInc | hDec
    · filter_upwards [hInc.ae_differentiableWithinAt_of_mem] with t ht hMem
      exact (ht hMem).differentiableAt (isOpen_Ioo.mem_nhds hMem)
    · have hNeg : MonotoneOn (fun t ↦ -f t) (Set.Ioo c d) :=
        fun _ hx _ hy hxy ↦ neg_le_neg (hDec hx hy hxy)
      filter_upwards [hNeg.ae_differentiableWithinAt_of_mem] with t ht hMem
      rw [← neg_neg f]
      exact ((ht hMem).differentiableAt (isOpen_Ioo.mem_nhds hMem)).neg
  have hBadSub : Set.Ioo c d ⊆ {t | ¬(t ∈ Set.Ioo c d → DifferentiableAt ℝ f t)} :=
    fun _ ht h ↦ hWindow (hSub ht) (h ht)
  have hNull := MeasureTheory.measure_mono_null hBadSub (MeasureTheory.ae_iff.mp hAE)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hNull
  exact (not_le_of_gt (sub_pos.mpr hcd)) hNull

/-- A unary definable function monotone or antitone on a right
window is differentiable on a smaller such window under unary stabilization. -/
private lemma regularRightWindowOfMonotone (hStable : UnaryStabilization) {f : ℝ → ℝ}
    (hf : (Set.univ : Set ℝ).DefinableFun language (fun w : Unit → ℝ ↦ f (w ())))
    {b : ℝ} (hb : 0 < b) (hMono : MonotoneOn f (Set.Ioo 0 b) ∨ AntitoneOn f (Set.Ioo 0 b)) :
    ∃ ε > (0 : ℝ), (∀ t ∈ Set.Ioo 0 ε, DifferentiableAt ℝ f t) ∧
      (MonotoneOn f (Set.Ioo 0 ε) ∨ AntitoneOn f (Set.Ioo 0 ε)) := by
  -- Almost-everywhere differentiability on the monotonicity window rules out a bad interval.
  have hAE : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo 0 b → DifferentiableAt ℝ f t := by
    rcases hMono with hInc | hDec
    · filter_upwards [hInc.ae_differentiableWithinAt_of_mem] with t ht htb
      exact (ht htb).differentiableAt (isOpen_Ioo.mem_nhds htb)
    · have hNeg : MonotoneOn (fun t ↦ -f t) (Set.Ioo 0 b) :=
        fun _ hx _ hy hxy ↦ neg_le_neg (hDec hx hy hxy)
      filter_upwards [hNeg.ae_differentiableWithinAt_of_mem] with t ht htb
      rw [← neg_neg f]
      exact ((ht htb).differentiableAt (isOpen_Ioo.mem_nhds htb)).neg
  have hDiff : ∀ᶠ t in 𝓝[>] 0, DifferentiableAt ℝ f t := by
    have hGerm := hStable (S := {t | DifferentiableAt ℝ f t}) (definableDifferentiabilitySet hf) 0
    refine hGerm.resolve_right ?_
    intro hBad
    obtain ⟨a, ha, hWindow⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp
      (hBad.and (Ioo_mem_nhdsGT hb))
    have hBadWindow : Set.Ioo 0 a ⊆ {t | ¬(t ∈ Set.Ioo 0 b → DifferentiableAt ℝ f t)} :=
      fun _ ht h ↦ (hWindow ht).1 (h (hWindow ht).2)
    have hNull := MeasureTheory.measure_mono_null hBadWindow (MeasureTheory.ae_iff.mp hAE)
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hNull
    exact (not_le_of_gt ha) hNull
  -- Intersect the good germ with the original monotonicity window.
  obtain ⟨ε, hε, hWindow⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp
    (hDiff.and (Ioo_mem_nhdsGT hb))
  exact ⟨ε, hε, fun _ ht ↦ (hWindow ht).1,
    hMono.imp (fun h ↦ h.mono fun _ ht ↦ (hWindow ht).2)
      (fun h ↦ h.mono fun _ ht ↦ (hWindow ht).2)⟩

/-- A definable level relation has either empty fibers near zero
or a regular section with a definable gap-to-slope profile, under unary regularity. -/
private lemma existsRegularLevelSection_of_unaryRegularity {ι : Type*} [Fintype ι]
    (hStable : UnaryStabilization) (hRegular : UnaryRegularity)
    {R : ℝ → (ι → ℝ) → (ι → ℝ) → Prop}
    (hR : (Set.univ : Set ℝ).Definable language {w : Unit ⊕ (ι ⊕ ι) → ℝ |
      R (w (Sum.inl ())) (fun i ↦ w (Sum.inr (Sum.inl i)))
        (fun i ↦ w (Sum.inr (Sum.inr i)))}) :
    ∃ ε > (0 : ℝ), (∀ t ∈ Set.Ioo 0 ε, ¬ ∃ x v, R t x v) ∨
      ∃ (x v : ℝ → ι → ℝ),
        (∀ t ∈ Set.Ioo 0 ε, R t (x t) (v t)) ∧
        (∀ t ∈ Set.Ioo 0 ε, DifferentiableAt ℝ (fun r ↦ WithLp.toLp 2 (x r)) t) ∧
        (∀ i, MonotoneOn (fun t ↦ x t i) (Set.Ioo 0 ε) ∨
          AntitoneOn (fun t ↦ x t i) (Set.Ioo 0 ε)) ∧
        (MonotoneOn (fun t ↦ ‖WithLp.toLp 2 (v t)‖) (Set.Ioo 0 ε) ∨
          AntitoneOn (fun t ↦ ‖WithLp.toLp 2 (v t)‖) (Set.Ioo 0 ε)) ∧
        (Set.univ : Set ℝ).DefinableFun language
          (fun w : Unit → ℝ ↦ w () / ‖WithLp.toLp 2 (v (w ()))‖) := by
  classical
  -- The unary projection determines whether a right window needs a section.
  have hProjection : (Set.univ : Set ℝ).Definable language
      {u : Unit → ℝ | ∃ x v, R (u ()) x v} := by
    convert hR.exists_of_finite using 1
    ext u
    simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨x, v, hxv⟩ ↦ ⟨Sum.elim x v, hxv⟩, fun ⟨w, hw⟩ ↦ ⟨_, _, hw⟩⟩
  rcases hStable (S := {t | ∃ x v, R t x v}) hProjection 0 with hFull | hEmpty
  · -- Select both blocks at once, then use unary regularity on their relevant profiles.
    obtain ⟨g, hg, hSelect⟩ := existsDefinableSection_of_unaryStabilization hStable
      (P := fun u w ↦ R (u ()) (w ∘ Sum.inl) (w ∘ Sum.inr)) hR
    let x (t : ℝ) (i : ι) := g (fun _ ↦ t) (Sum.inl i)
    let v (t : ℝ) (i : ι) := g (fun _ ↦ t) (Sum.inr i)
    let profile (i : Option ι) (t : ℝ) := i.elim' ‖WithLp.toLp 2 (v t)‖ (x t)
    have hEta (w : Unit → ℝ) : (fun _ : Unit ↦ w ()) = w := by
      funext i
      cases i
      rfl
    have hV : (Set.univ : Set ℝ).DefinableMap language (fun w : Unit → ℝ ↦ v (w ())) := by
      intro i
      simpa only [v, hEta] using hg (Sum.inr i)
    have hNorm := definableNorm hV
    have hProfile (i : Option ι) : (Set.univ : Set ℝ).DefinableFun language
        (fun w : Unit → ℝ ↦ profile i (w ())) := by
      cases i with
      | none => exact hNorm
      | some i => simpa only [profile, Option.elim'_some, x, hEta] using hg (Sum.inl i)
    choose δ hδ hDiff hMono using fun i ↦ hRegular (hProfile i)
    -- Intersect the coordinate windows with the full-level window.
    have hWindows : ∀ᶠ t in 𝓝[>] 0, ∀ i, t ∈ Set.Ioo 0 (δ i) :=
      Filter.eventually_all.mpr fun i ↦ Ioo_mem_nhdsGT (hδ i)
    obtain ⟨ε, hε, hWindow⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp (hFull.and hWindows)
    have hMonoOn (i : Option ι) : MonotoneOn (profile i) (Set.Ioo 0 ε) ∨
        AntitoneOn (profile i) (Set.Ioo 0 ε) :=
      (hMono i).imp (fun h ↦ h.mono fun _ ht ↦ (hWindow ht).2 i)
        (fun h ↦ h.mono fun _ ht ↦ (hWindow ht).2 i)
    refine ⟨ε, hε, Or.inr ⟨x, v, ?_, ?_, fun i ↦ hMonoOn (some i), hMonoOn none,
      definableDiv (.proj language) hNorm⟩⟩
    · intro t ht
      obtain ⟨x', v', hPair⟩ := (hWindow ht).1
      exact hSelect (fun _ ↦ t) ⟨Sum.elim x' v', hPair⟩
    · intro t ht
      exact (differentiableAt_piLp 2).mpr fun i ↦ hDiff (some i) t ((hWindow ht).2 (some i))
  · obtain ⟨ε, hε, hWindow⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hEmpty
    exact ⟨ε, hε, Or.inl fun t ht ↦ hWindow ht⟩

/-- A positive definable right germ tending to zero admits
an upper bound `K * t ^ q` with `K > 0` and `0 < q < 1`. -/
@[expose] def UnaryPowerDecay : Prop :=
  ∀ {f : ℝ → ℝ}, (Set.univ : Set ℝ).DefinableFun language (fun w : Unit → ℝ ↦ f (w ())) →
    (∀ᶠ t in 𝓝[>] 0, 0 < f t) → Filter.Tendsto f (𝓝[>] 0) (𝓝 0) →
    ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ q < 1 ∧ ∀ᶠ t in 𝓝[>] 0, f t ≤ K * t ^ q

/-- Unary stabilization, regularity, and power decay give a power Kurdyka–Łojasiewicz
desingularizer for an objective with a definable finite graph in the isometric chart
and a nonempty limiting subdifferential at the base point. -/
lemma existsPowerKLOfUnaryPowerDecay {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hStable : UnaryStabilization) (hRegular : UnaryRegularity)
    (hDecay : UnaryPowerDecay)
    (chart : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] E) {F : E → WithTop ℝ} {z₀ : E}
    (hF : (Set.univ : Set ℝ).Definable language
      (Function.finiteGraph (fun y ↦ F (chart (WithLp.toLp 2 y)))))
    (hz₀ : (Subdifferential.limitingOnDomain F z₀).Nonempty) :
    ∃ c θ : ℝ, 0 < c ∧ 0 < θ ∧ θ ≤ 1 ∧
      KurdykaLojasiewicz.AtWith (WithBot.some ∘ F) z₀ (fun s ↦ c * Real.rpow s (1 - θ)) := by
  -- Regular selection in a bounded ball supplies the verified Fréchet power criterion.
  refine KurdykaLojasiewicz.atWith_of_frechet_level_power_bound hz₀ Metric.isOpen_ball (Metric.mem_ball_self one_pos) ?_
  intro a _
  refine Subdifferential.exists_power_bound_of_monotone_level_selection
    chart.symm Metric.isBounded_ball ?_
  -- The slope criterion only needs an upper bound for the
  -- selected ratio, not a monomial asymptotic.
  obtain ⟨ε, hε, hEmpty | hSelected⟩ :=
    existsRegularLevelSection_of_unaryRegularity hStable hRegular
      (definableNearMinimalLevelPair chart hF (definableChartBall chart z₀ 1) a)
  · -- The charted projection detects exactly the nonempty Fréchet fibers.
    refine ⟨ε, hε, Or.inl ?_⟩
    intro t ht hFiber
    exact hEmpty t ht ((nearMinimalLevelPair_nonempty_iff chart ht.1).2 hFiber)
  · -- Move the selected points and slopes to the objective space through the chart.
    obtain ⟨x, v, hRel, hDiff, hCoord, hNorm, hProfile⟩ := hSelected
    let γ (t : ℝ) := chart (WithLp.toLp 2 (x t))
    let w (t : ℝ) := chart (WithLp.toLp 2 (v t))
    refine ⟨ε, hε, Or.inr ⟨γ, w, fun t ht ↦ (hRel t ht).2.1.1,
      fun t ht ↦ congrArg WithBot.some (hRel t ht).2.1.2.1,
      fun t ht ↦ (hRel t ht).2.1.2.2, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro t ht
      exact chart.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp t (hDiff t ht)
    · intro i
      simpa only [γ, chart.symm_apply_apply, PiLp.toLp_apply] using hCoord i
    · simpa only [w, chart.norm_map] using hNorm
    · intro t ht y hy u hu hVal
      let y' := (chart.symm y).ofLp
      let u' := (chart.symm u).ofLp
      have hy' : chart (WithLp.toLp 2 y') = y := chart.apply_symm_apply y
      have hu' : chart (WithLp.toLp 2 u') = u := chart.apply_symm_apply u
      have hComp : levelPair chart F (Metric.ball z₀ 1) a t y' u' := by
        unfold levelPair
        rw [hy', hu']
        exact ⟨hy, WithBot.coe_injective hVal, hu⟩
      have hNormU : ‖WithLp.toLp 2 u'‖ = ‖u‖ := (chart.norm_map _).symm.trans (congrArg norm hu')
      simpa only [w, chart.norm_map, hNormU] using (hRel t ht).2.2 y' u' hComp
    · simp only [w, chart.norm_map]
      exact hDecay hProfile

/-- Unary stabilization, regularity, and positive monomial asymptotics give a power
Kurdyka–Łojasiewicz desingularizer for an objective with a definable finite graph in
the isometric chart and a nonempty limiting subdifferential at the base point. -/
lemma existsPowerKLOfUnaryTameness {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hStable : UnaryStabilization) (hRegular : UnaryRegularity)
    (hAsymptotic : PositiveUnaryAsymptotic)
    (chart : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] E) {F : E → WithTop ℝ} {z₀ : E}
    (hF : (Set.univ : Set ℝ).Definable language
      (Function.finiteGraph (fun y ↦ F (chart (WithLp.toLp 2 y)))))
    (hz₀ : (Subdifferential.limitingOnDomain F z₀).Nonempty) :
    ∃ c θ : ℝ, 0 < c ∧ 0 < θ ∧ θ ≤ 1 ∧
      KurdykaLojasiewicz.AtWith (WithBot.some ∘ F) z₀ (fun s ↦ c * Real.rpow s (1 - θ)) := by
  -- A nonzero monomial asymptotic supplies the weaker decay hypothesis.
  refine existsPowerKLOfUnaryPowerDecay hStable hRegular ?_ chart hF hz₀
  intro f hf hPos hLimit
  obtain ⟨r, c, hc, hLimitRatio⟩ := hAsymptotic hf hPos
  exact Real.exists_power_upper_of_rpow_asymptotic hPos hLimit hc hLimitRatio

/-- A right neighborhood of `a` avoids any finite set of real points. -/
private lemma eventuallyAvoidFiniteRight {B : Set ℝ} (hB : B.Finite) (a : ℝ) :
    ∀ᶠ t in 𝓝[>] a, t ∉ B := by
  -- Avoid each point separately, then intersect the finitely many neighborhoods.
  have hAvoid : ∀ᶠ t in 𝓝[>] a, ∀ b ∈ B, t ≠ b := by
    refine hB.eventually_all.mpr fun b _ ↦ ?_
    by_cases hab : a < b
    · exact Filter.mem_of_superset (Ioo_mem_nhdsGT hab) fun _ ht ↦ ne_of_lt ht.2
    · have hRight : Set.Ioi a ∈ 𝓝[>] a := self_mem_nhdsWithin
      exact Filter.mem_of_superset hRight fun _ ht ↦ ne_of_gt ((le_of_not_gt hab).trans_lt ht)
  exact hAvoid.mono fun t ht htB ↦ ht t htB rfl

/-- Immediately to the right of any point, membership in a real
set with finite frontier is constant. -/
private lemma eventuallyMemOrNotMemOfFiniteFrontier {S : Set ℝ}
    (hFrontier : (frontier S).Finite) (a : ℝ) :
    (∀ᶠ t in 𝓝[>] a, t ∈ S) ∨ ∀ᶠ t in 𝓝[>] a, t ∉ S := by
  -- Pick a right interval off the frontier; it cannot meet both disjoint interiors.
  have hAvoid : (frontier S)ᶜ ∈ 𝓝[>] a := eventuallyAvoidFiniteRight hFrontier a
  obtain ⟨b, hab, hWindow⟩ := (nhdsGT_basis a).mem_iff.mp hAvoid
  rw [compl_frontier_eq_union_interior] at hWindow
  have hDisjoint : Disjoint (interior S) (interior Sᶜ) :=
    Disjoint.mono interior_subset interior_subset disjoint_compl_right
  obtain hInside | hOutside :=
    isPreconnected_Ioo.subset_or_subset isOpen_interior isOpen_interior hDisjoint hWindow
  · exact Or.inl (Filter.mem_of_superset (Ioo_mem_nhdsGT hab) (hInside.trans interior_subset))
  · exact Or.inr (Filter.mem_of_superset (Ioo_mem_nhdsGT hab) (hOutside.trans interior_subset))

/-- Finite frontiers and polynomial bounds in an expansion of
the fixed-power language give unary geometry in the reduct. -/
private lemma unaryGeometryOfExpansion {L : Language} [L.Structure ℝ]
    (inclusion : language →ᴸ L) [inclusion.IsExpansionOn ℝ]
    (hFrontier : ∀ {S : Set ℝ}, (Set.univ : Set ℝ).Definable L
      {w : Unit → ℝ | w () ∈ S} → (frontier S).Finite)
    (hGrowth : ∀ {f : ℝ → ℝ}, (Set.univ : Set ℝ).DefinableFun L (fun w : Unit → ℝ ↦ f (w ())) →
      ∃ N : ℕ, ∀ᶠ s in Filter.atTop, |f s| ≤ s ^ N) :
    UnaryStabilization ∧ UnaryPolynomialBounded := by
  constructor
  · intro S hS a
    -- A definition of the set in the reduct also defines it in the expansion.
    exact eventuallyMemOrNotMemOfFiniteFrontier (hFrontier (hS.map_expansion inclusion)) a
  · intro f hf
    -- Apply the same transfer to the tuple graph, keeping all real parameters.
    exact hGrowth (Set.Definable.map_expansion hf inclusion)

/-- With unary quantifier elimination, eventual constancy of
atomic formulas gives eventual membership dichotomy for unary definable sets. -/
private lemma unaryTailDichotomyOfQuantifierElimination {L : Language} [L.Structure ℝ]
    {A S : Set ℝ}
    (hElim : ∀ φ : (L.withConstants A).Formula Unit,
      ∃ ψ : (L.withConstants A).Formula Unit, ψ.IsQF ∧
        ∀ v : Unit → ℝ, φ.Realize v ↔ ψ.Realize v)
    (hAtomic : ∀ φ : (L.withConstants A).Formula Unit, φ.IsAtomic →
      Filter.EventuallyConst (fun s : ℝ ↦ φ.Realize (fun _ ↦ s)) Filter.atTop)
    (hS : A.Definable L {w : Unit → ℝ | w () ∈ S}) :
    (∀ᶠ s in Filter.atTop, s ∈ S) ∨ ∀ᶠ s in Filter.atTop, s ∉ S := by
  -- Truth is eventually constant under the Boolean operations on atomic formulas.
  have hStable (ψ : (L.withConstants A).Formula Unit) (hQF : ψ.IsQF) :
      Filter.EventuallyConst (fun s : ℝ ↦ ψ.Realize (fun _ ↦ s)) Filter.atTop := by
    induction hQF with
    | falsum => exact .const False
    | of_isAtomic h => exact hAtomic _ h
    | imp _ _ hLeft hRight =>
      exact (hLeft.comp₂ (fun left right : Prop ↦ left → right) hRight).congr
        (.of_forall fun _ ↦ propext Language.Formula.realize_imp.symm)
  -- Transfer eventual truth or falsity to membership in the original set.
  obtain ⟨φ, hFormula⟩ := hS
  obtain ⟨ψ, hQF, hEquivalent⟩ := hElim φ
  have hAgrees (s : ℝ) : s ∈ S ↔ ψ.Realize (fun _ ↦ s) :=
    (Set.ext_iff.mp hFormula (fun _ ↦ s)).trans (hEquivalent _)
  exact Filter.eventuallyConst_pred.mp
    ((hStable ψ hQF).congr (.of_forall fun s ↦ propext (hAgrees s).symm))

/-- If one-output formulas have finite term covers and unary
terms are polynomially bounded, unary definable functions are polynomially bounded. -/
private lemma polynomialBoundsOfFormulaTermCovers {L : Language} [L.Structure ℝ] {A : Set ℝ}
    (hCover : ∀ graph : (L.withConstants A).Formula (Unit ⊕ Unit),
      ∃ terms : Finset ((L.withConstants A).Term Unit),
        ∀ᶠ s in Filter.atTop,
          (∃ output : ℝ, graph.Realize (Sum.elim (fun _ ↦ s) (fun _ ↦ output))) →
          ∃ term ∈ terms, graph.Realize (Sum.elim (fun _ ↦ s) (fun _ ↦ term.realize (fun _ ↦ s))))
    (hTerm : ∀ term : (L.withConstants A).Term Unit,
      ∃ N : ℕ, ∀ᶠ s : ℝ in Filter.atTop, |term.realize (fun _ ↦ s)| ≤ s ^ N)
    {f : ℝ → ℝ} (hf : A.DefinableFun L (fun w : Unit → ℝ ↦ f (w ()))) :
    ∃ N : ℕ, ∀ᶠ s in Filter.atTop, |f s| ≤ s ^ N := by
  obtain ⟨formula, hFormula⟩ := hf
  -- Reindex the tuple graph with a separate block for its output variable.
  let graph := formula.relabel (Equiv.optionEquivSumPUnit Unit)
  have hGraph (s output : ℝ) : graph.Realize (Sum.elim (fun _ ↦ s) (fun _ ↦ output)) ↔
      f s = output := by
    let tuple : Option Unit → ℝ := (Sum.elim (fun _ : Unit ↦ s) (fun _ : Unit ↦ output)) ∘
      Equiv.optionEquivSumPUnit Unit
    have hMem := Set.ext_iff.mp hFormula tuple
    simpa only [graph, Language.Formula.realize_relabel, tuple, Function.tupleGraph,
      Set.mem_ofPred_eq, Function.comp_apply, Equiv.optionEquivSumPUnit_none,
      Equiv.optionEquivSumPUnit_some, Sum.elim_inl, Sum.elim_inr] using hMem.symm
  -- Single-valuedness identifies the covering term's value with the function value.
  obtain ⟨terms, hTerms⟩ := hCover graph
  refine Real.existsNatPowerBoundOfFiniteCover (terms := terms)
    (values := fun term s ↦ term.realize (fun _ ↦ s)) ?_ (fun term _ ↦ hTerm term)
  filter_upwards [hTerms] with s hs
  obtain ⟨term, hMem, hValue⟩ := hs ⟨f s, (hGraph s (f s)).mpr rfl⟩
  exact ⟨term, hMem, (hGraph s _).mp hValue⟩

/-- Componentwise `C¹` regularity and monotonicity off a finite
set give a differentiable, monotone or antitone right window. -/
private lemma existsRegularRightWindow {f : ℝ → ℝ} {B : Set ℝ} (hB : B.Finite)
    (hRegular : ∀ x ∈ Bᶜ, ContDiffOn ℝ 1 f (connectedComponentIn Bᶜ x) ∧
      (MonotoneOn f (connectedComponentIn Bᶜ x) ∨ AntitoneOn f (connectedComponentIn Bᶜ x))) :
    ∃ ε > (0 : ℝ), (∀ t ∈ Set.Ioo 0 ε, DifferentiableAt ℝ f t) ∧
      (MonotoneOn f (Set.Ioo 0 ε) ∨ AntitoneOn f (Set.Ioo 0 ε)) := by
  -- The entire window is in the component of any one of its points.
  have hAvoid : Bᶜ ∈ 𝓝[>] (0 : ℝ) := eventuallyAvoidFiniteRight hB 0
  obtain ⟨ε, hε, hWindow⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hAvoid
  obtain ⟨x, hx⟩ := exists_between hε
  have hSubset : Set.Ioo 0 ε ⊆ connectedComponentIn Bᶜ x :=
    isPreconnected_Ioo.subset_connectedComponentIn hx hWindow
  obtain ⟨hSmooth, hMono⟩ := hRegular x (hWindow hx)
  -- Restrict to the open window to pass from within-differentiability to differentiability.
  refine ⟨ε, hε, ?_, hMono.imp (fun h ↦ h.mono hSubset) (fun h ↦ h.mono hSubset)⟩
  intro t ht
  exact (hSmooth.differentiableOn_one.mono hSubset t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)

/-- Inversion takes a monomial asymptotic at `atTop` to a
right asymptotic at zero with the opposite exponent. -/
private lemma rpowAsymptoticAtZeroOfCompInv {f : ℝ → ℝ} {q c : ℝ}
    (hLimit : Filter.Tendsto (fun x ↦ f (x⁻¹) / x ^ q) Filter.atTop (𝓝 c)) :
    Filter.Tendsto (fun t ↦ f t / t ^ (-q)) (𝓝[>] 0) (𝓝 c) := by
  -- Precompose the ratio limit with inversion, then normalize both inverted factors.
  refine (hLimit.comp tendsto_inv_nhdsGT_zero).congr' (Filter.Eventually.of_forall ?_)
  intro t
  simp only [Function.comp_apply, inv_inv, Real.rpow_neg_eq_inv_rpow]

/-- A positive gap with bounded logarithmic derivative cannot
vanish at the endpoint of a finite interval. -/
private lemma notTendstoZeroOfBoundedLogDeriv {gap : ℝ → ℝ} {window bound : ℝ}
    (hWindow : 0 < window) (hBound : 0 ≤ bound)
    (hPos : ∀ s ∈ Set.Ioo 0 window, 0 < gap s)
    (hDiff : ∀ s ∈ Set.Ioo 0 window, DifferentiableAt ℝ (Real.log ∘ gap) s)
    (hDeriv : ∀ s ∈ Set.Ioo 0 window, |deriv (Real.log ∘ gap) s| ≤ bound) :
    ¬ Filter.Tendsto gap (𝓝[>] 0) (𝓝 0) := by
  intro hLimit
  -- Bound secants to a fixed interior point by the mean value theorem.
  let midpoint := window / 2
  have hMid : midpoint ∈ Set.Ioo 0 window := ⟨half_pos hWindow, half_lt_self hWindow⟩
  have hLower : ∀ s ∈ Set.Ioo 0 midpoint,
      (Real.log ∘ gap) midpoint - bound * midpoint ≤ (Real.log ∘ gap) s := by
    intro s hs
    have hInside : Set.Icc s midpoint ⊆ Set.Ioo 0 window := fun _ hu ↦
      ⟨hs.1.trans_le hu.1, hu.2.trans_lt hMid.2⟩
    obtain ⟨point, hp, hSlope⟩ := exists_deriv_eq_slope (Real.log ∘ gap) hs.2
      (fun _ hu ↦ (hDiff _ (hInside hu)).continuousAt.continuousWithinAt)
      (fun _ hu ↦ (hDiff _ (hInside (Set.Ioo_subset_Icc_self hu))).differentiableWithinAt)
    have hSecant := (le_abs_self _).trans (hDeriv point (hInside (Set.Ioo_subset_Icc_self hp)))
    rw [hSlope, div_le_iff₀ (sub_pos.mpr hs.2)] at hSecant
    linarith [mul_nonneg hBound hs.1.le]
  -- A positive gap tending to zero has logarithm tending to minus infinity.
  have hRight : Filter.Tendsto gap (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hLimit, Filter.Eventually.mono (Ioo_mem_nhdsGT hWindow) (fun _ hs ↦ hPos _ hs)⟩
  have hLog := Real.tendsto_log_nhdsGT_zero.comp hRight
  have hEventually := (Filter.tendsto_atBot.mp hLog) ((Real.log ∘ gap) midpoint - bound * midpoint - 1)
  obtain ⟨s, hs, hTooSmall⟩ := Filter.Eventually.exists
    (Filter.Eventually.and (Ioo_mem_nhdsGT hMid.1) hEventually)
  linarith [hLower s hs]

open scoped RealInnerProductSpace in
/-- Bounded speed and Fréchet slopes of order at most the gap
give a bounded logarithmic derivative along an arc. -/
private lemma notTendstoZeroOfBoundedSpeedLevelArc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {objective : E → EReal} {arc : ℝ → E} {gap : ℝ → ℝ}
    {a window speed multiple : ℝ} (hWindow : 0 < window) (hSpeed : 0 ≤ speed)
    (hMultiple : 0 ≤ multiple) (hPos : ∀ s ∈ Set.Ioo 0 window, 0 < gap s)
    (hGap : ∀ s ∈ Set.Ioo 0 window, DifferentiableAt ℝ gap s)
    (hArc : ∀ s ∈ Set.Ioo 0 window, DifferentiableAt ℝ arc s ∧ ‖deriv arc s‖ ≤ speed)
    (hLevel : ∀ s ∈ Set.Ioo 0 window, objective (arc s) = ((a + gap s : ℝ) : EReal))
    (hSmall : ∀ s ∈ Set.Ioo 0 window, ∃ v ∈ Subdifferential.frechet objective (arc s),
      ‖v‖ ≤ multiple * gap s) : ¬ Filter.Tendsto gap (𝓝[>] 0) (𝓝 0) := by
  -- Use the chain identity pointwise; no continuous choice of subgradient is needed.
  have hLog s (hs : s ∈ Set.Ioo 0 window) :
      HasDerivAt (Real.log ∘ gap) ((gap s)⁻¹ * deriv gap s) s :=
    (Real.hasDerivAt_log (hPos s hs).ne').comp s (hGap s hs).hasDerivAt
  refine notTendstoZeroOfBoundedLogDeriv hWindow (mul_nonneg hMultiple hSpeed)
    hPos (fun s hs ↦ (hLog s hs).differentiableAt) ?_
  intro s hs
  obtain ⟨v, hv, hNorm⟩ := hSmall s hs
  have hNear := Filter.Eventually.mono (Ioo_mem_nhds hs.1 hs.2) (fun u hu ↦ hLevel u hu)
  have hChain := Subdifferential.inner_deriv_eq_of_mem_frechet (hArc s hs).1.hasDerivAt
    ((hGap s hs).hasDerivAt.const_add a) hNear hv
  have hg := hPos s hs
  calc
    |deriv (Real.log ∘ gap) s| = (gap s)⁻¹ * |deriv gap s| := by
      rw [(hLog s hs).deriv, abs_mul, abs_of_nonneg (inv_nonneg.mpr hg.le)]
    _ ≤ (gap s)⁻¹ * ((multiple * gap s) * speed) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hg.le)
      rw [← hChain]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hNorm (hArc s hs).2 (norm_nonneg _) (mul_nonneg hMultiple hg.le))
    _ = multiple * speed := by field_simp

/-- Topological closure of a definable tuple set is definable. -/
private lemma definableClosure {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)}
    (hS : (Set.univ : Set ℝ).Definable language S) :
    (Set.univ : Set ℝ).Definable language (closure S) := by
  -- Express the metric closure test by a finite family of coordinate inequalities.
  have hClosure : closure S = {x | ∀ r > 0, ∃ y ∈ S, ∀ i, |x i - y i| < r} := by
    ext x
    rw [Metric.mem_closure_iff]
    simp only [Set.mem_ofPred_eq]
    exact forall_congr' fun r ↦ forall_congr' fun hr ↦ exists_congr fun y ↦
      and_congr_right fun _ ↦ by
        simpa only [dist_eq_norm, Pi.sub_apply, Real.norm_eq_abs] using
          (pi_norm_lt_iff hr (x := x - y))
  rw [hClosure]
  refine definableForallReal (definableImplies (definableLt (definableConst 0) (.proj language)) ?_)
  have hTest : (Set.univ : Set ℝ).Definable language
      {w : ((ι ⊕ Unit) ⊕ ι) → ℝ | (w ∘ Sum.inr) ∈ S ∧
        ∀ i, |w (.inl (.inl i)) - w (.inr i)| < w (.inl (.inr ()))} := by
    refine definableAnd (hS.preimage_comp Sum.inr) ?_
    rw [← Set.iInter_ofPred]
    exact Set.definable_iInter_of_finite fun _ ↦ definableLt
      (definableAbs (definableSub (.proj language) (.proj language))) (.proj language)
  simpa only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply] using hTest.exists_of_finite

/-- The reciprocal of the least gap on a compact positive-ratio
cut is a definable profile, extended by one off the nonempty positive cuts. -/
private lemma existsDefinableReciprocalGap {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)}
    (hK : IsCompact K) (hDef : (Set.univ : Set ℝ).Definable language K) (gap ratio : ι)
    (hGap : ∀ x ∈ K, 0 ≤ x gap) (hAxis : ∀ x ∈ K, x gap = 0 → x ratio = 0) :
    ∃ g : (Unit → ℝ) → ℝ, (Set.univ : Set ℝ).DefinableFun language g ∧
      ∀ s > 0, ∀ x ∈ K, 1 / s ≤ x ratio → 1 / x gap ≤ g (fun _ ↦ s) := by
  -- Define the set of gap values in each closed cut by existential projection.
  let cut (s : ℝ) := {x ∈ K | 1 / s ≤ x ratio}
  let values (s : ℝ) := (fun x : ι → ℝ ↦ x gap) '' cut s
  have hValues : (Set.univ : Set ℝ).Definable language
      {w : (Unit ⊕ Unit) → ℝ | w (.inr ()) ∈ values (w (.inl ()))} := by
    have hTest : (Set.univ : Set ℝ).Definable language
        {w : ((Unit ⊕ Unit) ⊕ ι) → ℝ | (w ∘ Sum.inr) ∈ K ∧
          1 / w (.inl (.inl ())) ≤ w (.inr ratio) ∧ w (.inr gap) = w (.inl (.inr ()))} :=
      definableAnd (hDef.preimage_comp Sum.inr) (definableAnd
        (definableLe (definableDiv (definableConst 1) (.proj language)) (.proj language))
        ((Set.DefinableFun.proj language).ofPred_eq (.proj language)))
    simpa only [values, cut, Set.mem_image, Set.mem_ofPred_eq, ← and_assoc,
      Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr] using hTest.exists_of_finite
  have hGLB := definableGreatestLowerBound (P := fun w z ↦ z ∈ values (w ())) hValues
  have hNonempty : (Set.univ : Set ℝ).Definable language
      {w : Unit → ℝ | (values (w ())).Nonempty} := definableExistsReal hValues
  let active (w : Unit → ℝ) := 0 < w () ∧ (values (w ())).Nonempty
  have hActive : (Set.univ : Set ℝ).Definable language {w | active w} :=
    definableAnd (definableLt (definableConst 0) (.proj language)) hNonempty
  -- Pick the unique minimum value, not a minimizing point as a definable function.
  let P (w : Unit → ℝ) (z : ℝ) :=
    (active w ∧ IsGLB (values (w ())) z) ∨ (¬ active w ∧ z = 1)
  have hP : (Set.univ : Set ℝ).Definable language {w | P (w ∘ Sum.inl) (w (.inr ()))} :=
    definableOr (definableAnd (hActive.preimage_comp Sum.inl) hGLB)
      (definableAnd (hActive.preimage_comp Sum.inl).compl
        ((Set.DefinableFun.proj language).ofPred_eq (definableConst 1)))
  have hMin (s : ℝ) (hne : (values s).Nonempty) : ∃ x ∈ cut s, IsGLB (values s) (x gap) := by
    have hClosed : IsClosed {x : ι → ℝ | 1 / s ≤ x ratio} :=
      isClosed_le continuous_const (continuous_apply ratio)
    obtain ⟨x, hx, hmin⟩ := (hK.inter_right hClosed).exists_isMinOn
      (Set.Nonempty.of_image hne) (continuous_apply gap).continuousOn
    exact ⟨x, hx, hmin.isGLB hx⟩
  have hUnique (w : Unit → ℝ) : ∃! z, P w z := by
    by_cases hw : active w
    · obtain ⟨x, _, hx⟩ := hMin (w ()) hw.2
      refine ⟨x gap, Or.inl ⟨hw, hx⟩, fun z hz ↦ ?_⟩
      rcases hz with ⟨_, hz⟩ | ⟨hn, _⟩
      · exact hz.unique hx
      · exact (hn hw).elim
    · exact ⟨1, Or.inr ⟨hw, rfl⟩, fun _ hz ↦ hz.elim (fun h ↦ (hw h.1).elim) And.right⟩
  obtain ⟨minimum, hMinimum, hGraph⟩ := definableFun_of_existsUnique hP hUnique
  -- The cut threshold is positive, so every realized minimum is positive.
  refine ⟨fun w ↦ 1 / minimum w, definableDiv (definableConst 1) hMinimum, ?_⟩
  intro s hs x hx hr
  have hxCut : x ∈ cut s := ⟨hx, hr⟩
  have hxValue : x gap ∈ values s := Set.mem_image_of_mem _ hxCut
  have hne : (values s).Nonempty := ⟨x gap, hxValue⟩
  obtain ⟨y, hy, hyGLB⟩ := hMin s hne
  have hyCut : y ∈ K ∧ 1 / s ≤ y ratio := hy
  have hyPos : 0 < y gap := (hGap y hyCut.1).lt_of_ne fun h ↦
    (one_div_pos.mpr hs).not_ge ((hAxis y hyCut.1 h.symm) ▸ hyCut.2)
  rcases hGraph (fun _ ↦ s) with ⟨_, hglb⟩ | ⟨hInactive, _⟩
  · exact one_div_le_one_div_of_le ((hglb.unique hyGLB).symm ▸ hyPos) (hglb.1 hxValue)
  · exact (hInactive ⟨hs, hne⟩).elim

/-- A compact definable set whose zero-gap axis lies in its
zero-ratio axis has local power separation in those two coordinates. -/
private lemma existsPowerSeparationOfCompact {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)}
    (hGrowth : UnaryPolynomialBounded) (hK : IsCompact K)
    (hDef : (Set.univ : Set ℝ).Definable language K) (gap ratio : ι)
    (hGap : ∀ x ∈ K, 0 ≤ x gap) (hRatio : ∀ x ∈ K, 0 ≤ x ratio)
    (hAxis : ∀ x ∈ K, x gap = 0 → x ratio = 0) :
    ∃ δ > (0 : ℝ), ∃ N : ℕ, 2 ≤ N ∧ ∀ x ∈ K, x gap < δ → x ratio ^ N ≤ x gap := by
  obtain ⟨g, hg, hProfile⟩ := existsDefinableReciprocalGap hK hDef gap ratio hGap hAxis
  have hg' : (Set.univ : Set ℝ).DefinableFun language (fun w : Unit → ℝ ↦ g (fun _ ↦ w ())) := by
    convert hg using 1
  obtain ⟨n, hn⟩ := hGrowth (f := fun s ↦ g (fun _ ↦ s)) hg'
  obtain ⟨M₀, hTail⟩ := Filter.eventually_atTop.mp hn
  let M := max M₀ 2
  let N := max n 2
  have hM : 1 ≤ M := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right ..)
  have hMPos := zero_lt_one.trans_le hM
  refine ⟨1 / M ^ N, one_div_pos.mpr (pow_pos hMPos _), N, le_max_right .., ?_⟩
  intro x hx ht
  rcases (hRatio x hx).eq_or_lt with hZero | hr
  · rw [← hZero, zero_pow (Nat.ne_of_gt (zero_lt_two.trans_le (le_max_right n 2)))]
    exact hGap x hx
  -- Use the same profile at the tail threshold and at the reciprocal ratio.
  have hp : 0 < x gap := (hGap x hx).lt_of_ne fun e ↦ hr.ne' (hAxis x hx e.symm)
  let s := max M (1 / x ratio)
  have hMs : M ≤ s := le_max_left ..
  have hs : 0 < s := hMPos.trans_le hMs
  have hCut : 1 / s ≤ x ratio := by
    simpa only [s, one_div, inv_inv] using one_div_le_one_div_of_le (one_div_pos.mpr hr)
      (le_max_right M (1 / x ratio))
  have hBound : 1 / x gap ≤ s ^ N := calc
    1 / x gap ≤ g (fun _ ↦ s) := hProfile s hs x hx hCut
    _ ≤ |g (fun _ ↦ s)| := le_abs_self _
    _ ≤ s ^ n := hTail s ((le_max_left M₀ 2).trans hMs)
    _ ≤ s ^ N := pow_right_mono₀ (hM.trans hMs) (le_max_left ..)
  have hLower := (one_div_le hp (pow_pos hs N)).mp hBound
  have hTailStrict : M < 1 / x ratio := by
    by_contra! h
    exact ht.not_ge (max_eq_left h ▸ hLower)
  simpa only [s, max_eq_right hTailStrict.le, one_div, inv_pow, inv_inv] using hLower

/-- The normalized relation retains the primal point but
projects out the slope; the first two coordinates record the gap and bounded ratio. -/
private def normalizedLevelSet {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (chart : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] E) (F : E → WithTop ℝ)
    (U : Set E) (a : ℝ) : Set ((Bool ⊕ ι) → ℝ) :=
  {x | 0 < x (.inl false) ∧ x (.inl false) ≤ 1 ∧
    ∃ v, levelPair chart F U a (x (.inl false)) (x ∘ Sum.inr) v ∧
      x (.inl true) = x (.inl false) / (x (.inl false) + ‖WithLp.toLp 2 v‖)}

/-- The normalized relation is definable with no minimization
or choice of subgradients. -/
private lemma definableNormalizedLevelSet {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (chart : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] E) {F : E → WithTop ℝ} {U : Set E}
    (hF : (Set.univ : Set ℝ).Definable language
      (Function.finiteGraph (fun y ↦ F (chart (WithLp.toLp 2 y)))))
    (hU : (Set.univ : Set ℝ).Definable language {y | chart (WithLp.toLp 2 y) ∈ U}) (a : ℝ) :
    (Set.univ : Set ℝ).Definable language (normalizedLevelSet chart F U a) := by
  -- Eliminate the slope tuple after imposing the level and ratio equations.
  refine definableAnd (definableLt (definableConst 0) (.proj language))
    (definableAnd (definableLe (.proj language) (definableConst 1)) ?_)
  let gap (w : ((Bool ⊕ ι) ⊕ ι) → ℝ) := w (.inl (.inl false))
  have hg : (Set.univ : Set ℝ).DefinableFun language gap := .proj language
  have hLevel := definableLevelPair chart hF hU a
    (x := fun w i ↦ w (.inl (.inr i))) (v := fun w i ↦ w (.inr i))
    (fun _ ↦ .proj language) (fun _ ↦ .proj language) hg
  have hNorm := definableNorm (x := fun w : ((Bool ⊕ ι) ⊕ ι) → ℝ ↦ w ∘ Sum.inr)
    (fun _ ↦ .proj language)
  have hRatio : (Set.univ : Set ℝ).DefinableFun language
      (fun w : ((Bool ⊕ ι) ⊕ ι) → ℝ ↦ w (.inl (.inl true))) := .proj language
  have hTest := definableAnd hLevel (hRatio.ofPred_eq (definableDiv hg (definableAdd hg hNorm)))
  simpa only [gap, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inr, Function.comp_def]
    using hTest.exists_of_finite

/-- Both scalar coordinates of the normalized relation lie in
the unit interval, and so do those of its closure. -/
private lemma normalizedLevelClosure_unit {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (chart : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] E) (F : E → WithTop ℝ)
    (U : Set E) (a : ℝ) (b : Bool) {x : (Bool ⊕ ι) → ℝ}
    (hx : x ∈ closure (normalizedLevelSet chart F U a)) : x (.inl b) ∈ Set.Icc 0 1 := by
  -- The closed coordinate constraint extends from the relation to its closure.
  refine closure_minimal ?_ (isClosed_Icc.preimage (continuous_apply (.inl b))) hx
  intro y hy
  obtain ⟨ht, htOne, v, _, hr⟩ := hy
  cases b with
  | false => exact ⟨ht.le, htOne⟩
  | true =>
    have hDen := add_pos_of_pos_of_nonneg ht (norm_nonneg (WithLp.toLp 2 v))
    rw [Set.mem_preimage, hr]
    exact ⟨(div_pos ht hDen).le, (div_le_one hDen).mpr (le_add_of_nonneg_right (norm_nonneg _))⟩

/-- Restricting the primal points to a unit ball makes the
normalized relation have compact closure. -/
private lemma isCompactNormalizedLevelClosure {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (chart : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] E) (F : E → WithTop ℝ)
    (z₀ : E) (a : ℝ) : IsCompact (closure (normalizedLevelSet chart F (Metric.ball z₀ 1) a)) := by
  -- Each coordinate lies within distance one of the corresponding center coordinate.
  let center := Sum.elim (fun _ : Bool ↦ (0 : ℝ)) (chart.symm z₀).ofLp
  refine (Metric.isBounded_closedBall (x := center) (r := 1)).subset ?_ |>.isCompact_closure
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg zero_le_one]
  intro coordinate
  cases coordinate with
  | inl b =>
    obtain ⟨hNonneg, hUpper⟩ := normalizedLevelClosure_unit chart F (Metric.ball z₀ 1) a b
      (subset_closure hx)
    simpa only [Pi.sub_apply, center, Sum.elim_inl, sub_zero, Real.norm_eq_abs, abs_of_nonneg hNonneg]
      using hUpper
  | inr i =>
    obtain ⟨_, _, v, hPair, _⟩ := hx
    have hDist : ‖WithLp.toLp 2 (x ∘ Sum.inr) - chart.symm z₀‖ < 1 := by
      rw [← dist_eq_norm, ← chart.dist_map, chart.apply_symm_apply]
      exact Metric.mem_ball.mp hPair.1
    exact (PiLp.norm_apply_le _ i).trans hDist.le

universe u

/-- Bounded-speed curve selection for sets in the actual
fixed-power structure. The selected arc need not be definable. -/
private def BoundedSpeedCurveSelection : Prop :=
  ∀ {ι : Type u} [Fintype ι] {S : Set (ι → ℝ)}, (Set.univ : Set ℝ).Definable language S →
    ∀ p ∈ closure S \ S, ∃ (γ : ℝ → ι → ℝ) (window speed : ℝ), 0 < window ∧ 0 ≤ speed ∧
      Filter.Tendsto γ (𝓝[>] 0) (𝓝 p) ∧
      ∀ s ∈ Set.Ioo 0 window, γ s ∈ S ∧ DifferentiableAt ℝ γ s ∧ ‖deriv γ s‖ ≤ speed

/-- A definable scalar arc whose endpoint displacement is
bounded by the parameter has derivative of absolute value at most one on a right germ. -/
private lemma eventuallyDerivLeOneOfRadialBound (hStable : UnaryStabilization) {f : ℝ → ℝ}
    (hf : (Set.univ : Set ℝ).DefinableFun language (fun w : Unit → ℝ ↦ f (w ())))
    (hRadial : ∀ t > 0, |f t - f 0| ≤ t) :
    ∀ᶠ t in 𝓝[>] 0, DifferentiableAt ℝ f t ∧ |deriv f t| ≤ 1 := by
  -- Stabilize the points admitting a derivative whose absolute value exceeds one.
  let Bad : Set ℝ := {t | ∃ d, HasDerivAt f d t ∧ 1 < |d|}
  have hBadDef : (Set.univ : Set ℝ).Definable language {w : Unit → ℝ | w () ∈ Bad} :=
    definableExistsReal (definableAnd (definableHasDerivAt hf)
      (definableLt (definableConst 1) (definableAbs (.proj language))))
  have hDiff := eventuallyDifferentiableOfUnaryStabilization hStable hf
  have hNotAllBad : ¬ ∀ᶠ t in 𝓝[>] 0, t ∈ Bad := by
    intro hBad
    obtain ⟨b, hb, hWindow⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp (hDiff.and hBad)
    let c := b / 2
    have hc : 0 < c := half_pos hb
    have hcb : c < b := half_lt_self hb
    -- Apply the mean-value theorem to the secant from zero to the middle of the window.
    have hCont : ContinuousOn f (Set.Icc 0 c) := by
      intro t ht
      rcases ht.1.eq_or_lt with ht0 | htPos
      · subst t
        refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun s hs hDist ↦ ?_⟩
        rcases hs.1.eq_or_lt with hs0 | hsPos
        · rw [← hs0, dist_self]
          exact hε
        · rw [Real.dist_eq, sub_zero, abs_of_pos hsPos] at hDist
          rw [Real.dist_eq]
          exact (hRadial s hsPos).trans_lt hDist
      · exact (hWindow ⟨htPos, ht.2.trans_lt hcb⟩).1.continuousAt.continuousWithinAt
    have hOn : DifferentiableOn ℝ f (Set.Ioo 0 c) :=
      fun _ ht ↦ (hWindow ⟨ht.1, ht.2.trans hcb⟩).1.differentiableWithinAt
    obtain ⟨t, ht, hDeriv⟩ := exists_deriv_eq_slope f hc hCont hOn
    obtain ⟨d, hd, hBig⟩ := (hWindow ⟨ht.1, ht.2.trans hcb⟩).2
    have hSmall : |deriv f t| ≤ 1 := by
      rw [hDeriv, sub_zero, abs_div, abs_of_pos hc, div_le_iff₀ hc, one_mul]
      exact hRadial c hc
    exact (not_lt_of_ge hSmall) (hd.deriv.symm ▸ hBig)
  have hGood := (hStable hBadDef 0).resolve_left hNotAllBad
  filter_upwards [hDiff, hGood] with t ht hNotBad
  exact ⟨ht, le_of_not_gt fun hBig ↦ hNotBad ⟨deriv f t, ht.hasDerivAt, hBig⟩⟩

/-- Unary stabilization yields bounded-speed selection via
definable sections of shrinking balls. -/
private lemma boundedSpeedCurveSelectionOfUnaryStabilization
    (hStable : UnaryStabilization) : BoundedSpeedCurveSelection.{u} := by
  intro ι _ S hS p hp
  -- Select a point of the set at distance less than s, fixing the endpoint at p.
  let P (w : Unit → ℝ) (y : ι → ℝ) : Prop :=
    (w () ≤ 0 ∧ y = p) ∨ (y ∈ S ∧ ∀ i, |p i - y i| < w ()) ∧ 0 < w ()
  have hP : (Set.univ : Set ℝ).Definable language {w | P (w ∘ Sum.inl) (w ∘ Sum.inr)} := by
    have hEq : (Set.univ : Set ℝ).Definable language {w : Unit ⊕ ι → ℝ | (w ∘ Sum.inr) = p} := by
      have hPoint : {w : Unit ⊕ ι → ℝ | (w ∘ Sum.inr) = p} =
          ⋂ i : ι, {w | w (Sum.inr i) = p i} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, funext_iff, Function.comp_apply]
      rw [hPoint]
      exact Set.definable_iInter_of_finite fun i ↦
        (Set.DefinableFun.proj language).ofPred_eq (definableConst (p i))
    have hNear : (Set.univ : Set ℝ).Definable language
        {w : Unit ⊕ ι → ℝ | ∀ i, |p i - w (.inr i)| < w (.inl ())} := by
      rw [← Set.iInter_ofPred]
      exact Set.definable_iInter_of_finite fun i ↦ definableLt
        (definableAbs (definableSub (definableConst (p i)) (.proj language))) (.proj language)
    exact definableOr (definableAnd (definableLe (.proj language) (definableConst 0)) hEq)
      (definableAnd (definableAnd (hS.preimage_comp Sum.inr) hNear)
        (definableLt (definableConst 0) (.proj language)))
  obtain ⟨G, hG, hSpec⟩ := existsDefinableSection_of_unaryStabilization hStable hP
  let γ (s : ℝ) := G (fun _ ↦ s)
  have hEnd : γ 0 = p := by
    have hAt := hSpec (fun _ ↦ 0) ⟨p, Or.inl ⟨le_rfl, rfl⟩⟩
    exact (hAt.resolve_right fun h ↦ lt_irrefl 0 h.2).2
  have hRadial (s : ℝ) (hs : 0 < s) : γ s ∈ S ∧ ∀ i, |p i - γ s i| < s := by
    obtain ⟨y, hy, hDist⟩ := Metric.mem_closure_iff.mp hp.1 s hs
    have hNear : ∀ i, |p i - y i| < s := by
      rw [dist_eq_norm, pi_norm_lt_iff hs] at hDist
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using hDist
    have hAt := hSpec (fun _ ↦ s) ⟨y, Or.inr ⟨⟨hy, hNear⟩, hs⟩⟩
    exact (hAt.resolve_left fun h ↦ hs.not_ge h.1).1
  have hLim : Filter.Tendsto γ (𝓝[>] 0) (𝓝 p) := by
    refine Metric.tendsto_nhds.mpr fun r hr ↦ ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    rw [dist_comm, dist_eq_norm, pi_norm_lt_iff hr]
    intro i
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using ((hRadial s hs.1).2 i).trans hs.2
  -- Assemble the scalar derivative certificates in the finite Pi space.
  have hSpeed (i : ι) : ∀ᶠ s in 𝓝[>] 0,
      DifferentiableAt ℝ (fun t ↦ γ t i) s ∧ |deriv (fun t ↦ γ t i) s| ≤ 1 := by
    have hCoord : (Set.univ : Set ℝ).DefinableFun language (fun w : Unit → ℝ ↦ γ (w ()) i) :=
      (hG i).comp fun _ ↦ .proj language
    refine eventuallyDerivLeOneOfRadialBound hStable hCoord fun s hs ↦ ?_
    rw [hEnd, abs_sub_comm]
    exact ((hRadial s hs).2 i).le
  obtain ⟨b, hb, hWindow⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp (Filter.eventually_all.mpr hSpeed)
  refine ⟨γ, b, 1, hb, zero_le_one, hLim, fun s hs ↦ ?_⟩
  have hDeriv : HasDerivAt γ (fun i ↦ deriv (fun t ↦ γ t i) s) s :=
    hasDerivAt_pi.mpr fun i ↦ (hWindow hs i).1.hasDerivAt
  refine ⟨(hRadial s hs.1).1, hDeriv.differentiableAt, ?_⟩
  rw [hDeriv.deriv, pi_norm_le_iff_of_nonneg zero_le_one]
  simpa only [Real.norm_eq_abs] using fun i ↦ (hWindow hs i).2

/-- The linear chart of the primal coordinates of a ratio tuple. -/
private noncomputable def primalChart {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (chart : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] E) : ((Bool ⊕ ι) → ℝ) →L[ℝ] E :=
  chart.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (.inr i)))

/-- The chart projection keeps exactly the primal coordinates. -/
private lemma primalChart_apply {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (chart : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] E) (w : (Bool ⊕ ι) → ℝ) :
    primalChart chart w = chart (WithLp.toLp 2 (w ∘ Sum.inr)) := by
  -- Evaluate the composed coordinate map before applying the isometry.
  rw [primalChart, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rfl

/-- With bounded-speed selection, the closure of the normalized
relation cannot have zero gap and a positive ratio. -/
private lemma normalizedLevelRatio_eq_zero {ι : Type u} {E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hSelect : BoundedSpeedCurveSelection.{u})
    (chart : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] E) (F : E → WithTop ℝ) (U : Set E) (a : ℝ)
    (hDef : (Set.univ : Set ℝ).Definable language (normalizedLevelSet chart F U a))
    {p : (Bool ⊕ ι) → ℝ} (hp : p ∈ closure (normalizedLevelSet chart F U a))
    (hGap : p (.inl false) = 0) : p (.inl true) = 0 := by
  -- A positive boundary ratio forces all slopes along the selected arc to be small.
  by_contra! hRatio
  have hr : 0 < p (.inl true) := (normalizedLevelClosure_unit chart F U a true hp).1.lt_of_ne hRatio.symm
  have hpOut : p ∉ normalizedLevelSet chart F U a := fun h ↦ h.1.ne' hGap
  obtain ⟨γ, window, speed, hWindow, hSpeed, hLimit, hArc⟩ := hSelect hDef p ⟨hp, hpOut⟩
  let gap (s : ℝ) := γ s (.inl false)
  let point : ℝ → E := primalChart chart ∘ γ
  have hGapLimit : Filter.Tendsto gap (𝓝[>] 0) (𝓝 0) := by
    simpa only [hGap, gap, Function.comp_def] using
      ((continuous_apply (.inl false)).continuousAt (x := p)).tendsto.comp hLimit
  have hRatioLimit := ((continuous_apply (.inl true)).continuousAt (x := p)).tendsto.comp hLimit
  have hEventually : ∀ᶠ s : ℝ in 𝓝[>] 0, p (.inl true) / 2 < γ s (.inl true) :=
    hRatioLimit.eventually (Ioi_mem_nhds (half_lt_self hr))
  obtain ⟨δ, hδ, hShrink⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp
    (Filter.Eventually.and (Ioo_mem_nhdsGT hWindow) hEventually)
  -- In the smaller window, apply the analytic obstruction after the linear chart.
  refine (notTendstoZeroOfBoundedSpeedLevelArc (gap := gap) (arc := point) (a := a) (objective := WithBot.some ∘ F)
    hδ (mul_nonneg (norm_nonneg (primalChart chart)) hSpeed)
    (div_pos two_pos hr).le ?_ ?_ ?_ ?_ ?_) hGapLimit
  · exact fun s hs ↦ (hArc s (hShrink hs).1).1.1
  · intro s hs
    let project : ((Bool ⊕ ι) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (.inl false)
    have hd := project.differentiableAt.comp s (hArc s (hShrink hs).1).2.1
    exact hd
  · intro s hs
    obtain ⟨_, hd, hNorm⟩ := hArc s (hShrink hs).1
    have hDer := (primalChart chart).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt
    exact ⟨hDer.differentiableAt, hDer.deriv.symm ▸ (primalChart chart).le_opNorm_of_le hNorm⟩
  · intro s hs
    obtain ⟨_, _, v, hPair, _⟩ := (hArc s (hShrink hs).1).1
    have hPoint : point s = chart (WithLp.toLp 2 (γ s ∘ Sum.inr)) := primalChart_apply chart (γ s)
    exact (congrArg (WithBot.some ∘ F : E → EReal) hPoint).trans (congrArg WithBot.some hPair.2.1)
  · intro s hs
    obtain ⟨ht, _, v, hPair, hEq⟩ := (hArc s (hShrink hs).1).1
    refine ⟨chart (WithLp.toLp 2 v), ?_, ?_⟩
    · simpa only [point, Function.comp_apply, primalChart_apply] using hPair.2.2
    · have hDen := add_pos_of_pos_of_nonneg ht (norm_nonneg (WithLp.toLp 2 v))
      have hLower := (hShrink hs).2
      rw [hEq, lt_div_iff₀ hDen] at hLower
      rw [chart.norm_map, mul_comm, ← mul_div_assoc, le_div_iff₀ hr]
      dsimp only [gap]
      nlinarith [mul_nonneg hr.le ht.le]

/-- Power separation of the normalized ratio gives a uniform
power lower bound on the slope norm. -/
private lemma slopeBoundOfRatioPower {N : ℕ} (hN : 2 ≤ N) {t r slope : ℝ}
    (ht : 0 < t) (hr : 0 ≤ r) (hs : 0 ≤ slope) (htSmall : t < (1 / 2 : ℝ) ^ N)
    (hPower : r ^ N ≤ t) (hEq : r = t / (t + slope)) :
    (1 / 2 : ℝ) * t ^ (1 - (N : ℝ)⁻¹) ≤ slope := by
  -- First bound the ratio by both one half and the positive root of the gap.
  have hNPos : 0 < N := zero_lt_two.trans_le hN
  have hrHalf : r ≤ 1 / 2 := by
    by_contra! h
    exact (not_lt_of_ge hPower) (htSmall.trans (pow_lt_pow_left₀ h (by norm_num) hNPos.ne'))
  have hRoot : r ≤ t ^ (N : ℝ)⁻¹ := by
    refine (Real.le_rpow_inv_iff_of_pos hr ht.le (Nat.cast_pos.mpr hNPos)).mpr ?_
    rwa [Real.rpow_natCast]
  have hMul := (eq_div_iff (add_pos_of_pos_of_nonneg ht hs).ne').mp hEq
  have hProd : t / 2 ≤ t ^ (N : ℝ)⁻¹ * slope := calc
    t / 2 ≤ r * slope := by nlinarith [mul_le_mul_of_nonneg_right hrHalf ht.le]
    _ ≤ t ^ (N : ℝ)⁻¹ * slope := mul_le_mul_of_nonneg_right hRoot hs
  -- Multiplying the desired bound by the positive root cancels the exponents.
  refine (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos ht ((N : ℝ)⁻¹))).mp ?_
  calc
    (1 / 2 : ℝ) * t ^ (1 - (N : ℝ)⁻¹) * t ^ (N : ℝ)⁻¹ = t / 2 := by
      rw [mul_assoc, ← Real.rpow_add ht, sub_add_cancel, Real.rpow_one]
      ring
    _ ≤ slope * t ^ (N : ℝ)⁻¹ := by rwa [mul_comm slope]

/-- Bounded-speed curve selection and polynomial growth imply
the finite-graph KL criterion via compact normalized level ratios. -/
private lemma existsPowerKLOfCompactLevelRatios {ι : Type u} {E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hSelect : BoundedSpeedCurveSelection.{u}) (hGrowth : UnaryPolynomialBounded)
    (chart : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] E) {F : E → WithTop ℝ} {z₀ : E}
    (hF : (Set.univ : Set ℝ).Definable language
      (Function.finiteGraph (fun y ↦ F (chart (WithLp.toLp 2 y)))))
    (hz₀ : (Subdifferential.limitingOnDomain F z₀).Nonempty) :
    ∃ c θ : ℝ, 0 < c ∧ 0 < θ ∧ θ ≤ 1 ∧
      KurdykaLojasiewicz.AtWith (WithBot.some ∘ F) z₀ (fun s ↦ c * Real.rpow s (1 - θ)) := by
  -- The compact closure records every eligible Fréchet slope through its ratio.
  refine KurdykaLojasiewicz.atWith_of_frechet_level_power_bound hz₀ Metric.isOpen_ball (Metric.mem_ball_self one_pos) ?_
  intro a _
  let S := normalizedLevelSet chart F (Metric.ball z₀ 1) a
  have hDef : (Set.univ : Set ℝ).Definable language S :=
    definableNormalizedLevelSet chart hF (definableChartBall chart z₀ 1) a
  have hBox := normalizedLevelClosure_unit chart F (Metric.ball z₀ 1) a
  obtain ⟨ε, hε, N, hN, hSeparation⟩ := existsPowerSeparationOfCompact hGrowth
    (isCompactNormalizedLevelClosure chart F z₀ a) (definableClosure hDef) (.inl false) (.inl true)
    (fun _ hx ↦ (hBox false hx).1) (fun _ hx ↦ (hBox true hx).1)
    (fun _ hx ↦ normalizedLevelRatio_eq_zero hSelect chart F (Metric.ball z₀ 1) a hDef hx)
  have hNReal : (1 : ℝ) < N := by exact_mod_cast (one_lt_two.trans_le hN)
  have hInvPos := inv_pos.mpr (zero_lt_one.trans hNReal)
  have hInvSmall := (inv_lt_one₀ (zero_lt_one.trans hNReal)).mpr hNReal
  have hHalfPow : 0 < (1 / 2 : ℝ) ^ N := pow_pos (by norm_num) N
  refine ⟨min ε (min 1 ((1 / 2 : ℝ) ^ N)), 1 / 2, 1 - (N : ℝ)⁻¹,
    lt_min hε (lt_min one_pos hHalfPow), half_pos one_pos, sub_pos.mpr hInvSmall,
    sub_lt_self _ hInvPos, ?_⟩
  -- Encode the arbitrary slope in chart coordinates, then apply the scalar estimate.
  intro t ht y hy v hv hVal
  let y' := (chart.symm y).ofLp
  let v' := (chart.symm v).ofLp
  have hy' : chart (WithLp.toLp 2 y') = y := chart.apply_symm_apply y
  have hv' : chart (WithLp.toLp 2 v') = v := chart.apply_symm_apply v
  have hPair : levelPair chart F (Metric.ball z₀ 1) a t y' v' := by
    unfold levelPair
    rw [hy', hv']
    exact ⟨hy, WithBot.coe_injective hVal, hv⟩
  have hvNorm : ‖WithLp.toLp 2 v'‖ = ‖v‖ := (chart.norm_map _).symm.trans (congrArg norm hv')
  let ratio := t / (t + ‖v‖)
  let x : (Bool ⊕ ι) → ℝ := Sum.elim (fun b ↦ if b then ratio else t) y'
  have ht' := ht.2.trans_le (min_le_right ..)
  have hx : x ∈ S := ⟨ht.1, ht'.le.trans (min_le_left ..), v', hPair,
    congrArg (fun r : ℝ ↦ t / (t + r)) hvNorm.symm⟩
  have hPower : ratio ^ N ≤ t := hSeparation x (subset_closure hx) (ht.2.trans_le (min_le_left ..))
  exact slopeBoundOfRatioPower hN ht.1 (hBox true (subset_closure hx)).1 (norm_nonneg v)
    (ht'.trans_le (min_le_right ..)) hPower rfl

/-- A continuous positive right arc tending to zero covers a
right neighborhood of zero inside every set it eventually visits. -/
private lemma _root_.Real.eventuallyMemOfRightArc {S : Set ℝ} {u : ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hCont : ContinuousOn u (Set.Ioo 0 ε))
    (hLim : Filter.Tendsto u (𝓝[>] 0) (𝓝 0))
    (hArc : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < u t ∧ u t ∈ S) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ S := by
  -- Pick a positive endpoint in the window where the arc lies in `S`.
  obtain ⟨r, hr, hWindow⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp
    (hArc.and (Ioo_mem_nhdsGT hε))
  have hMid : r / 2 ∈ Set.Ioo 0 r := ⟨half_pos hr, half_lt_self hr⟩
  refine Filter.mem_of_superset (Ioo_mem_nhdsGT (hWindow hMid).1.1) ?_
  intro y hy
  -- For each smaller positive value, approach zero until the arc is below it.
  have hSmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), u t < y := hLim.eventually (gt_mem_nhds hy.1)
  obtain ⟨s, hs⟩ := (hSmall.and (Ioo_mem_nhdsGT hMid.1)).exists
  have hSub : Set.Icc s (r / 2) ⊆ Set.Ioo 0 r := fun _ ht ↦
    ⟨hs.2.1.trans_le ht.1, ht.2.trans_lt hMid.2⟩
  have hSubCont : Set.Icc s (r / 2) ⊆ Set.Ioo 0 ε := fun _ ht ↦ (hWindow (hSub ht)).2
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hs.2.2.le (hCont.mono hSubCont)
    ⟨hs.1.le, hy.2.le⟩
  exact (hWindow (hSub ht)).1.2

/-- A monomial arc in the reciprocal graph of `f` gives an
eventual natural-power bound for `|f|` at positive infinity. -/
private lemma _root_.Real.existsTailPowerBoundOfReciprocalGraphArc {f u v : ℝ → ℝ}
    {ε a b c d : ℝ} (hε : 0 < ε) (hCont : ContinuousOn u (Set.Ioo 0 ε))
    (hLim : Filter.Tendsto u (𝓝[>] 0) (𝓝 0)) (ha : 0 < a) (hd : 0 < d)
    (hu : Filter.Tendsto (fun t ↦ u t / t ^ a) (𝓝[>] 0) (𝓝 c))
    (hv : Filter.Tendsto (fun t ↦ v t / t ^ b) (𝓝[>] 0) (𝓝 d))
    (hArc : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < u t ∧ v t = (1 + |f (u t)⁻¹|)⁻¹) :
    ∃ N : ℕ, ∀ᶠ x in Filter.atTop, |f x| ≤ x ^ N := by
  -- Choose a power of the input coordinate that decays faster than the output coordinate.
  obtain ⟨N, hN⟩ := exists_nat_gt (b / a)
  have hExp : 0 < a * N - b := by
    rw [sub_pos, mul_comm]
    exact (div_lt_iff₀ ha).mp hN
  have hPow : Filter.Tendsto (fun t : ℝ ↦ t ^ (a * N - b)) (𝓝[>] 0) (𝓝 0) := by
    have hLimit : Filter.Tendsto (fun t : ℝ ↦ t ^ (a * N - b)) (𝓝[>] 0)
        (𝓝 ((0 : ℝ) ^ (a * N - b))) :=
      (Real.continuousAt_rpow_const 0 (a * N - b) (Or.inr hExp.le)).tendsto.mono_left
        nhdsWithin_le_nhds
    simpa only [Real.zero_rpow hExp.ne'] using hLimit
  have hPositive : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < v t := by
    filter_upwards [hArc] with t ht
    rw [ht.2]
    positivity
  have hProduct : Filter.Tendsto
      (fun t ↦ (u t / t ^ a) ^ N / (v t / t ^ b) * t ^ (a * N - b)) (𝓝[>] 0) (𝓝 0) := by
    have hProfile : Filter.Tendsto (fun t ↦ (u t / t ^ a) ^ N / (v t / t ^ b))
        (𝓝[>] 0) (𝓝 (c ^ N / d)) := (hu.pow N).div hv hd.ne'
    simpa only [mul_zero] using hProfile.mul hPow
  have hQuot : Filter.Tendsto (fun t ↦ u t ^ N / v t) (𝓝[>] 0) (𝓝 0) := by
    refine hProduct.congr' ?_
    have hRight : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    filter_upwards [hRight, hPositive] with t ht hPos
    rw [Real.rpow_sub ht, Real.rpow_mul_natCast ht.le, div_pow]
    field_simp [hPos.ne', (Real.rpow_pos_of_pos ht a).ne', (Real.rpow_pos_of_pos ht b).ne']
  -- Transfer the eventual inequality from parameters to a whole interval of inputs.
  have hSmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), u t ^ N / v t < 1 :=
    hQuot.eventually (gt_mem_nhds zero_lt_one)
  have hInput : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ^ N ≤ (1 + |f z⁻¹|)⁻¹ := by
    refine Real.eventuallyMemOfRightArc (S := {z | z ^ N ≤ (1 + |f z⁻¹|)⁻¹})
      hε hCont hLim ?_
    filter_upwards [hArc, hSmall, hPositive] with t ht hlt hPos
    have hLe := ((div_lt_one hPos).mp hlt).le
    exact ⟨ht.1, ht.2 ▸ hLe⟩
  refine ⟨N, ?_⟩
  filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually hInput,
    Filter.eventually_gt_atTop (0 : ℝ)] with x hx hpos
  have hDen : 0 < 1 + |f x| := by positivity
  rw [inv_pow, inv_inv, inv_le_inv₀ (pow_pos hpos N) hDen] at hx
  exact le_trans (le_add_of_nonneg_left zero_le_one) hx

/-- The reciprocal graph uses the input coordinate `some ()`
and the output coordinate `none`, with the input restricted to `(0, 1]`. -/
private def reciprocalGraph (f : ℝ → ℝ) : Set (Option Unit → ℝ) :=
  {w | 0 < w (some ()) ∧ w (some ()) ≤ 1 ∧ w none = (1 + |f (w (some ()))⁻¹|)⁻¹}

/-- Inverting the input and reciprocating `1 + |f|` preserves
definability of a unary graph. -/
private lemma definableReciprocalGraph {f : ℝ → ℝ}
    (hf : (Set.univ : Set ℝ).DefinableFun language (fun w : Unit → ℝ ↦ f (w ()))) :
    (Set.univ : Set ℝ).Definable language (reciprocalGraph f) := by
  -- Compose the unary graphs, then intersect with the positive input guard.
  have hInv : (Set.univ : Set ℝ).DefinableFun language (fun w : Unit → ℝ ↦ (w ())⁻¹) := by
    simpa only [one_div] using definableDiv (definableConst 1) (.proj language)
  have hValue : (Set.univ : Set ℝ).DefinableFun language
      (fun w : Option Unit → ℝ ↦ (1 + |f (w (some ()))⁻¹|)⁻¹) :=
    hInv.comp (fun _ ↦ definableAdd (definableConst 1)
      (definableAbs (hf.comp (fun _ ↦ hInv.comp (fun _ ↦ .proj language)))))
  exact definableAnd (definableLt (definableConst 0) (.proj language))
    (definableAnd (definableLe (.proj language) (definableConst 1))
      ((Set.DefinableFun.proj language).ofPred_eq hValue))

/-- A right arc in `S` tends to zero and each coordinate has
a positive leading coefficient and exponent. -/
private def HasMonomialRightArc {ι : Type*} (S : Set (ι → ℝ)) : Prop :=
  ∃ (γ : ℝ → ι → ℝ) (ε : ℝ), 0 < ε ∧ ContinuousOn γ (Set.Ioo 0 ε) ∧
    Filter.Tendsto γ (𝓝[>] 0) (𝓝 0) ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ S) ∧
    ∀ i, ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
      Filter.Tendsto (fun t ↦ γ t i / t ^ a) (𝓝[>] 0) (𝓝 c)

/-- Monomial selection at zero in the positive unit box for
fixed-power definable sets in at most two coordinates. -/
private def BoundedMonomialArcSelection : Prop :=
  ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ 2 → ∀ {S : Set (ι → ℝ)},
    (Set.univ : Set ℝ).Definable language S →
    S ⊆ {w | ∀ i, w i ∈ Set.Ioc 0 1} → 0 ∈ closure S → HasMonomialRightArc S

/-- Compactified monomial arcs give eventual membership
dichotomy for unary definable sets at positive infinity. -/
private lemma unaryTailDichotomyOfMonomialArcs (hSelect : BoundedMonomialArcSelection) {S : Set ℝ}
    (hS : (Set.univ : Set ℝ).Definable language {w : Unit → ℝ | w () ∈ S}) :
    (∀ᶠ s in Filter.atTop, s ∈ S) ∨ ∀ᶠ s in Filter.atTop, s ∉ S := by
  by_cases hAvoid : ∀ᶠ s in Filter.atTop, s ∉ S
  · exact Or.inr hAvoid
  left
  -- Nonavoidance at infinity makes zero a limit point of the bounded reciprocal image.
  let T : Set (Unit → ℝ) := {w | w () ∈ Set.Ioc 0 1 ∧ (w ())⁻¹ ∈ S}
  have hInv : (Set.univ : Set ℝ).DefinableFun language (fun w : Unit → ℝ ↦ (w ())⁻¹) := by
    simpa only [one_div] using definableDiv (definableConst 1) (.proj language)
  have hDef : (Set.univ : Set ℝ).Definable language T :=
    definableAnd (definableAnd (definableLt (definableConst 0) (.proj language))
      (definableLe (.proj language) (definableConst 1))) (hS.preimage_map fun _ ↦ hInv)
  have hZero : 0 ∈ closure T := by
    refine Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_
    have hTime : Filter.Tendsto (fun x : ℝ ↦ x⁻¹) Filter.atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_inv_atTop_nhdsGT_zero
    have hNear := hTime.eventually (Ioo_mem_nhdsGT (lt_min hδ zero_lt_one))
    obtain ⟨x, hx⟩ := ((Filter.not_eventually.mp hAvoid).and_eventually hNear).exists
    have hxS : (x⁻¹)⁻¹ ∈ S := by
      simpa only [inv_inv] using not_not.mp hx.1
    refine ⟨fun _ ↦ x⁻¹, ⟨⟨hx.2.1, (hx.2.2.trans_le (min_le_right ..)).le⟩, hxS⟩, ?_⟩
    rw [dist_eq_norm, pi_norm_lt_iff hδ]
    intro i
    simpa only [Pi.sub_apply, Pi.zero_apply, zero_sub, norm_neg, Real.norm_eq_abs,
      abs_of_pos hx.2.1] using hx.2.2.trans_le (min_le_left δ 1)
  have hDim : Fintype.card Unit ≤ 2 := by simp
  have hBox : T ⊆ {w | ∀ i, w i ∈ Set.Ioc 0 1} := by
    intro w hw i
    cases i
    exact hw.1
  obtain ⟨γ, ε, hε, hCont, hLim, hArc, _⟩ := hSelect hDim hDef hBox hZero
  -- The scalar arc covers a right interval; invert that interval back to a tail.
  have hIn : ∀ᶠ z in 𝓝[>] (0 : ℝ), z⁻¹ ∈ S :=
    Real.eventuallyMemOfRightArc (S := {z | z⁻¹ ∈ S})
      hε ((continuous_apply ()).comp_continuousOn hCont)
      ((continuous_apply ()).continuousAt.tendsto.comp hLim)
      (hArc.mono fun _ ht ↦ ⟨ht.1.1, ht.2⟩)
  simpa only [inv_inv] using tendsto_inv_atTop_nhdsGT_zero.eventually hIn

/-- If the bounded reciprocal graph contains a monomial arc
at each accumulation at zero, unary definable functions are polynomially bounded. -/
private lemma unaryPolynomialBoundedOfReciprocalGraphArcs
    (hSelect : BoundedMonomialArcSelection) : UnaryPolynomialBounded := by
  intro f hf
  by_contra hBound
  -- Failure even for `N = 1` forces both reciprocal coordinates arbitrarily close to zero.
  have hLarge : ∃ᶠ x in Filter.atTop, x < |f x| := by
    simpa only [not_le, pow_one] using Filter.not_eventually.mp (not_exists.mp hBound 1)
  have hZero : 0 ∈ closure (reciprocalGraph f) := by
    refine Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_
    have hTime : Filter.Tendsto (fun x : ℝ ↦ x⁻¹) Filter.atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_inv_atTop_nhdsGT_zero
    have hNear := hTime.eventually (Ioo_mem_nhdsGT (lt_min hδ zero_lt_one))
    obtain ⟨x, hx, hInv⟩ := (hLarge.and_eventually hNear).exists
    let v : ℝ := (1 + |f x|)⁻¹
    have hv : 0 < v := by
      dsimp [v]
      positivity
    have hvx : v ≤ x⁻¹ := inv_anti₀ (inv_pos.mp hInv.1)
      (hx.le.trans (le_add_of_nonneg_left zero_le_one))
    refine ⟨Option.elim' v (fun _ ↦ x⁻¹),
      ⟨hInv.1, (hInv.2.trans_le (min_le_right ..)).le, ?_⟩, ?_⟩
    · simp only [Option.elim', inv_inv, v]
    · rw [dist_eq_norm, pi_norm_lt_iff hδ]
      intro i
      have hδ' := hInv.2.trans_le (min_le_left δ 1)
      cases i with
      | none => simpa only [Pi.sub_apply, Pi.zero_apply, zero_sub, norm_neg, Real.norm_eq_abs,
          Option.elim', abs_of_pos hv] using hvx.trans_lt hδ'
      | some j => simpa only [Pi.sub_apply, Pi.zero_apply, zero_sub, norm_neg, Real.norm_eq_abs,
          Option.elim', abs_of_pos hInv.1] using hδ'
  have hBox : reciprocalGraph f ⊆ {w | ∀ i, w i ∈ Set.Ioc 0 1} := by
    intro w hw i
    cases i with
    | some j =>
      cases j
      exact ⟨hw.1, hw.2.1⟩
    | none =>
      have hDen : 0 < 1 + |f (w (some ()))⁻¹| := by positivity
      rw [hw.2.2, Set.mem_Ioc]
      exact ⟨inv_pos.mpr hDen, inv_le_one₀ hDen |>.mpr (le_add_of_nonneg_right (abs_nonneg _))⟩
  have hDim : Fintype.card (Option Unit) ≤ 2 := by simp
  obtain ⟨γ, ε, hε, hCont, hLim, hArc, hMonomial⟩ :=
    hSelect hDim (definableReciprocalGraph hf) hBox hZero
  -- The leading powers of the two coordinates now give a bound on the full tail.
  obtain ⟨a, c, ha, _, hu⟩ := hMonomial (some ())
  obtain ⟨b, d, _, hd, hv⟩ := hMonomial none
  exact hBound (Real.existsTailPowerBoundOfReciprocalGraphArc hε
    ((continuous_apply (some ())).comp_continuousOn hCont)
    ((continuous_apply (some ())).continuousAt.tendsto.comp hLim) ha hd hu hv
    (hArc.mono fun _ ht ↦ ⟨ht.1, ht.2.2⟩))

/-- A chart cover with positive leading powers on inward
segments supplies a monomial right arc at any zero in the closure of its image. -/
private lemma hasMonomialRightArcOfFiniteCover {ι J : Type*} [Finite J] {S : Set (ι → ℝ)}
    {dim : J → ℕ} (Q : ∀ j, Set (Fin (dim j) → ℝ))
    (g : ∀ j, (Fin (dim j) → ℝ) → (ι → ℝ))
    (hCover : S = ⋃ j, g j '' Q j) (hCompact : ∀ j, IsCompact (closure (Q j)))
    (hOpen : ∀ j, IsOpen (Q j)) (hConvex : ∀ j, Convex ℝ (Q j))
    (hCont : ∀ j, ContinuousOn (g j) (closure (Q j)))
    (hLeading : ∀ j x y, x ∈ closure (Q j) → y ∈ Q j → g j x = 0 → ∀ i,
      ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ Filter.Tendsto
        (fun t ↦ g j (AffineMap.lineMap x y t) i / t ^ a) (𝓝[>] 0) (𝓝 c))
    (hZero : 0 ∈ closure S) : HasMonomialRightArc S := by
  -- Closedness of the finite union of chart-closure images lifts the limit to one chart.
  have hClosed : IsClosed (⋃ j, g j '' closure (Q j)) :=
    (isCompact_iUnion fun j ↦ (hCompact j).image_of_continuousOn (hCont j)).isClosed
  have hSub : S ⊆ ⋃ j, g j '' closure (Q j) := by
    rw [hCover]
    exact Set.iUnion_mono fun j ↦ Set.image_mono subset_closure
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (closure_minimal hSub hClosed hZero)
  obtain ⟨x, hx, hxZero⟩ := hj
  obtain ⟨y, hy⟩ := closure_nonempty_iff.mp ⟨x, hx⟩
  -- The open segment from the lift to an interior point stays inside the same chart.
  have hSegment : Set.MapsTo (AffineMap.lineMap x y) (Set.Ioo (0 : ℝ) 1) (Q j) := by
    intro t ht
    have hyInt : y ∈ interior (Q j) := (hOpen j).interior_eq.symm ▸ hy
    exact interior_subset ((hConvex j).openSegment_closure_interior_subset_interior hx hyInt
      (lineMap_mem_openSegment ℝ x y ht))
  have hLine : Continuous (fun t : ℝ ↦ AffineMap.lineMap x y t) := AffineMap.lineMap_continuous
  have hAt : ContinuousAt (fun t : ℝ ↦ AffineMap.lineMap x y t) 0 := hLine.continuousAt
  have hLineLim : Filter.Tendsto (AffineMap.lineMap x y) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa only [AffineMap.lineMap_apply_zero] using
      (hAt.continuousWithinAt (s := Set.Ioi 0)).tendsto
  have hNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hLineClosure := tendsto_nhdsWithin_iff.mpr
    ⟨hLineLim, hNear.mono fun _ ht ↦ subset_closure (hSegment ht)⟩
  refine ⟨g j ∘ AffineMap.lineMap x y, 1, zero_lt_one,
    (hCont j).comp hLine.continuousOn (fun _ ht ↦ subset_closure (hSegment ht)),
    hxZero ▸ (hCont j x hx).tendsto.comp hLineClosure, ?_, hLeading j x y hx hy hxZero⟩
  exact hNear.mono fun t ht ↦ hCover.symm ▸
    Set.mem_iUnion.mpr ⟨j, ⟨AffineMap.lineMap x y t, hSegment ht, rfl⟩⟩

/-- Along an inward segment, only the monomial factors at
vanishing coordinates contribute to the order of decay. -/
private lemma tendstoMonomialUnitAlongInwardSegment {κ : Type*} [Fintype κ]
    {x y : κ → ℝ} {exponent : κ → ℝ} {unit : ℝ → ℝ} {value : ℝ}
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 < y j)
    (hexponent : ∀ j, 0 ≤ exponent j) (hunit : value ≠ 0)
    (hlim : Filter.Tendsto unit (𝓝[>] (0 : ℝ)) (𝓝 value)) :
    ∃ order coefficient : ℝ, 0 ≤ order ∧ coefficient ≠ 0 ∧ Filter.Tendsto
      (fun t ↦ unit t * (∏ j, AffineMap.lineMap x y t j ^ exponent j) / t ^ order)
      (𝓝[>] 0) (𝓝 coefficient) := by
  classical
  let zeros := Finset.univ.filter fun j ↦ x j = 0
  let remaining := Finset.univ.filter fun j ↦ x j ≠ 0
  let order := ∑ j ∈ zeros, exponent j
  let constant := ∏ j ∈ zeros, y j ^ exponent j
  let other := ∏ j ∈ remaining, x j ^ exponent j
  -- The nonvanishing coordinates tend to positive limits without rescaling.
  have hOther : Filter.Tendsto
      (fun t : ℝ ↦ ∏ j ∈ remaining, AffineMap.lineMap x y t j ^ exponent j)
      (𝓝[>] 0) (𝓝 other) := by
    refine tendsto_finsetProd _ fun j _ ↦ ?_
    have hCoord : Continuous (fun t : ℝ ↦ AffineMap.lineMap x y t j) :=
      (continuous_apply j).comp AffineMap.lineMap_continuous
    have hCoordLim : Filter.Tendsto (fun t : ℝ ↦ AffineMap.lineMap x y t j)
        (𝓝[>] 0) (𝓝 (x j)) := by
      simpa only [AffineMap.lineMap_apply_zero] using
        (hCoord.continuousAt.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto
    exact hCoordLim.rpow_const (Or.inr (hexponent j))
  have hConstant : 0 < constant := Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hy j) _
  have hOtherPos : 0 < other := Finset.prod_pos fun j hj ↦
    Real.rpow_pos_of_pos ((hx j).lt_of_ne (Finset.mem_filter.mp hj).2.symm) _
  refine ⟨order, value * constant * other, Finset.sum_nonneg fun j _ ↦ hexponent j,
    mul_ne_zero (mul_ne_zero hunit hConstant.ne') hOtherPos.ne', ?_⟩
  refine ((hlim.mul_const constant).mul hOther).congr' ?_
  -- On the zero coordinates the line is exactly `t * y`; collect the powers of `t`.
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hZeros : (∏ j ∈ zeros, AffineMap.lineMap x y t j ^ exponent j) =
      t ^ order * constant := by
    simp only [order, constant, Real.rpow_sum_of_pos ht, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjZero : x j = 0 := (Finset.mem_filter.mp hj).2
    rw [AffineMap.pi_lineMap_apply, hjZero, AffineMap.lineMap_apply_ring, mul_zero, zero_add,
      Real.mul_rpow ht.le (hy j).le]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ x j = 0), hZeros]
  rw [← mul_div_cancel_right₀
    (unit t * constant * ∏ j ∈ remaining, AffineMap.lineMap x y t j ^ exponent j)
    (Real.rpow_pos_of_pos ht order).ne']
  congr 1
  ring

/-- A single positive monomial chart whose image contains
points approaching zero yields a monomial arc along an inward segment. -/
private lemma hasMonomialRightArcOfMonomialChart {ι : Type*} {dim : ℕ} {S : Set (ι → ℝ)}
    {Q : Set (Fin dim → ℝ)} {g : (Fin dim → ℝ) → (ι → ℝ)} {x : Fin dim → ℝ}
    (hQ : Q.Nonempty) (hOpen : IsOpen Q) (hConvex : Convex ℝ Q)
    (hPositive : ∀ z ∈ Q, ∀ j, 0 < z j) (hx : x ∈ closure Q)
    (hZero : g x = 0) (hCont : ContinuousOn g (closure Q))
    (hImage : g '' Q ⊆ S) (hS : ∀ w ∈ S, ∀ i, 0 < w i)
    (hNormal : ∀ i, ∃ (exponent : Fin dim → ℝ) (unit : (Fin dim → ℝ) → ℝ),
      (∀ j, 0 ≤ exponent j) ∧ ContinuousWithinAt unit (closure Q) x ∧ unit x ≠ 0 ∧
        ∀ z ∈ Q, g z i = unit z * ∏ j, z j ^ exponent j) : HasMonomialRightArc S := by
  obtain ⟨y, hy⟩ := hQ
  let line : ℝ → Fin dim → ℝ := AffineMap.lineMap x y
  -- The inward segment is in the chart, including arbitrarily close to the endpoint.
  have hSegment : Set.MapsTo line (Set.Ioo (0 : ℝ) 1) Q := by
    intro t ht
    exact interior_subset (hConvex.openSegment_closure_interior_subset_interior hx
      (hOpen.interior_eq.symm ▸ hy) (lineMap_mem_openSegment ℝ x y ht))
  have hNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hLine : Continuous line := AffineMap.lineMap_continuous
  have hLineLim : Filter.Tendsto line (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hAt : ContinuousAt line 0 := hLine.continuousAt
    simpa only [line, AffineMap.lineMap_apply_zero] using
      (hAt.continuousWithinAt (s := Set.Ioi 0)).tendsto
  have hLineClosure : Filter.Tendsto line (𝓝[>] (0 : ℝ)) (𝓝[closure Q] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hLineLim, hNear.mono fun _ ht ↦ subset_closure (hSegment ht)⟩
  have hLim := (hCont x hx).tendsto.comp hLineClosure
  have hMem : ∀ᶠ t in 𝓝[>] (0 : ℝ), g (line t) ∈ S :=
    hNear.mono fun t ht ↦ hImage ⟨line t, hSegment ht, rfl⟩
  refine ⟨g ∘ line, 1, zero_lt_one,
    hCont.comp hLine.continuousOn (fun _ ht ↦ subset_closure (hSegment ht)),
    hZero ▸ hLim, hMem, ?_⟩
  intro i
  obtain ⟨exponent, unit, hExp, hUnit, hUnitNe, hEq⟩ := hNormal i
  have hxNonneg : ∀ j, 0 ≤ x j := fun j ↦
    (closure_minimal (fun z hz ↦ (hPositive z hz j).le)
      (isClosed_le continuous_const (continuous_apply j))) hx
  obtain ⟨order, coefficient, hOrder, hCoefficient, hScaled⟩ :=
    tendstoMonomialUnitAlongInwardSegment hxNonneg (hPositive y hy) hExp hUnitNe
      (hUnit.tendsto.comp hLineClosure)
  have hScaled' : Filter.Tendsto (fun t ↦ g (line t) i / t ^ order)
      (𝓝[>] (0 : ℝ)) (𝓝 coefficient) := hScaled.congr'
    (hNear.mono fun t ht ↦ congrArg (fun z : ℝ ↦ z / t ^ order) (hEq (line t) (hSegment ht)).symm)
  -- Positivity on the segment forces a positive coefficient; the zero limit forces positive order.
  have hNonneg : 0 ≤ coefficient := ge_of_tendsto hScaled' (hNear.mp (hMem.mono fun t ht htNear ↦
    div_nonneg (hS _ ht i).le (Real.rpow_nonneg htNear.1.le _)))
  refine ⟨order, coefficient, hOrder.lt_of_ne ?_, hNonneg.lt_of_ne hCoefficient.symm, hScaled'⟩
  intro hOrderZero
  have hZeroLim : Filter.Tendsto (fun t ↦ g (line t) i) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hCoordLim : Filter.Tendsto (fun t ↦ g (line t) i) (𝓝[>] (0 : ℝ)) (𝓝 (g x i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hLim
    rwa [hZero, Pi.zero_apply] at hCoordLim
  rw [← hOrderZero] at hScaled'
  have hUnscaled : Filter.Tendsto (fun t ↦ g (line t) i) (𝓝[>] (0 : ℝ)) (𝓝 coefficient) := by
    simpa only [Real.rpow_zero, div_one] using hScaled'
  exact hCoefficient (tendsto_nhds_unique hUnscaled hZeroLim)

end FixedRealPower
