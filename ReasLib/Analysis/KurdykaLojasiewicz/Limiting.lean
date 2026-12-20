/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.KurdykaLojasiewicz.Desingularizer
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.EReal
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import ReasLib.Analysis.Convex.ProperFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The Kurdyka–Łojasiewicz inequality for limiting subgradients

At a finite base value, the inequality bounds the product of the
desingularizer derivative and the extended distance from zero to the
limiting subdifferential below by one on a strict positive value window.
The extended distance is infinite for an empty subdifferential. For
`WithTop ℝ` objectives, the global property quantifies over points where
the limiting subdifferential on the effective domain is nonempty.

On a compact set at a common finite level, pointwise witnesses yield a
single desingularizer, window and neighborhood radius. A Euclidean
formulation also handles a common infinite level via the strict value
window.
-/

public section

open scoped Topology

universe u

namespace KurdykaLojasiewicz

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The pointwise Kurdyka–Łojasiewicz inequality with a specified desingularizer.
Using extended distance makes the distance to an empty subdifferential infinite. -/
@[expose] def AtWith (σ : E → EReal) (x₀ : E) (φ : ℝ → ℝ) : Prop :=
  σ x₀ ≠ ⊥ ∧ σ x₀ < ⊤ ∧ ∃ (η : EReal) (U : Set E),
    0 < η ∧ U ∈ 𝓝 x₀ ∧ IsDesingularizingOn η φ ∧
      ∀ y ∈ U, σ y ≠ ⊥ → σ y < ⊤ →
        let s := (σ y).toReal - (σ x₀).toReal
        0 < s → (s : EReal) < η →
          1 ≤ ENNReal.ofReal (deriv φ s) * Metric.infEDist 0 (Subdifferential.limiting σ y)

/-- The fixed-desingularizer property gives an admissible threshold and a neighborhood
on which the inequality holds for all finite values in the strict level window. -/
theorem AtWith.exists_neighborhood {σ : E → EReal} {x₀ : E} {φ : ℝ → ℝ}
    (h : AtWith σ x₀ φ) :
    ∃ (η : EReal) (U : Set E), 0 < η ∧ U ∈ 𝓝 x₀ ∧ IsDesingularizingOn η φ ∧
      ∀ y ∈ U, σ y ≠ ⊥ → σ y < ⊤ →
        let s := (σ y).toReal - (σ x₀).toReal
        0 < s → (s : EReal) < η →
          1 ≤ ENNReal.ofReal (deriv φ s) * Metric.infEDist 0 (Subdifferential.limiting σ y) := by
  -- After the base-point bounds, the predicate already supplies all neighborhood data.
  unfold AtWith at h
  exact h.2.2

/-- The pointwise Kurdyka–Łojasiewicz inequality holds at `x₀` for some desingularizer. -/
@[expose] def At (σ : E → WithTop ℝ) (x₀ : E) : Prop :=
  ∃ φ : ℝ → ℝ, AtWith (WithBot.some ∘ σ) x₀ φ

/-- A KL function satisfies the pointwise property at every point of its limiting
subdifferential domain. The witnesses may depend on the point. -/
@[expose] def IsKL (σ : E → WithTop ℝ) : Prop :=
  ∀ x, (Subdifferential.limitingOnDomain σ x).Nonempty → At σ x

/-- The pointwise property is equivalent to the existence of a fixed-desingularizer witness
for the lifted objective. -/
theorem at_iff_exists {σ : E → WithTop ℝ} {x₀ : E} :
    At σ x₀ ↔ ∃ φ : ℝ → ℝ, AtWith (WithBot.some ∘ σ) x₀ φ := by
  -- Unfolding `At` exposes exactly the desingularizer witness on the right.
  rfl

/-- A KL function has the pointwise property wherever its limiting subdifferential is nonempty. -/
theorem IsKL.atPoint {σ : E → WithTop ℝ} {x₀ : E} (hKL : IsKL σ)
    (hDom : (Subdifferential.limitingOnDomain σ x₀).Nonempty) : At σ x₀ := by
  -- Specialize the global property at the given point using its domain witness.
  exact hKL x₀ hDom

/-- Above a finite base value, the strict objective-value window
is equivalent to finiteness and a positive real gap below the height. -/
private lemma strictLevelWindow_iff_realGap {a b η : EReal} (haBot : a ≠ ⊥) (haTop : a < ⊤) :
    (a < b ∧ b < a + η) ↔
      b ≠ ⊥ ∧ b < ⊤ ∧ 0 < b.toReal - a.toReal ∧ ((b.toReal - a.toReal : ℝ) : EReal) < η := by
  -- Once `b` is finite, compare both endpoints using the real gap.
  have compare (hbBot : b ≠ ⊥) (hbTop : b < ⊤) :
      (a < b ∧ b < a + η) ↔
        0 < b.toReal - a.toReal ∧ ((b.toReal - a.toReal : ℝ) : EReal) < η := by
    have ha := EReal.coe_toReal haTop.ne haBot
    have hb := EReal.coe_toReal hbTop.ne hbBot
    rw [sub_pos, ← EReal.coe_lt_coe_iff, EReal.coe_sub, ha, hb,
      EReal.sub_lt_iff (Or.inl haBot) (Or.inl haTop.ne), add_comm η a]
  -- The original strict bounds exclude both infinite values of `b`.
  constructor
  · intro h
    have hbBot := ne_bot_of_gt h.1
    have hbTop := h.2.trans_le le_top
    exact ⟨hbBot, hbTop, (compare hbBot hbTop).mp h⟩
  · rintro ⟨hbBot, hbTop, hgap⟩
    exact (compare hbBot hbTop).mpr hgap

/-- At a finite base value, a fixed desingularizer satisfies `AtWith`
exactly when it satisfies the inequality on a neighborhood in the strict objective-value window. -/
private lemma AtWith.strictLevelWindow_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} {x₀ : E} {φ : ℝ → ℝ} (hBot : f x₀ ≠ ⊥) (hTop : f x₀ < ⊤) :
    AtWith f x₀ φ ↔ ∃ (η : EReal) (U : Set E),
      0 < η ∧ U ∈ 𝓝 x₀ ∧ IsDesingularizingOn η φ ∧
        ∀ y ∈ U, f x₀ < f y → f y < f x₀ + η →
          1 ≤ ENNReal.ofReal (deriv φ ((f y).toReal - (f x₀).toReal)) *
            Metric.infEDist 0 (Subdifferential.limiting f y) := by
  -- Retain the threshold and neighborhood; translate only the pointwise window bounds.
  constructor
  · intro h
    obtain ⟨η, U, hη, hU, hφ, hineq⟩ := h.exists_neighborhood
    refine ⟨η, U, hη, hU, hφ, ?_⟩
    intro y hy hlower hupper
    obtain ⟨hyBot, hyTop, hgap, hgapη⟩ :=
      (strictLevelWindow_iff_realGap hBot hTop).mp ⟨hlower, hupper⟩
    exact hineq y hy hyBot hyTop hgap hgapη
  · rintro ⟨η, U, hη, hU, hφ, hineq⟩
    refine ⟨hBot, hTop, η, U, hη, hU, hφ, ?_⟩
    intro y hy hyBot hyTop
    dsimp only
    intro hgap hgapη
    obtain ⟨hlower, hupper⟩ :=
      (strictLevelWindow_iff_realGap hBot hTop).mpr ⟨hyBot, hyTop, hgap, hgapη⟩
    exact hineq y hy hlower hupper

/-- The real identity is an admissible desingularizer at infinite height. -/
private lemma idDesingularizingAtTop : IsDesingularizingOn (⊤ : EReal) (id : ℝ → ℝ) := by
  -- The infinite-height window is the nonnegative ray; the identity has derivative one.
  have hwindow : {s : ℝ | 0 ≤ s ∧ (s : EReal) < ⊤} = Set.Ici (0 : ℝ) := by
    ext s
    change (0 ≤ s ∧ (s : EReal) < ⊤) ↔ 0 ≤ s
    simp only [EReal.coe_lt_top, and_true]
  unfold IsDesingularizingOn
  dsimp only
  rw [hwindow]
  refine ⟨rfl, ?_, continuousOn_id, concaveOn_id (convex_Ici 0), contDiffOn_id, ?_⟩
  · intro s hs
    exact hs
  · intro s _
    rw [deriv_id]
    exact zero_lt_one

/-- For a proper lower semicontinuous objective on Euclidean space, a point in the raw
limiting subdifferential domain has value `⊤` or satisfies the pointwise KL property
exactly when an admissible desingularizer satisfies the inequality on a neighborhood
within the strict objective-value window. The height `η` may be `⊤`, and the window
is empty when `σ x₀ = ⊤`. -/
theorem eq_top_or_at_iff_exists_strictLevelWindow {d : ℕ} {σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hProper : WithTop.IsProper σ)
    (hLsc : LowerSemicontinuous σ) (hDom : (Subdifferential.limiting (WithBot.some ∘ σ) x₀).Nonempty) :
    (σ x₀ = ⊤ ∨ At σ x₀) ↔
      let f : EuclideanSpace ℝ (Fin d) → EReal := WithBot.some ∘ σ
      ∃ (η : EReal) (U : Set (EuclideanSpace ℝ (Fin d))) (φ : ℝ → ℝ),
        0 < η ∧ U ∈ 𝓝 x₀ ∧ IsDesingularizingOn η φ ∧
          ∀ y ∈ U, f x₀ < f y → f y < f x₀ + η →
            1 ≤ ENNReal.ofReal (deriv φ ((f y).toReal - (f x₀).toReal)) *
              Metric.infEDist 0 (Subdifferential.limiting f y) := by
  by_cases hTop : σ x₀ = ⊤
  · -- At top the strict window contains no points, but the witness must still be admissible.
    have hLiftTop : (WithBot.some ∘ σ) x₀ = (⊤ : EReal) := congrArg WithBot.some hTop
    constructor
    · intro _
      refine ⟨⊤, Set.univ, id, EReal.zero_lt_top, Filter.univ_mem, idDesingularizingAtTop, ?_⟩
      intro y _ hlower _
      exact (not_lt_of_ge (le_top.trans_eq hLiftTop.symm) hlower).elim
    · intro _
      exact Or.inl hTop
  · -- At a finite base point, keep the desingularizer and apply the fixed-witness bridge.
    have hLiftBot : (WithBot.some ∘ σ) x₀ ≠ (⊥ : EReal) := WithBot.coe_ne_bot
    have hLiftFinite : (WithBot.some ∘ σ) x₀ < (⊤ : EReal) :=
      WithBot.coe_lt_coe.mpr (lt_top_iff_ne_top.mpr hTop)
    constructor
    · intro h
      obtain ⟨φ, hφ⟩ := h.resolve_left hTop
      obtain ⟨η, U, hη, hU, hreg, hineq⟩ :=
        (AtWith.strictLevelWindow_iff hLiftBot hLiftFinite).mp hφ
      exact ⟨η, U, φ, hη, hU, hreg, hineq⟩
    · rintro ⟨η, U, φ, hη, hU, hreg, hineq⟩
      exact Or.inr ⟨φ, (AtWith.strictLevelWindow_iff hLiftBot hLiftFinite).mpr
        ⟨η, U, hη, hU, hreg, hineq⟩⟩

/-- A proper lower semicontinuous objective on Euclidean space is a KL function exactly
when every point in its raw limiting subdifferential domain has value `⊤` or satisfies
the pointwise KL property. -/
theorem isKL_iff_on_raw_domain {d : ℕ} {σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ}
    (hProper : WithTop.IsProper σ) (hLsc : LowerSemicontinuous σ) :
    IsKL σ ↔ ∀ x, (Subdifferential.limiting (WithBot.some ∘ σ) x).Nonempty → σ x = ⊤ ∨ At σ x := by
  constructor
  · intro hKL x hDom
    -- A finite objective value makes the guarded and raw domains agree at this point.
    by_cases hTop : σ x = ⊤
    · exact Or.inl hTop
    · refine Or.inr (hKL x ?_)
      rwa [Subdifferential.limitingOnDomain_eq_limiting (lt_top_iff_ne_top.mpr hTop)]
  · rintro h x ⟨v, hv⟩
    -- A guarded subgradient supplies both finiteness and the raw-domain witness.
    obtain ⟨hFinite, hvRaw⟩ := Subdifferential.mem_limitingOnDomain_iff.mp hv
    exact (h x ⟨v, hvRaw⟩).resolve_left hFinite.ne

open Filter Set
open scoped BigOperators

/-- On a nonempty compact set at a common finite level, pointwise KL witnesses give one
desingularizer, one neighborhood radius, and one positive value window. The inequality
holds for nearby finite objective values whose gaps lie in that window. -/
theorem uniformizeAtFiniteLevel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → EReal} {K : Set E} {c : ℝ} (hK : IsCompact K) (hNonempty : K.Nonempty)
    (hLevel : ∀ x ∈ K, F x = (c : EReal)) (hKL : ∀ x ∈ K, ∃ φ, AtWith F x φ) :
    ∃ (ε r : ℝ) (φ : ℝ → ℝ), 0 < ε ∧ 0 < r ∧ IsDesingularizingOn (r : EReal) φ ∧
      ∀ y, F y ≠ ⊥ → F y < ⊤ → Metric.infEDist y K < ENNReal.ofReal ε →
        (F y).toReal - c ∈ Ioo 0 r →
        1 ≤ ENNReal.ofReal (deriv φ ((F y).toReal - c)) *
          Metric.infEDist 0 (Subdifferential.limiting F y) := by
  classical
  -- Select finitely many pointwise neighborhoods whose union contains a whole tube.
  choose φ hφ using fun i : K ↦ hKL i i.property
  choose η U hη hU hAdmissible hBound using fun i ↦ (hφ i).exists_neighborhood
  obtain ⟨T, hCover⟩ := hK.elim_nhds_subcover_nhdsSet'
    (fun x hx ↦ U ⟨x, hx⟩) (fun x hx ↦ hU ⟨x, hx⟩)
  obtain ⟨ε, hε, hTube⟩ := (Metric.hasBasis_nhdsSet_thickening hK).mem_iff.mp hCover
  obtain ⟨anchor, hAnchor⟩ := hNonempty
  obtain ⟨i₀, hi₀, _⟩ := mem_iUnion₂.mp (subset_of_mem_nhdsSet hCover hAnchor)
  -- Lower the cutoff and sum the witnesses on their common interval.
  have hInf : 0 < T.inf η := (Finset.lt_inf_iff EReal.zero_lt_top).mpr fun i _ ↦ hη i
  obtain ⟨r, hrEReal, hrInf⟩ := EReal.exists_between_coe_real hInf
  have hr : 0 < r := EReal.coe_pos.mp hrEReal
  have hCutoff : ∀ i ∈ T, (r : EReal) ≤ η i := fun _ hi ↦ hrInf.le.trans (Finset.inf_le hi)
  have hRestricted : ∀ i ∈ T, IsDesingularizingOn (r : EReal) (φ i) :=
    fun i hi ↦ (hAdmissible i).restrictReal (hCutoff i hi)
  refine ⟨ε, r, fun s ↦ ∑ i ∈ T, φ i s, hε, hr,
    isDesingularizingOn_finsetSum ⟨i₀, hi₀⟩ hRestricted, ?_⟩
  intro y hyBot hyTop hy hs
  obtain ⟨i, hi, hyU⟩ := mem_iUnion₂.mp
    (hTube (Metric.mem_thickening_iff_infEDist_lt.mpr hy))
  -- The covering center has level `c`, and the sum dominates its derivative there.
  have hCenter : (F i).toReal = c := by rw [hLevel i i.property, EReal.toReal_coe]
  let s := (F y).toReal - c
  have hLocalPos : 0 < (F y).toReal - (F i).toReal := by
    rw [hCenter]
    exact hs.1
  have hLocalUpper : (↑((F y).toReal - (F i).toReal) : EReal) < η i := by
    rw [hCenter]
    exact (EReal.coe_lt_coe_iff.mpr hs.2).trans_le (hCutoff i hi)
  have hLocal : 1 ≤ ENNReal.ofReal (deriv (φ i) s) *
      Metric.infEDist 0 (Subdifferential.limiting F y) := by
    simpa only [hCenter] using hBound i y hyU hyBot hyTop
      hLocalPos hLocalUpper
  have hDerivPos j (hj : j ∈ T) : 0 < deriv (φ j) s :=
    (hRestricted j hj).deriv_pos hs.1 (EReal.coe_lt_coe_iff.mpr hs.2)
  have hDeriv : deriv (φ i) s ≤ deriv (fun t ↦ ∑ j ∈ T, φ j t) s := by
    rw [deriv_fun_sum fun j hj ↦ differentiableAt_of_deriv_ne_zero (hDerivPos j hj).ne']
    exact Finset.single_le_sum (fun j hj ↦ (hDerivPos j hj).le) hi
  exact hLocal.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hDeriv) _)

/-- If a proper lower semicontinuous objective on Euclidean space is constant on a compact
set `Ω`, and every point of `Ω` lies in the raw limiting subdifferential domain and has
either value `⊤` or the pointwise KL property, a single admissible desingularizer gives
the KL inequality throughout a uniform neighborhood of `Ω` in the strict objective-value
window. -/
theorem uniformize {d : ℕ} {σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hProper : WithTop.IsProper σ)
    (hLsc : LowerSemicontinuous σ) (hCompact : IsCompact Ω)
    (hConst : ∀ x ∈ Ω, ∀ y ∈ Ω, σ x = σ y)
    (hKL : ∀ x ∈ Ω,
      (Subdifferential.limiting (WithBot.some ∘ σ) x).Nonempty ∧ (σ x = ⊤ ∨ At σ x)) :
    let f : EuclideanSpace ℝ (Fin d) → EReal := WithBot.some ∘ σ
    ∃ (ε : ℝ) (η : EReal) (φ : ℝ → ℝ),
      0 < ε ∧ 0 < η ∧ IsDesingularizingOn η φ ∧
        ∀ x ∈ Ω, ∀ y, Metric.infEDist y Ω < ENNReal.ofReal ε →
          f x < f y → f y < f x + η →
          1 ≤ ENNReal.ofReal (deriv φ ((f y).toReal - (f x).toReal)) *
            Metric.infEDist 0 (Subdifferential.limiting f y) := by
  classical
  intro f
  by_cases hAnchor : ∃ x ∈ Ω, σ x ≠ ⊤
  · -- Constancy identifies the finite reference level at every center.
    obtain ⟨anchor, hAnchorMem, hAnchorFinite⟩ := hAnchor
    let c := (f anchor).toReal
    have hAnchorBot : f anchor ≠ ⊥ := WithBot.coe_ne_bot
    have hAnchorTop : f anchor < ⊤ := WithBot.coe_lt_coe.mpr (lt_top_iff_ne_top.mpr hAnchorFinite)
    have hAnchorLevel : f anchor = (c : EReal) :=
      (EReal.coe_toReal hAnchorTop.ne hAnchorBot).symm
    have hLevel : ∀ x ∈ Ω, f x = (c : EReal) :=
      fun x hx ↦ (congrArg WithBot.some (hConst x hx anchor hAnchorMem)).trans hAnchorLevel
    have hPointKL : ∀ x ∈ Ω, ∃ φ, AtWith f x φ := by
      intro x hx
      have hFinite : σ x ≠ ⊤ := by
        rw [hConst x hx anchor hAnchorMem]
        exact hAnchorFinite
      exact at_iff_exists.mp ((hKL x hx).2.resolve_left hFinite)
    obtain ⟨ε, r, φ, hε, hr, hφ, hUniform⟩ :=
      uniformizeAtFiniteLevel hCompact ⟨anchor, hAnchorMem⟩ hLevel hPointKL
    refine ⟨ε, (r : EReal), φ, hε, EReal.coe_pos.mpr hr, hφ, ?_⟩
    intro x hx y hy hLower hUpper
    have hxBot : f x ≠ ⊥ := WithBot.coe_ne_bot
    have hxTop : f x < ⊤ := hLower.trans (hUpper.trans_le le_top)
    obtain ⟨hyBot, hyTop, hgap, hgapUpper⟩ :=
      (strictLevelWindow_iff_realGap hxBot hxTop).mp ⟨hLower, hUpper⟩
    have hxLevel : (f x).toReal = c := by rw [hLevel x hx, EReal.toReal_coe]
    rw [hxLevel] at hgap hgapUpper ⊢
    exact hUniform y hyBot hyTop hy ⟨hgap, EReal.coe_lt_coe_iff.mp hgapUpper⟩
  · -- With no finite reference value, the strict lower level condition is impossible.
    refine ⟨1, ((1 : ℝ) : EReal), fun s ↦ s, zero_lt_one, EReal.coe_pos.mpr zero_lt_one, ?_, ?_⟩
    · simpa only [one_mul] using
        (IsDesingularizingOn.linear_coe (η := 1) (a := 1) zero_lt_one)
    · intro x hx y _ hLower _
      have hxTop : σ x = ⊤ := not_ne_iff.mp (fun h ↦ hAnchor ⟨x, hx, h⟩)
      have hLiftTop : f x = ⊤ := congrArg WithBot.some hxTop
      exact (not_lt_of_ge (le_top.trans_eq hLiftTop.symm) hLower).elim

end KurdykaLojasiewicz
