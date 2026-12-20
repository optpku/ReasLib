/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.LineSlice
public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.RecessionFunction.FeasibleRay
public import ReasLib.Analysis.Convex.Polyhedral.FiniteGeneration
import ReasLib.Analysis.Convex.RecessionFunction.Sublevel
import ReasLib.Analysis.Convex.RecessionCone.Topology
import ReasLib.Analysis.Convex.Function
import ReasLib.Topology.Semicontinuity.CompactMinimizers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Attainment along affine lines

A ray contained in a nonempty line sublevel of a closed convex function gives a
recession direction. For a polyhedral feasible set, the closed convex indicator
extension of a closed proper convex objective attains its infimum on every affine
line when the objective is bounded below on the feasible set and affine along
every recession ray. The argument handles bounded feasible intervals, half-lines,
and full lines.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 27.
-/

public section

namespace ERealFunction

/-- On a feasible forward ray in a recession direction, a real lower bound forces the affine
slope to vanish. A finite feasible point on the ray minimizes the indicator extension along
the whole line. -/
theorem exists_line_min_of_forward_recession
    {n : ℕ} (h : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (haffine : EveryRecessionDirectionIsAffineAlongRay h)
    (C : Set (Fin n → ℝ)) (hbounded : HasRealLowerBoundOn h C)
    {g : (Fin n → ℝ) → EReal} (hg : g = fun z => h z + extendedIndicator C z)
    (x y : Fin n → ℝ) {s0 : ℝ}
    (hyRec : y ∈ recessionConeEReal h)
    (hs0C : x + s0 • y ∈ C) (hs0Top : h (x + s0 • y) < (⊤ : EReal))
    (hForwardC : ∀ t : ℝ, 0 ≤ t → x + (s0 + t) • y ∈ C) :
    ∃ t : ℝ, g (x + t • y) = ⨅ s : ℝ, g (x + s • y) := by
  rcases haffine y hyRec with ⟨a, ha⟩
  have hs0Dom : x + s0 • y ∈ _root_.effectiveDomain (Set.univ : Set (Fin n → ℝ)) h := by
    rwa [effectiveDomain_univ_eq_effective_domain]
  have hRay (t : ℝ) (ht : 0 ≤ t) : (x + s0 • y) + t • y ∈ C := by
    simpa only [add_smul, add_assoc] using hForwardC t ht
  have hSlopeNonpos : a ≤ 0 :=
    affineSlope_nonpos_of_mem_recessionCone h hproper hyRec hs0Top ha
  have hSlopeNonneg : 0 ≤ a :=
    affineSlope_nonneg_on_feasibleRay h hproper C hRay hs0Top ha hbounded
  have hSlopeZero : a = 0 := le_antisymm hSlopeNonpos hSlopeNonneg
  refine ⟨s0, ?_⟩
  apply le_antisymm
  · -- Compare the chosen finite feasible point to every scalar parameter on the same line.
    refine le_iInf ?_
    intro s
    by_cases hsC : x + s • y ∈ C
    · by_cases hsTop : h (x + s • y) = (⊤ : EReal)
      · simp [hg, hsC, hsTop]
      · have hsDom : x + s • y ∈ _root_.effectiveDomain (Set.univ : Set (Fin n → ℝ)) h := by
          rw [effectiveDomain_univ_eq_effective_domain]
          exact lt_top_iff_ne_top.mpr hsTop
        have hvalueEq : h (x + s • y) = h (x + s0 • y) := by
          by_cases hs_le : s ≤ s0
          · have hstep : 0 ≤ s0 - s := sub_nonneg.mpr hs_le
            have hrewrite : (x + s • y) + (s0 - s) • y = x + s0 • y := by
              ext i
              simp [smul_eq_mul]
              ring
            calc
              h (x + s • y) = h ((x + s • y) + (s0 - s) • y) := by
                rw [ha (x + s • y) hsDom (s0 - s) hstep, hSlopeZero]
                simp
              _ = h (x + s0 • y) := by rw [hrewrite]
          · have hs0_le : s0 ≤ s := le_of_not_ge hs_le
            have hstep : 0 ≤ s - s0 := sub_nonneg.mpr hs0_le
            have hrewrite : (x + s0 • y) + (s - s0) • y = x + s • y := by
              ext i
              simp [smul_eq_mul]
              ring
            calc
              h (x + s • y) = h ((x + s0 • y) + (s - s0) • y) := by rw [hrewrite]
              _ = h (x + s0 • y) := by
                rw [ha (x + s0 • y) hs0Dom (s - s0) hstep, hSlopeZero]
                simp
        have hle : h (x + s0 • y) ≤ h (x + s • y) := by
          rw [hvalueEq]
        simpa [hg, extendedIndicator_of_mem hs0C, extendedIndicator_of_mem hsC] using hle
    · have hsBot : h (x + s • y) ≠ (⊥ : EReal) := hproper.2.2 _ (by simp)
      -- Outside the feasible slice, the indicator contribution is `⊤`.
      simp [hg, hsC, EReal.add_top_of_ne_bot hsBot]
  · -- The global line infimum is always below the value at the chosen feasible parameter.
    exact iInf_le (fun s : ℝ => g (x + s • y)) s0

/-- On a feasible backward ray with recession direction `-y`, the affine slope vanishes under
a real lower bound. A finite feasible point on the ray minimizes the indicator extension along
the whole line. -/
theorem exists_line_min_of_backward_recession
    {n : ℕ} (h : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (haffine : EveryRecessionDirectionIsAffineAlongRay h)
    (C : Set (Fin n → ℝ)) (hbounded : HasRealLowerBoundOn h C)
    {g : (Fin n → ℝ) → EReal} (hg : g = fun z => h z + extendedIndicator C z)
    (x y : Fin n → ℝ) {s0 : ℝ}
    (hyRec : (-y) ∈ recessionConeEReal h)
    (hs0C : x + s0 • y ∈ C) (hs0Top : h (x + s0 • y) < (⊤ : EReal))
    (hBackwardC : ∀ t : ℝ, 0 ≤ t → x + (s0 - t) • y ∈ C) :
    ∃ t : ℝ, g (x + t • y) = ⨅ s : ℝ, g (x + s • y) := by
  have hBackwardC' : ∀ t : ℝ, 0 ≤ t → x + (-s0 + t) • (-y) ∈ C := by
    intro t ht
    simpa only [smul_neg, ← neg_smul, neg_add_rev, neg_neg, sub_eq_add_neg, add_comm]
      using hBackwardC t ht
  obtain ⟨t, ht⟩ :=
    exists_line_min_of_forward_recession h hproper haffine C hbounded hg x (-y)
      (s0 := -s0) hyRec (by simpa using hs0C) (by simpa using hs0Top) hBackwardC'
  refine ⟨-t, ?_⟩
  rw [neg_smul, ← smul_neg t y, ht, iInf_line_neg_direction]

/-- The scalar sublevel set of the restriction of a closed convex function to an affine line
is a closed convex subset of `ℝ`. -/
theorem line_sublevel_closed_convex
    {n : ℕ} {g : (Fin n → ℝ) → EReal} (hgClosed : ClosedConvexFunction g)
    (x y : Fin n → ℝ) (α : ℝ) :
    let S : Set ℝ := {s : ℝ | g (x + s • y) ≤ (α : EReal)}
    IsClosed S ∧ Convex ℝ S := by
  let S : Set ℝ := {s : ℝ | g (x + s • y) ≤ (α : EReal)}
  obtain ⟨hSubClosed, hSubConvex⟩ := sublevel_closed_convex_of_closedConvex hgClosed α
  have hSclosed : IsClosed S := by
    let L : ℝ → Fin n → ℝ := fun s => x + s • y
    have hcont : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    -- The scalar sublevel is the continuous preimage of an ambient closed sublevel set.
    simpa [S, L, realSublevelSet] using hSubClosed.preimage hcont
  have hSconv : Convex ℝ S := by
    intro s hs t ht a b ha hb hab
    have hsSub : x + s • y ∈ realSublevelSet g α := by
      simpa [S, realSublevelSet] using hs
    have htSub : x + t • y ∈ realSublevelSet g α := by
      simpa [S, realSublevelSet] using ht
    have hcomb : a • (x + s • y) + b • (x + t • y) = x + (a • s + b • t) • y := by
      have hb' : b = 1 - a := by
        linarith
      subst b
      ext i
      simp [smul_eq_mul]
      ring
    have hmem :
        a • (x + s • y) + b • (x + t • y) ∈ realSublevelSet g α :=
      hSubConvex hsSub htSub ha hb hab
    -- Convexity of the ambient sublevel set descends to the scalar parameter set.
    change g (x + (a • s + b • t) • y) ≤ (α : EReal)
    rw [← hcomb]
    exact hmem
  exact ⟨hSclosed, hSconv⟩

private theorem mem_of_indicator_extension_le {n : ℕ} {h g : (Fin n → ℝ) → EReal}
    {C : Set (Fin n → ℝ)} (hproper : ProperConvexFunctionOn Set.univ h)
    (hg : g = fun z => h z + extendedIndicator C z) {z : Fin n → ℝ} {α : ℝ}
    (hle : g z ≤ (α : EReal)) : z ∈ C ∧ h z ≤ (α : EReal) := by
  by_cases hz : z ∈ C
  · refine ⟨hz, ?_⟩
    simpa only [hg, extendedIndicator_of_mem hz, add_zero] using hle
  · have hbot := hproper.2.2 z (Set.mem_univ z)
    have htop : (⊤ : EReal) ≤ (α : EReal) := by
      simpa only [hg, extendedIndicator_of_not_mem hz, EReal.add_top_of_ne_bot hbot] using hle
    exact ((EReal.coe_lt_top α).not_ge htop).elim

private theorem jensen_of_proper_of_convex_epigraph {n : ℕ} {h : (Fin n → ℝ) → EReal}
    (hp : IsProperExtendedRealFunction h) (hc : is_convex_function h) : IsConvex h := by
  intro x y a ha ha₁
  change h (a • x + (1 - a) • y) ≤ (a : EReal) * h x + (1 - (a : EReal)) * h y
  rw [← EReal.coe_one, ← EReal.coe_sub]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp
  rcases eq_or_lt_of_le ha₁ with rfl | ha₁'
  · simp
  have hmul_ne_bot (b : ℝ) (hb : 0 ≤ b) (z : Fin n → ℝ) :
      (b : EReal) * h z ≠ ⊥ :=
    (EReal.mul_ne_bot _ _).mpr
      ⟨Or.inl (EReal.coe_ne_bot b), Or.inr (hp.ne_bot z),
        Or.inl (EReal.coe_ne_top b), Or.inl (EReal.coe_nonneg.mpr hb)⟩
  by_cases hx : h x = ⊤
  · rw [hx, EReal.mul_top_of_pos (EReal.coe_pos.mpr ha'),
      EReal.top_add_of_ne_bot (hmul_ne_bot _ (sub_nonneg.mpr ha₁) _)]
    exact le_top
  by_cases hy : h y = ⊤
  · rw [hy, EReal.mul_top_of_pos (EReal.coe_pos.mpr (sub_pos.mpr ha₁')),
      EReal.add_top_of_ne_bot (hmul_ne_bot _ ha _)]
    exact le_top
  exact (convex_epigraph_iff_jensen_on_dom h).mp hc
    (lt_top_iff_ne_top.mpr hx) (lt_top_iff_ne_top.mpr hy) ha' ha₁'

/-- A forward halfline on which the indicator extension `g = h + δ_C` stays below a real
level yields a recession direction of the closed proper convex function `h`. -/
theorem mem_recessionCone_of_line_sublevel_ray
    {n : ℕ} (h : (Fin n → ℝ) → EReal)
    (hclosed : ClosedConvexFunction h)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (C : Set (Fin n → ℝ))
    {g : (Fin n → ℝ) → EReal} (hg : g = fun z => h z + extendedIndicator C z)
    (x y : Fin n → ℝ) (hy : y ≠ 0) (α : ℝ) {s0 : ℝ}
    (hHalfline :
      ∀ t : ℝ, 0 ≤ t → g (x + (s0 + t) • y) ≤ (α : EReal)) :
    y ∈ recessionConeEReal h := by
  let S : Set (Fin n → ℝ) := realSublevelSet h α
  obtain ⟨hSubClosed, hSubConvex⟩ := sublevel_closed_convex_of_closedConvex hclosed α
  have hProper : IsProperExtendedRealFunction h := by
    refine ⟨fun z => hproper.2.2 z (Set.mem_univ z), ?_⟩
    rw [← effectiveDomain_univ_eq_effective_domain]
    exact (nonempty_epigraph_iff_nonempty_effectiveDomain Set.univ h).mp hproper.2.1
  have hConvex : IsConvex h :=
    jensen_of_proper_of_convex_epigraph hProper
      ((convexFunctionOn_univ_iff_is_convex_function h).mp hproper.1)
  have hRay : ∀ t : ℝ, 0 ≤ t → (x + s0 • y) + t • y ∈ S := by
    intro t ht
    have hle := hHalfline t ht
    rw [add_smul, ← add_assoc] at hle
    exact (mem_of_indicator_extension_le hproper hg hle).2
  have hne : S.Nonempty := ⟨x + s0 • y, by simpa using hRay 0 le_rfl⟩
  exact rayRecessionCone_sublevel_subset_recessionConeEReal hProper hConvex hclosed.2 hne
    (halfline_mem_recessionCone hne hSubClosed hSubConvex hRay)

private theorem exists_line_min_of_compact_sublevel
    {n : ℕ} {g : (Fin n → ℝ) → EReal} (hgClosed : ClosedConvexFunction g)
    (x y : Fin n → ℝ) (α : ℝ)
    (hne : {s : ℝ | g (x + s • y) ≤ (α : EReal)}.Nonempty)
    (hcompact : IsCompact {s : ℝ | g (x + s • y) ≤ (α : EReal)}) :
    ∃ t : ℝ, g (x + t • y) = ⨅ s : ℝ, g (x + s • y) := by
  have hcont : Continuous (fun s : ℝ => x + s • y) :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨t, hmin⟩ :=
    ((hgClosed.2.comp hcont).nonempty_isCompact_isMinOn_of_isCompact_sublevel
      (r := (α : EReal)) hne hcompact).1
  exact ⟨t, le_antisymm (le_iInf fun s => hmin (Set.mem_univ s))
    (iInf_le (fun s : ℝ => g (x + s • y)) t)⟩

/-- For a right-ray feasible slice, nonattainment of the line infimum of the indicator
extension forces a scalar sublevel to contain a forward halfline, so `y` is an ambient
recession direction of `h`. -/
theorem mem_recessionCone_of_right_ray_no_min
    {n : ℕ} (h : (Fin n → ℝ) → EReal)
    (hclosed : ClosedConvexFunction h)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (C : Set (Fin n → ℝ))
    {g : (Fin n → ℝ) → EReal} (hg : g = fun z => h z + extendedIndicator C z)
    (hgClosed : ClosedConvexFunction g)
    (x y : Fin n → ℝ) (hy : y ≠ 0)
    (hFinite : ∃ s : ℝ, x + s • y ∈ C ∧ h (x + s • y) < (⊤ : EReal))
    (hSlice :
      let T : Set ℝ := {s : ℝ | x + s • y ∈ C}
      T = Set.Ici (sInf T))
    (hNoMin : ¬ ∃ t : ℝ, g (x + t • y) = ⨅ s : ℝ, g (x + s • y)) :
    y ∈ recessionConeEReal h := by
  obtain ⟨s0, hs0C, hs0Top⟩ := hFinite
  let α : ℝ := (h (x + s0 • y)).toReal
  let S : Set ℝ := {s : ℝ | g (x + s • y) ≤ (α : EReal)}
  have hαeq : (α : EReal) = h (x + s0 • y) :=
    EReal.coe_toReal hs0Top.ne (hproper.2.2 _ (Set.mem_univ _))
  have hs0S : s0 ∈ S := by
    simpa only [hg, extendedIndicator_of_mem hs0C, add_zero, hαeq, Set.mem_ofPred_eq, S] using
      (le_rfl : h (x + s0 • y) ≤ h (x + s0 • y))
  obtain ⟨hSclosed, hSconv⟩ := line_sublevel_closed_convex hgClosed x y α
  change IsClosed S at hSclosed
  change Convex ℝ S at hSconv
  have hForward (b : ℝ) (hRay : Set.Ici b ⊆ S) : y ∈ recessionConeEReal h :=
    mem_recessionCone_of_line_sublevel_ray h hclosed hproper C hg x y hy α
      (s0 := b) fun t ht => hRay (show b ≤ b + t by linarith)
  rcases hSclosed.real_interval_cases_of_convex hSconv with hEmpty | hIcc | hIci | hIic | hUniv
  · rw [hEmpty] at hs0S
    exact hs0S.elim
  · have hcompact : IsCompact S := by
      rw [hIcc]
      exact isCompact_Icc
    exact (hNoMin (exists_line_min_of_compact_sublevel hgClosed x y α ⟨s0, hs0S⟩ hcompact)).elim
  · exact hForward (sInf S) hIci.ge
  · let T : Set ℝ := {s : ℝ | x + s • y ∈ C}
    change T = Set.Ici (sInf T) at hSlice
    let z := min (sSup S) (sInf T - 1)
    have hzS : z ∈ S := hIic.ge (show z ≤ sSup S from min_le_left (sSup S) (sInf T - 1))
    have hzT : z ∈ T := (mem_of_indicator_extension_le hproper hg
      (show g (x + z • y) ≤ (α : EReal) from hzS)).1
    rw [hSlice] at hzT
    have hzLo : sInf T ≤ z := hzT
    have hzHi : z ≤ sInf T - 1 := min_le_right _ _
    linarith
  · exact hForward 0 (by rw [hUniv]; exact Set.subset_univ _)

/-- Let `h` be closed proper convex, affine along its recession rays, and bounded below by a
real constant on `C`, with a closed convex indicator extension. Along a line of nonzero
direction `y` whose feasible scalars form a closed right ray containing a finite point, the
extension attains its infimum over the whole line if `y` lies outside the recession cone of `h`. -/
theorem exists_line_min_of_right_ray_not_recession
    {n : ℕ} (h : (Fin n → ℝ) → EReal)
    (hclosed : ClosedConvexFunction h)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (haffine : EveryRecessionDirectionIsAffineAlongRay h)
    (C : Set (Fin n → ℝ)) (hbounded : HasRealLowerBoundOn h C)
    {g : (Fin n → ℝ) → EReal} (hg : g = fun z => h z + extendedIndicator C z)
    (hgClosed : ClosedConvexFunction g)
    (x y : Fin n → ℝ) (hy : y ≠ 0)
    (hFinite : ∃ s : ℝ, x + s • y ∈ C ∧ h (x + s • y) < (⊤ : EReal))
    (hyNotRec : y ∉ recessionConeEReal h)
    (hSlice :
      let T : Set ℝ := {s : ℝ | x + s • y ∈ C}
      T = Set.Ici (sInf T)) :
    ∃ t : ℝ, g (x + t • y) = ⨅ s : ℝ, g (x + s • y) := by
  by_contra hNoMin
  exact
    hyNotRec
      (mem_recessionCone_of_right_ray_no_min
        (h := h) hclosed hproper C hg hgClosed x y hy hFinite hSlice hNoMin)

/-- The indicator extension attains its line infimum on a left-ray feasible slice with a
finite feasible point when the backward direction is outside the recession cone of `h`. -/
theorem exists_line_min_of_left_ray_not_recession
    {n : ℕ} (h : (Fin n → ℝ) → EReal)
    (hclosed : ClosedConvexFunction h)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (haffine : EveryRecessionDirectionIsAffineAlongRay h)
    (C : Set (Fin n → ℝ)) (hbounded : HasRealLowerBoundOn h C)
    {g : (Fin n → ℝ) → EReal} (hg : g = fun z => h z + extendedIndicator C z)
    (hgClosed : ClosedConvexFunction g)
    (x y : Fin n → ℝ) (hy : y ≠ 0)
    (hFinite : ∃ s : ℝ, x + s • y ∈ C ∧ h (x + s • y) < (⊤ : EReal))
    (hyNotRec : (-y) ∉ recessionConeEReal h)
    (hSlice :
      let T : Set ℝ := {s : ℝ | x + s • y ∈ C}
      T = Set.Iic (sSup T)) :
    ∃ t : ℝ, g (x + t • y) = ⨅ s : ℝ, g (x + s • y) := by
  rcases hFinite with ⟨s0, hs0C, hs0Top⟩
  have hnegY : -y ≠ 0 := by
    intro hneg
    exact hy (neg_eq_zero.mp hneg)
  have hFiniteNeg : ∃ s : ℝ, x + s • (-y) ∈ C ∧ h (x + s • (-y)) < (⊤ : EReal) := by
    refine ⟨-s0, ?_, ?_⟩
    · -- The same feasible point is obtained after flipping both the scalar and the direction.
      have hparam : x + (-s0) • (-y) = x + s0 • y := by
        ext i
        simp [smul_eq_mul]
      simpa [hparam] using hs0C
    · -- The finite-value witness is preserved by that same reparametrization.
      have hparam : x + (-s0) • (-y) = x + s0 • y := by
        ext i
        simp [smul_eq_mul]
      simpa [hparam] using hs0Top
  have hSliceNeg :
      let T : Set ℝ := {s : ℝ | x + s • (-y) ∈ C}
      T = Set.Ici (sInf T) := by
    let T : Set ℝ := {s : ℝ | x + s • y ∈ C}
    let TNeg : Set ℝ := {s : ℝ | x + s • (-y) ∈ C}
    have hSliceT : T = Set.Iic (sSup T) := by
      simpa [T] using hSlice
    have hTNeg :
        TNeg = Set.Ici (-(sSup T)) := by
      ext s
      constructor
      · intro hs
        have hparam : x + s • (-y) = x + (-s) • y := by
          ext i
          simp [smul_eq_mul]
        have hnegMem : -s ∈ T := by
          simpa [T, TNeg, hparam] using hs
        have hnegLe : -s ≤ sSup T := by
          rw [hSliceT] at hnegMem
          exact hnegMem
        change -(sSup T) ≤ s
        linarith
      · intro hs
        have hnegLe : -s ≤ sSup T := by
          change -(sSup T) ≤ s at hs
          linarith
        have hnegMem : -s ∈ T := by
          rw [hSliceT]
          exact hnegLe
        have hparam : x + s • (-y) = x + (-s) • y := by
          ext i
          simp [smul_eq_mul]
        simpa [T, TNeg, hparam] using hnegMem
    -- The reflected left ray is exactly the right ray needed by the previous lemma.
    change TNeg = Set.Ici (sInf TNeg)
    rw [hTNeg, csInf_Ici]
  obtain ⟨tNeg, htNeg⟩ :=
    exists_line_min_of_right_ray_not_recession
      (h := h) hclosed hproper haffine C hbounded hg hgClosed x (-y) hnegY hFiniteNeg hyNotRec
      hSliceNeg
  refine ⟨-tNeg, ?_⟩
  have hparam : x + (-tNeg) • y = x + tNeg • (-y) := by
    ext i
    simp [smul_eq_mul]
  calc
    g (x + (-tNeg) • y) = g (x + tNeg • (-y)) := by rw [hparam]
    _ = ⨅ s : ℝ, g (x + s • (-y)) := htNeg
    _ = ⨅ s : ℝ, g (x + s • y) :=
      iInf_line_neg_direction g x y

/-- On a line with a finite feasible point, nonattainment of the indicator extension
forces a scalar sublevel to be unbounded in at least one direction. Thus either `y` or
`-y` is a recession direction of `h`. -/
theorem mem_recessionCone_or_neg_of_line_no_min
    {n : ℕ} (h : (Fin n → ℝ) → EReal)
    (hclosed : ClosedConvexFunction h)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (C : Set (Fin n → ℝ))
    {g : (Fin n → ℝ) → EReal} (hg : g = fun z => h z + extendedIndicator C z)
    (hgClosed : ClosedConvexFunction g)
    (x y : Fin n → ℝ) (hy : y ≠ 0)
    (hFinite : ∃ s : ℝ, x + s • y ∈ C ∧ h (x + s • y) < (⊤ : EReal))
    (hNoMin : ¬ ∃ t : ℝ, g (x + t • y) = ⨅ s : ℝ, g (x + s • y)) :
    y ∈ recessionConeEReal h ∨ (-y) ∈ recessionConeEReal h := by
  obtain ⟨s0, hs0C, hs0Top⟩ := hFinite
  let α : ℝ := (h (x + s0 • y)).toReal
  let S : Set ℝ := {s : ℝ | g (x + s • y) ≤ (α : EReal)}
  have hαeq : (α : EReal) = h (x + s0 • y) :=
    EReal.coe_toReal hs0Top.ne (hproper.2.2 _ (Set.mem_univ _))
  have hs0S : s0 ∈ S := by
    simpa only [hg, extendedIndicator_of_mem hs0C, add_zero, hαeq, Set.mem_ofPred_eq, S] using
      (le_rfl : h (x + s0 • y) ≤ h (x + s0 • y))
  obtain ⟨hSclosed, hSconv⟩ := line_sublevel_closed_convex hgClosed x y α
  change IsClosed S at hSclosed
  change Convex ℝ S at hSconv
  have hForward (b : ℝ) (hRay : Set.Ici b ⊆ S) : y ∈ recessionConeEReal h :=
    mem_recessionCone_of_line_sublevel_ray h hclosed hproper C hg x y hy α
      (s0 := b) fun t ht => hRay (show b ≤ b + t by linarith)
  rcases hSclosed.real_interval_cases_of_convex hSconv with hEmpty | hIcc | hIci | hIic | hUniv
  · rw [hEmpty] at hs0S
    exact hs0S.elim
  · have hcompact : IsCompact S := by
      rw [hIcc]
      exact isCompact_Icc
    exact (hNoMin (exists_line_min_of_compact_sublevel hgClosed x y α ⟨s0, hs0S⟩ hcompact)).elim
  · exact Or.inl (hForward (sInf S) hIci.ge)
  · -- The backward scalar halfline becomes a forward halfline in direction `-y`.
    apply Or.inr
    refine mem_recessionCone_of_line_sublevel_ray h hclosed hproper C hg x (-y)
      (neg_ne_zero.mpr hy) α (s0 := -sSup S) ?_
    intro t ht
    have htS : sSup S - t ∈ S := hIic.ge (show sSup S - t ≤ sSup S from sub_le_self _ ht)
    have hparam : (-sSup S + t) • (-y) = (sSup S - t) • y := by
      rw [smul_neg, ← neg_smul]
      congr 1
      ring
    rw [hparam]
    exact htS
  · exact Or.inl (hForward 0 (by rw [hUniv]; exact Set.subset_univ _))

/-- Let `h` be closed proper convex, affine along its recession rays, and bounded below by a
real constant on `C`, with a closed convex indicator extension. If the whole line of nonzero
direction `y` is feasible and contains a finite point, the extension attains its line infimum
when both `y` and `-y` lie outside the recession cone of `h`. -/
theorem exists_line_min_of_full_slice_not_recession
    {n : ℕ} (h : (Fin n → ℝ) → EReal)
    (hclosed : ClosedConvexFunction h)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (haffine : EveryRecessionDirectionIsAffineAlongRay h)
    (C : Set (Fin n → ℝ)) (hbounded : HasRealLowerBoundOn h C)
    {g : (Fin n → ℝ) → EReal} (hg : g = fun z => h z + extendedIndicator C z)
    (hgClosed : ClosedConvexFunction g)
    (x y : Fin n → ℝ) (hy : y ≠ 0)
    (hFinite : ∃ s : ℝ, x + s • y ∈ C ∧ h (x + s • y) < (⊤ : EReal))
    (hyNotRec : y ∉ recessionConeEReal h)
    (hyNegNotRec : (-y) ∉ recessionConeEReal h)
    (hSlice :
      let T : Set ℝ := {s : ℝ | x + s • y ∈ C}
      T = Set.univ) :
    ∃ t : ℝ, g (x + t • y) = ⨅ s : ℝ, g (x + s • y) := by
  by_contra hNoMin
  have hRecOr :
      y ∈ recessionConeEReal h ∨ (-y) ∈ recessionConeEReal h :=
    mem_recessionCone_or_neg_of_line_no_min
      (h := h) hclosed hproper C hg hgClosed x y hy hFinite hNoMin
  rcases hRecOr with hyRec | hyNegRec
  · exact hyNotRec hyRec
  · exact hyNegNotRec hyNegRec

/-- A closed convex indicator extension of a proper closed convex objective attains its line
infimum on a scalar slice that is a closed ray or the whole line, provided the slice contains
a finite feasible value, the objective is bounded below on the feasible set, and every
recession direction of the objective has a fixed affine slope along its ray. -/
lemma exists_line_min_of_unbounded_slice
    {n : ℕ} (h : (Fin n → ℝ) → EReal)
    (hclosed : ClosedConvexFunction h)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (haffine : EveryRecessionDirectionIsAffineAlongRay h)
    (C : Set (Fin n → ℝ)) (hbounded : HasRealLowerBoundOn h C)
    {g : (Fin n → ℝ) → EReal} (hg : g = fun z => h z + extendedIndicator C z)
    (hgClosed : ClosedConvexFunction g)
    (x y : Fin n → ℝ) (hy : y ≠ 0)
    (hFinite : ∃ s : ℝ, x + s • y ∈ C ∧ h (x + s • y) < (⊤ : EReal))
    (hSlice :
      let T : Set ℝ := {s : ℝ | x + s • y ∈ C}
      T = Set.Ici (sInf T) ∨ T = Set.Iic (sSup T) ∨ T = Set.univ) :
    ∃ t : ℝ, g (x + t • y) = ⨅ s : ℝ, g (x + s • y) := by
  rcases hFinite with ⟨s0, hs0C, hs0Top⟩
  rcases hSlice with hIci | hIic | hUniv
  · by_cases hyRec : y ∈ recessionConeEReal h
    · -- When `y` is already a recession direction of `h`, the affine-on-rays hypothesis forces a
      -- zero slope, so the chosen feasible finite point minimizes the whole forward slice.
      have hForwardC : ∀ t : ℝ, 0 ≤ t → x + (s0 + t) • y ∈ C := by
        intro t ht
        let T : Set ℝ := {s : ℝ | x + s • y ∈ C}
        have hIciT : T = Set.Ici (sInf T) := by
          simpa [T] using hIci
        have hs0T : s0 ∈ T := by
          simpa [T] using hs0C
        have hs0ge : sInf T ≤ s0 := by
          rw [hIciT] at hs0T
          exact hs0T
        have hsT : s0 + t ∈ T := by
          rw [hIciT]
          change sInf T ≤ s0 + t
          linarith
        simpa [T] using hsT
      exact
        exists_line_min_of_forward_recession
          (h := h) hproper haffine C hbounded hg x y hyRec hs0C hs0Top hForwardC
    · exact
        exists_line_min_of_right_ray_not_recession
          (h := h) hclosed hproper haffine C hbounded hg hgClosed x y hy
          ⟨s0, hs0C, hs0Top⟩ hyRec hIci
  · by_cases hyRec : (-y) ∈ recessionConeEReal h
    · -- The left-ray branch is symmetric after flipping the direction to `-y`.
      have hBackwardC : ∀ t : ℝ, 0 ≤ t → x + (s0 - t) • y ∈ C := by
        intro t ht
        let T : Set ℝ := {s : ℝ | x + s • y ∈ C}
        have hIicT : T = Set.Iic (sSup T) := by
          simpa [T] using hIic
        have hs0T : s0 ∈ T := by
          simpa [T] using hs0C
        have hs0le : s0 ≤ sSup T := by
          rw [hIicT] at hs0T
          exact hs0T
        have hsT : s0 - t ∈ T := by
          rw [hIicT]
          change s0 - t ≤ sSup T
          linarith
        simpa [T] using hsT
      exact
        exists_line_min_of_backward_recession
          (h := h) hproper haffine C hbounded hg x y hyRec hs0C hs0Top hBackwardC
    · exact
        exists_line_min_of_left_ray_not_recession
          (h := h) hclosed hproper haffine C hbounded hg hgClosed x y hy
          ⟨s0, hs0C, hs0Top⟩ hyRec hIic
  · by_cases hyRec : y ∈ recessionConeEReal h
    · -- On the full line, a forward recession direction again forces a zero affine slope.
      have hForwardC : ∀ t : ℝ, 0 ≤ t → x + (s0 + t) • y ∈ C := by
        intro t _ht
        let T : Set ℝ := {s : ℝ | x + s • y ∈ C}
        have hUnivT : T = Set.univ := by
          simpa [T] using hUniv
        have hsT : s0 + t ∈ T := by
          rw [hUnivT]
          simp
        simpa [T] using hsT
      exact
        exists_line_min_of_forward_recession
          (h := h) hproper haffine C hbounded hg x y hyRec hs0C hs0Top hForwardC
    · by_cases hyNegRec : (-y) ∈ recessionConeEReal h
      · -- The symmetric full-line branch uses the backward ray from the same finite point.
        have hBackwardC : ∀ t : ℝ, 0 ≤ t → x + (s0 - t) • y ∈ C := by
          intro t _ht
          let T : Set ℝ := {s : ℝ | x + s • y ∈ C}
          have hUnivT : T = Set.univ := by
            simpa [T] using hUniv
          have hsT : s0 - t ∈ T := by
            rw [hUnivT]
            simp
          simpa [T] using hsT
        exact
          exists_line_min_of_backward_recession
            (h := h) hproper haffine C hbounded hg x y hyNegRec hs0C hs0Top hBackwardC
      · -- What remains is the genuinely scalar full-line case with no ambient recession data.
        exact
          exists_line_min_of_full_slice_not_recession
            (h := h) hclosed hproper haffine C hbounded hg hgClosed x y hy
            ⟨s0, hs0C, hs0Top⟩ hyRec
            hyNegRec hUniv

private theorem scalar_feasible_interval_cases
    {n : ℕ} {C : Set (Fin n → ℝ)} (hCpoly : IsPolyhedralConvexSet n C)
    (x y : Fin n → ℝ) :
    let T : Set ℝ := {s : ℝ | x + s • y ∈ C}
    IsClosed T ∧ Convex ℝ T ∧
      (T = ∅ ∨ T = Set.Icc (sInf T) (sSup T) ∨ T = Set.Ici (sInf T) ∨
        T = Set.Iic (sSup T) ∨ T = Set.univ) := by
  let T : Set ℝ := {s : ℝ | x + s • y ∈ C}
  have hCclosed := hCpoly.closed_finite_faces.1
  have hCconv := hCpoly.convex
  have hTclosed : IsClosed T := by
    let L : ℝ → Fin n → ℝ := fun s => x + s • y
    have hcont : Continuous L := by
      exact continuous_const.add (continuous_id.smul continuous_const)
    -- The line slice is the continuous preimage of the closed feasible set.
    change IsClosed (L ⁻¹' C)
    exact hCclosed.preimage hcont
  have hTconv : Convex ℝ T := by
    intro s hs t ht a b ha hb hab
    have hsC : x + s • y ∈ C := hs
    have htC : x + t • y ∈ C := ht
    have hcomb : a • (x + s • y) + b • (x + t • y) = x + (a • s + b • t) • y := by
      have hb' : b = 1 - a := by
        linarith
      subst b
      ext i
      simp [smul_eq_mul]
      ring
    have hmem : a • (x + s • y) + b • (x + t • y) ∈ C := hCconv hsC htC ha hb hab
    -- Convexity of `C` along the ambient line gives convexity of the scalar slice.
    change x + (a • s + b • t) • y ∈ C
    rw [← hcomb]
    exact hmem
  exact ⟨hTclosed, hTconv, hTclosed.real_interval_cases_of_convex hTconv⟩

private theorem line_min_of_no_finite_feasible_value
    {n : ℕ} (h : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (C : Set (Fin n → ℝ))
    {g : (Fin n → ℝ) → EReal} (hg : g = fun z => h z + extendedIndicator C z)
    (x y : Fin n → ℝ)
    (hNoFinite : ¬ ∃ s : ℝ, x + s • y ∈ C ∧ h (x + s • y) < (⊤ : EReal)) :
    ∃ t : ℝ, g (x + t • y) = ⨅ s : ℝ, g (x + s • y) := by
  have hlineTop : ∀ s : ℝ, g (x + s • y) = (⊤ : EReal) := by
    intro s
    by_cases hsC : x + s • y ∈ C
    · -- On feasible points, the absence of finite values forces `h = ⊤`.
      have hsTop : h (x + s • y) = (⊤ : EReal) := by
        by_contra hsNotTop
        apply hNoFinite
        exact ⟨s, hsC, lt_top_iff_ne_top.mpr hsNotTop⟩
      simp [hg, extendedIndicator_of_mem hsC, hsTop]
    · -- Off the feasible slice, the indicator term is `⊤`, so the sum is `⊤`.
      have hsBot : h (x + s • y) ≠ (⊥ : EReal) := hproper.2.2 _ (by simp)
      simp [hg, extendedIndicator_of_not_mem hsC, hsBot]
  refine ⟨0, ?_⟩
  apply le_antisymm
  · -- Since every value on the line is `⊤`, the chosen point is below the line infimum.
    refine le_iInf ?_
    intro s
    simp [hlineTop s]
  · -- The converse inequality is the universal bound `inf ≤ value at 0`.
    simpa [hlineTop 0] using (iInf_le (fun s : ℝ => g (x + s • y)) 0)

private theorem line_min_of_compact_feasible_interval
    {n : ℕ} (h : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (C : Set (Fin n → ℝ))
    {g : (Fin n → ℝ) → EReal} (hg : g = fun z => h z + extendedIndicator C z)
    (hgClosed : ClosedConvexFunction g)
    (x y : Fin n → ℝ) {a b : ℝ}
    (hT : {s : ℝ | x + s • y ∈ C} = Set.Icc a b)
    (hFinite : ∃ s : ℝ, x + s • y ∈ C ∧ h (x + s • y) < (⊤ : EReal)) :
    ∃ t : ℝ, g (x + t • y) = ⨅ s : ℝ, g (x + s • y) := by
  let φ : ℝ → EReal := fun s => g (x + s • y)
  rcases hFinite with ⟨s0, hs0C, hs0Top⟩
  have hs0Icc : s0 ∈ Set.Icc a b := by
    have hs0T : s0 ∈ {s : ℝ | x + s • y ∈ C} := by
      simpa using hs0C
    rw [hT] at hs0T
    exact hs0T
  have hφlsc : LowerSemicontinuous φ := by
    let L : ℝ → Fin n → ℝ := fun s => x + s • y
    have hcont : Continuous L := by
      exact continuous_const.add (continuous_id.smul continuous_const)
    -- Restrict lower semicontinuity of `g` along the continuous affine line map.
    change LowerSemicontinuous (g ∘ L)
    exact hgClosed.2.comp hcont
  apply isCompact_Icc.exists_eq_iInf_of_eq_top_off ⟨s0, hs0Icc⟩ (hφlsc.lowerSemicontinuousOn _)
  intro s hs
  have hsC : x + s • y ∉ C := by
    intro hmem
    exact hs (hT ▸ (show s ∈ {s : ℝ | x + s • y ∈ C} from hmem))
  have hsBot : h (x + s • y) ≠ (⊥ : EReal) := hproper.2.2 _ (by simp)
  simp [φ, hg, extendedIndicator_of_not_mem hsC, hsBot]

/-- The closed convex indicator extension to a polyhedral feasible set of a closed proper
convex objective attains its infimum on every affine line if the objective is bounded below
on the set and is affine along every recession ray. -/
lemma indicator_extension_has_linewise_min
    {n : ℕ} (h : (Fin n → ℝ) → EReal)
    (hclosed : ClosedConvexFunction h)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (haffine : EveryRecessionDirectionIsAffineAlongRay h)
    (C : Set (Fin n → ℝ))
    (hCpoly : IsPolyhedralConvexSet n C)
    (hbounded : HasRealLowerBoundOn h C)
    {g : (Fin n → ℝ) → EReal} (hg : g = fun z => h z + extendedIndicator C z)
    (hgClosed : ClosedConvexFunction g) :
    ∀ x y : Fin n → ℝ, y ≠ 0 →
      ∃ t : ℝ, g (x + t • y) = ⨅ s : ℝ, g (x + s • y) := by
  intro x y hy
  by_cases hFinite : ∃ s : ℝ, x + s • y ∈ C ∧ h (x + s • y) < (⊤ : EReal)
  · let T : Set ℝ := {s : ℝ | x + s • y ∈ C}
    have hTcases :
        IsClosed T ∧ Convex ℝ T ∧
          (T = ∅ ∨ T = Set.Icc (sInf T) (sSup T) ∨ T = Set.Ici (sInf T) ∨
            T = Set.Iic (sSup T) ∨ T = Set.univ) := by
      simpa [T] using
        scalar_feasible_interval_cases (C := C) hCpoly x y
    rcases hTcases with ⟨_hTclosed, _hTconv, hTcases'⟩
    rcases hTcases' with hEmpty | hIcc | hIci | hIic | hUniv
    · -- A finite feasible point rules out the empty slice.
      exfalso
      rcases hFinite with ⟨s, hsC, _hsTop⟩
      have hsT : s ∈ T := by simpa [T] using hsC
      simpa [hEmpty] using hsT
    · -- The bounded slice is handled by compact minimization on the interval.
      exact
        line_min_of_compact_feasible_interval
          (h := h) hproper C hg hgClosed x y hIcc hFinite
    · -- The right-ray case is delegated to the dedicated one-dimensional bridge.
      exact
        exists_line_min_of_unbounded_slice
          (h := h) hclosed hproper haffine C hbounded hg hgClosed x y hy hFinite
          (by simpa [T] using (Or.inl hIci))
    · -- The left-ray case is the symmetric unbounded slice branch.
      exact
        exists_line_min_of_unbounded_slice
          (h := h) hclosed hproper haffine C hbounded hg hgClosed x y hy hFinite
          (by simpa [T] using (Or.inr (Or.inl hIic)))
    · -- The full-line case is the final unbounded branch.
      exact
        exists_line_min_of_unbounded_slice
          (h := h) hclosed hproper haffine C hbounded hg hgClosed x y hy hFinite
          (by simpa [T] using (Or.inr (Or.inr hUniv)))
  · -- If the line contains no feasible finite point, the line infimum is attained trivially.
    exact
      line_min_of_no_finite_feasible_value
        (h := h) hproper C hg x y hFinite

end ERealFunction
