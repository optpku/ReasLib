/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.AffineMinorant.Envelope
import ReasLib.Analysis.InnerProductSpace.Halfspace
import ReasLib.Analysis.Normed.StrongDual
import Mathlib.Analysis.LocallyConvex.Separation
public import ReasLib.Analysis.Convex.AffineMinorant
public import ReasLib.Analysis.Convex.ProperFunctionOn
public import ReasLib.LinearAlgebra.Matrix.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# Affine lower bounds for proper convex functions

A proper extended-real convex function on a finite real coordinate space admits a
global affine lower bound. At an intrinsic interior point of the effective domain,
a touching minorant separates a point of lower height from the closed epigraph.
For a closed proper convex function, each point strictly below the function is
strictly separated by an affine minorant. This gives equality with the
`clConv` envelope.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 12.
-/

public section

open scoped Matrix

private theorem exists_affineMinorant_touch_proper {n : Nat}
    {f : (Fin n → ℝ) → EReal} (hf : ProperConvexFunctionOn Set.univ f)
    {x0 : Fin n → ℝ} (hx0 : x0 ∈ intrinsicInterior ℝ (effectiveDomain Set.univ f)) :
    ∃ a : (Fin n → ℝ) →ᵃ[ℝ] ℝ, (∀ x, (a x : EReal) ≤ f x) ∧ a x0 = (f x0).toReal := by
  obtain ⟨a, hminor, htouch⟩ :=
    ConvexOn.exists_affineMinorant_touch_of_mem_intrinsicInterior hx0
      (convexOn_toReal_effectiveDomain hf)
  refine ⟨a, fun x => ?_, htouch⟩
  by_cases hx : x ∈ effectiveDomain Set.univ f
  · have hfinite := (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite _ f).mp hf
    obtain ⟨hbot, htop⟩ := hfinite.2.2 x hx
    calc
      (a x : EReal) ≤ ((f x).toReal : EReal) := EReal.coe_le_coe_iff.mpr (hminor x hx)
      _ = f x := EReal.coe_toReal htop hbot
  · have htop : f x = ⊤ := by
      by_contra hne
      exact hx (by simpa [effectiveDomain_eq] using (lt_top_iff_ne_top.mpr hne))
    rw [htop]
    exact le_top

/-- At an intrinsic interior point `x0` of the effective domain of a proper convex function
with finite value `r0`, the point `(x0, r0 - 1)` lies outside the closure of its epigraph. -/
lemma point_below_not_mem_closure_epigraph_of_mem_intrinsicInterior {n : Nat}
    {f : (Fin n → Real) → EReal} (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    {x0 : Fin n → Real} {r0 : Real}
    (hx0 : x0 ∈ intrinsicInterior ℝ (effectiveDomain (Set.univ : Set (Fin n → Real)) f))
    (hr0 : f x0 = (r0 : EReal)) :
    ((x0, r0 - 1) : (Fin n → Real) × Real) ∉
      closure (epigraph (Set.univ : Set (Fin n → Real)) f) := by
  obtain ⟨a, hminor, htouch⟩ := exists_affineMinorant_touch_proper hf hx0
  let A : Set ((Fin n → ℝ) × ℝ) := {p | a p.1 ≤ p.2}
  have hAclosed : IsClosed A :=
    isClosed_le (a.continuous_of_finiteDimensional.comp continuous_fst) continuous_snd
  have hsub : epigraph Set.univ f ⊆ A := by
    rintro ⟨x, μ⟩ hp
    exact EReal.coe_le_coe_iff.mp ((hminor x).trans (mem_epigraph_univ_iff.mp hp))
  intro hp
  have hle : a x0 ≤ r0 - 1 := closure_minimal hsub hAclosed hp
  rw [htouch, hr0, EReal.toReal_coe] at hle
  linarith

/-- A proper convex function on a finite real coordinate space has a global affine lower
bound of the form `x ⬝ᵥ b - β`. -/
theorem properConvexFunctionOn_exists_linear_lowerBound {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    ∃ (b : Fin n → Real) (β : Real),
      ∀ x : Fin n → Real, f x ≥ ((x ⬝ᵥ b - β : Real) : EReal) := by
  have hconv := convexOn_toReal_effectiveDomain hf
  obtain ⟨x0, hx0⟩ :=
    (intrinsicInterior_nonempty hconv.1).mpr (properConvexFunctionOn_effectiveDomain_nonempty hf)
  obtain ⟨a, hminor, _⟩ := exists_affineMinorant_touch_proper hf hx0
  obtain ⟨b, hb⟩ := linearMap_exists_dotProduct_representation a.linear
  refine ⟨b, -(a 0), fun x => ?_⟩
  have hform : a x = x ⬝ᵥ b - -(a 0) := by
    simpa only [Pi.add_apply, sub_neg_eq_add, hb x] using congrFun a.decomp x
  rw [← hform]
  exact hminor x

/-- Supporting affine minorant for a closed proper convex `EReal`-valued function:
if `(μ0 : EReal) < f x0`, then there is an affine `h` with `h ≤ f` and `μ0 < h x0`. -/
lemma exists_affineMap_strictly_above_below_point_ereal {n : Nat} {f : (Fin n → Real) → EReal}
    (hf_closed : LowerSemicontinuous f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    ∀ (x0 : Fin n → Real) (μ0 : Real), ((μ0 : EReal) < f x0) →
      ∃ h : AffineMap ℝ (Fin n → Real) Real,
        (∀ y : Fin n → Real, (h y : EReal) ≤ f y) ∧ μ0 < h x0 := by
  classical
  intro x0 μ0 hμ0
  let C : Set ((Fin n → Real) × Real) := epigraph (S := (Set.univ : Set (Fin n → Real))) f
  have hC_conv : Convex ℝ C := hf_proper.1
  have hC_closed : IsClosed C := isClosed_epigraph_univ_of_lowerSemicontinuous (hf := hf_closed)
  have hx0 : ((x0, μ0) : (Fin n → Real) × Real) ∉ C := by
    intro hx0
    have : f x0 ≤ (μ0 : EReal) := (mem_epigraph_univ_iff (f := f)).1 hx0
    exact (not_le_of_gt hμ0) this
  obtain ⟨l, u, hl, hu⟩ :=
    geometric_hahn_banach_closed_point (E := (Fin n → Real) × ℝ) (s := C) (x := (x0, μ0))
      hC_conv hC_closed hx0
  let H : Set ((Fin n → Real) × Real) := {p : (Fin n → Real) × Real | l p ≤ u}
  have hC_sub_H : C ⊆ H := by
    intro p hp
    have hp' : l p < u := hl p hp
    exact le_of_lt hp'
  have hx0_not_H : ((x0, μ0) : (Fin n → Real) × Real) ∉ H := by
    intro hxH
    exact (lt_irrefl u) (lt_of_lt_of_le hu hxH)
  -- Represent `l` as `p ↦ ⟪p.1, b⟫ + p.2 * t`.
  let t : Real := l ((0 : Fin n → Real), (1 : Real))
  let φ : (Fin n → Real) →ₗ[ℝ] Real := l.toLinearMap.comp (LinearMap.inl ℝ (Fin n → Real) ℝ)
  rcases linearMap_exists_dotProduct_representation (φ := φ) with ⟨b, hb⟩
  have hl_repr : ∀ p : (Fin n → Real) × Real, l p = p.1 ⬝ᵥ b + p.2 * t := by
    rintro ⟨x, μ⟩
    have hprod := strongDual_apply_prod (l := l) (x := x) (μ := μ)
    have hx0 : l (x, (0 : Real)) = φ x := by
      -- `φ x = l (x, 0)`.
      simp [φ]
    -- `l (x, μ) = l (x, 0) + μ * t`.
    simpa [t, hx0, hb x, add_comm, add_left_comm, add_assoc] using hprod
  have hH_repr :
      ∃ (bH : Fin n → Real) (tH βH : Real),
        (bH ≠ 0 ∨ tH ≠ 0) ∧
          H = {p : (Fin n → Real) × Real | p.1 ⬝ᵥ bH + p.2 * tH ≤ βH} := by
    refine ⟨b, t, u, ?_, ?_⟩
    · by_contra hzero
      push Not at hzero
      rcases hzero with ⟨hb0, ht0⟩
      -- If `b = 0` and `t = 0`, then `l = 0`, so `H` is either empty or all of space.
      have hl0 : ∀ p : (Fin n → Real) × Real, l p = 0 := by
        intro p
        simp [hl_repr p, hb0, ht0]
      have hu0 : u < 0 := by simpa [hl0 ((x0, μ0) : (Fin n → Real) × Real)] using hu
      have hempty : H = (∅ : Set ((Fin n → Real) × Real)) := by
        ext p
        constructor
        · intro hp
          have : (0 : Real) ≤ u := by simpa [H, hl0 p] using hp
          exact (not_lt_of_ge this) hu0
        · intro hp
          cases hp
      have : (C : Set ((Fin n → Real) × Real)).Nonempty := hf_proper.2.1
      rcases this with ⟨p, hp⟩
      have : p ∈ H := hC_sub_H hp
      simp [hempty] at this
    · ext p
      simp [H, hl_repr p]
  have htricho :=
    (closedHalfSpace_trichotomy (n := n) (H := H) hH_repr)
  have hH_types : IsVerticalHalfSpace n H ∨ IsUpperHalfSpace n H ∨ IsLowerHalfSpace n H :=
    htricho.1
  -- Rule out the lower half-space case using the upward-closedness of the epigraph.
  cases hH_types with
  | inl hV =>
      rcases hV with ⟨bV, βV, hbV, hHV⟩
      -- Use a global affine lower bound for `f` and tilt it using the strict inequality at `x0`.
      obtain ⟨b0, β0, hb0⟩ :=
        properConvexFunctionOn_exists_linear_lowerBound (n := n) (f := f) hf_proper
      -- The affine map `g(x) = ⟪x,b0⟫ - β0` is a global minorant of `f`.
      let φ0 : (Fin n → Real) →ₗ[ℝ] Real :=
        { toFun := fun y => y ⬝ᵥ b0
          map_add' := by
            intro y z
            simp [dotProduct_comm, dotProduct_add]
          map_smul' := by
            intro c y
            simp [dotProduct_comm, dotProduct_smul, smul_eq_mul] }
      let g : AffineMap ℝ (Fin n → Real) Real :=
        φ0.toAffineMap + AffineMap.const ℝ (Fin n → Real) (-β0)
      have hg_le : ∀ y : Fin n → Real, (g y : EReal) ≤ f y := by
        intro y
        have : f y ≥ ((y ⬝ᵥ b0 - β0 : Real) : EReal) := hb0 y
        simpa [g, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using! this
      -- From `x0 ∉ H` we get the strict inequality `βV < ⟪x0,bV⟫`.
      have hx0_gt : βV < x0 ⬝ᵥ bV := by
        have : ((x0, μ0) : (Fin n → Real) × Real) ∉ {p : (Fin n → Real) × Real | p.1 ⬝ᵥ bV ≤ βV} := by
          simpa [H, hHV] using hx0_not_H
        have : ¬ x0 ⬝ᵥ bV ≤ βV := by
          simpa [Set.mem_ofPred_eq] using this
        exact lt_of_not_ge this
      have hδpos : 0 < x0 ⬝ᵥ bV - βV := sub_pos.2 hx0_gt
      let s : Real := (|μ0 - g x0| + 1) / (x0 ⬝ᵥ bV - βV)
      -- The affine map `v(x) = ⟪x,bV⟫ - βV`.
      let φV : (Fin n → Real) →ₗ[ℝ] Real :=
        { toFun := fun y => y ⬝ᵥ bV
          map_add' := by
            intro y z
            simp [dotProduct_comm, dotProduct_add]
          map_smul' := by
            intro c y
            simp [dotProduct_comm, dotProduct_smul, smul_eq_mul] }
      let v : AffineMap ℝ (Fin n → Real) Real :=
        φV.toAffineMap + AffineMap.const ℝ (Fin n → Real) (-βV)
      let h : AffineMap ℝ (Fin n → Real) Real := g + s • v
      have hv_le : ∀ y : Fin n → Real, f y ≠ (⊤ : EReal) → y ⬝ᵥ bV ≤ βV := by
        intro y hy_top
        have hy_bot : f y ≠ (⊥ : EReal) := hf_proper.2.2 y (by simp)
        set r : Real := (f y).toReal
        have hr : f y = (r : EReal) := by
          simpa [r] using (EReal.coe_toReal (x := f y) hy_top hy_bot).symm
        have hyC : ((y, r) : (Fin n → Real) × Real) ∈ C :=
          (mem_epigraph_univ_iff (f := f)).2 (by simp [hr])
        have hyH : ((y, r) : (Fin n → Real) × Real) ∈ H := hC_sub_H hyC
        have : ((y, r) : (Fin n → Real) × Real) ∈ {p : (Fin n → Real) × Real | p.1 ⬝ᵥ bV ≤ βV} := by
          simpa [H, hHV] using hyH
        simpa [Set.mem_ofPred_eq] using this
      have hh_le : ∀ y : Fin n → Real, (h y : EReal) ≤ f y := by
        intro y
        by_cases hy_top : f y = ⊤
        · simp [hy_top]
        · have hyineq : y ⬝ᵥ bV - βV ≤ 0 := by
            have : y ⬝ᵥ bV ≤ βV := hv_le (y := y) hy_top
            linarith
          have hs_nonneg : 0 ≤ s := by
            have : 0 ≤ |μ0 - g x0| + 1 := by
              have : 0 ≤ |μ0 - g x0| := abs_nonneg _
              linarith
            exact div_nonneg this (le_of_lt hδpos)
          have haux : h y ≤ g y := by
            have hvy : v y = y ⬝ᵥ bV - βV := by
              -- Reduce by definitional unfolding; avoid `simp` timeouts.
              rw [sub_eq_add_neg]
              dsimp [v, φV]
            have hhy : h y = g y + s * (y ⬝ᵥ bV - βV) := by
              -- `h = g + s • v`, so evaluate pointwise and use `hvy`.
              dsimp [h]
              change g y + s * v y = g y + s * (y ⬝ᵥ bV - βV)
              simp [hvy]
            -- Since `y ⬝ᵥ bV - βV ≤ 0` and `0 ≤ s`, the extra term is nonpositive.
            have hmul : s * (y ⬝ᵥ bV - βV) ≤ 0 := by
              have : s * (y ⬝ᵥ bV - βV) ≤ s * 0 :=
                mul_le_mul_of_nonneg_left hyineq hs_nonneg
              simpa using this
            have h' : g y + s * (y ⬝ᵥ bV - βV) ≤ g y + 0 := add_le_add_right hmul (g y)
            have : g y + s * (y ⬝ᵥ bV - βV) ≤ g y := by simpa using h'
            simpa [hhy] using this
          -- Convert `h y ≤ g y` to `EReal` and use `g ≤ f`.
          have : (h y : EReal) ≤ (g y : EReal) := by
            exact (EReal.coe_le_coe_iff.2 haux)
          exact le_trans this (hg_le y)
      have hμ0 : μ0 < h x0 := by
        have hδne : x0 ⬝ᵥ bV - βV ≠ 0 := ne_of_gt hδpos
        have hsδ :
            s * (x0 ⬝ᵥ bV - βV) = |μ0 - g x0| + 1 := by
          -- `s = (|μ0 - g x0| + 1) / (x0 ⬝ᵥ bV - βV)`.
          dsimp [s]
          -- `(A / δ) * δ = A` for `δ ≠ 0`.
          calc
            (|μ0 - g x0| + 1) / (x0 ⬝ᵥ bV - βV) * (x0 ⬝ᵥ bV - βV) =
                (|μ0 - g x0| + 1) * (x0 ⬝ᵥ bV - βV) / (x0 ⬝ᵥ bV - βV) := by
                  simpa using
                    (div_mul_eq_mul_div (|μ0 - g x0| + 1) (x0 ⬝ᵥ bV - βV) (x0 ⬝ᵥ bV - βV))
            _ = |μ0 - g x0| + 1 := by
                  simpa using (mul_div_cancel_right₀ (|μ0 - g x0| + 1) hδne)
        have hle_abs : μ0 - g x0 ≤ |μ0 - g x0| := le_abs_self _
        have hle : μ0 ≤ g x0 + |μ0 - g x0| := by linarith
        have hlt : μ0 < g x0 + (|μ0 - g x0| + 1) := by linarith
        -- Expand `h x0` as `g x0 + s * (x0 ⬝ᵥ bV - βV)`.
        have hvx0 : v x0 = x0 ⬝ᵥ bV - βV := by
          rw [sub_eq_add_neg]
          dsimp [v, φV]
        have hx0 :
            h x0 = g x0 + (|μ0 - g x0| + 1) := by
          -- Expand `h x0 = g x0 + s * v x0` and then rewrite using `hvx0` and `hsδ`.
          have hx0' : h x0 = g x0 + s * v x0 := by
            dsimp [h]
          calc
            h x0 = g x0 + s * v x0 := hx0'
            _ = g x0 + s * (x0 ⬝ᵥ bV - βV) := by simp [hvx0]
            _ = g x0 + (|μ0 - g x0| + 1) := by simp [hsδ]
        -- Now `μ0 < h x0`.
        simpa [hx0] using hlt
      refine ⟨h, hh_le, hμ0⟩
  | inr hUorL =>
      cases hUorL with
      | inl hU =>
          rcases hU with ⟨bU, βU, hHU⟩
          -- The affine map `h(x) = ⟪x,bU⟫ - βU` comes from the upper half-space.
          let φU : (Fin n → Real) →ₗ[ℝ] Real :=
            { toFun := fun y => y ⬝ᵥ bU
              map_add' := by
                intro y z
                simp [dotProduct_comm, dotProduct_add]
              map_smul' := by
                intro c y
                simp [dotProduct_comm, dotProduct_smul, smul_eq_mul] }
          let h : AffineMap ℝ (Fin n → Real) Real :=
            φU.toAffineMap + AffineMap.const ℝ (Fin n → Real) (-βU)
          have hμ0' : μ0 < h x0 := by
            have : ((x0, μ0) : (Fin n → Real) × Real) ∉ {p : (Fin n → Real) × Real | p.2 ≥ p.1 ⬝ᵥ bU - βU} := by
              simpa [H, hHU] using hx0_not_H
            have : ¬ (μ0 ≥ x0 ⬝ᵥ bU - βU) := by
              simpa [Set.mem_ofPred_eq] using this
            have : μ0 < x0 ⬝ᵥ bU - βU := lt_of_not_ge this
            have hx0 : h x0 = x0 ⬝ᵥ bU - βU := by
              rw [sub_eq_add_neg]
              dsimp [h, φU]
            simpa [hx0] using this
          have hh : ∀ y : Fin n → Real, (h y : EReal) ≤ f y := by
            intro y
            by_cases hy_top : f y = ⊤
            · simp [hy_top]
            · have hy_bot : f y ≠ (⊥ : EReal) := hf_proper.2.2 y (by simp)
              set r : Real := (f y).toReal
              have hr : f y = (r : EReal) := by
                simpa [r] using (EReal.coe_toReal (x := f y) hy_top hy_bot).symm
              have hyC : ((y, r) : (Fin n → Real) × Real) ∈ C :=
                (mem_epigraph_univ_iff (f := f)).2 (by simp [hr])
              have hyH : ((y, r) : (Fin n → Real) × Real) ∈ H := hC_sub_H hyC
              have : ((y, r) : (Fin n → Real) × Real) ∈ {p : (Fin n → Real) × Real | p.2 ≥ p.1 ⬝ᵥ bU - βU} := by
                simpa [H, hHU] using hyH
              have hyr : r ≥ y ⬝ᵥ bU - βU := by
                simpa [Set.mem_ofPred_eq] using this
              have : (h y : EReal) ≤ (r : EReal) := by
                exact (EReal.coe_le_coe_iff.2 hyr)
              simpa [hr] using this
          refine ⟨h, hh, hμ0'⟩
      | inr hL =>
          rcases hL with ⟨bL, βL, hHL⟩
          -- Lower half-spaces cannot contain a nonempty epigraph (which is upward closed).
          rcases properConvexFunctionOn_exists_finite_point (n := n) (f := f) hf_proper with
            ⟨x1, r1, hr1⟩
          have hx1C : ((x1, r1) : (Fin n → Real) × Real) ∈ C :=
            (mem_epigraph_univ_iff (f := f)).2 (by simp [hr1])
          have hx1H : ((x1, r1) : (Fin n → Real) × Real) ∈ H := hC_sub_H hx1C
          let μ : Real := max r1 (x1 ⬝ᵥ bL - βL + 1)
          have hx1C' : ((x1, μ) : (Fin n → Real) × Real) ∈ C := by
            have : f x1 ≤ (μ : EReal) := by
              have hle : r1 ≤ μ := le_max_left r1 (x1 ⬝ᵥ bL - βL + 1)
              have : (r1 : EReal) ≤ (μ : EReal) := (EReal.coe_le_coe_iff.2 hle)
              simpa [hr1] using this
            exact (mem_epigraph_univ_iff (f := f)).2 this
          have hx1H' : ((x1, μ) : (Fin n → Real) × Real) ∈ H := hC_sub_H hx1C'
          have : ((x1, μ) : (Fin n → Real) × Real) ∈ {p : (Fin n → Real) × Real | p.2 ≤ p.1 ⬝ᵥ bL - βL} := by
            simpa [H, hHL] using hx1H'
          have hle : μ ≤ x1 ⬝ᵥ bL - βL := by
            simpa [Set.mem_ofPred_eq] using this
          have hge : x1 ⬝ᵥ bL - βL + 1 ≤ μ := by
            dsimp [μ]
            exact le_max_right _ _
          have : x1 ⬝ᵥ bL - βL + 1 ≤ x1 ⬝ᵥ bL - βL := le_trans hge hle
          linarith

/-- A closed proper convex function agrees with its `clConv` envelope. -/
lemma clConv_eq_of_closedProperConvex {n : Nat} {f : (Fin n → Real) → EReal}
    (hf_closed : LowerSemicontinuous f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    clConv n f = f := by
  classical
  funext x
  apply le_antisymm
  · exact clConv_le (n := n) (f := f) x
  · -- Show `f x ≤ clConv n f x` using supporting affine minorants.
    by_cases hx_top : f x = ⊤
    · -- If `f x = ⊤`, show `clConv n f x = ⊤`.
      have htop : clConv n f x = (⊤ : EReal) := by
        refine (EReal.eq_top_iff_forall_lt _).2 ?_
        intro μ
        obtain ⟨h, hh, hμx⟩ :=
          exists_affineMap_strictly_above_below_point_ereal (f := f) hf_closed hf_proper x μ
            (by simp [hx_top])
        have hxle : (h x : EReal) ≤ clConv n f x := affine_le_clConv (n := n) (f := f) h hh x
        have hμx' : (μ : EReal) < (h x : EReal) := (EReal.coe_lt_coe_iff.2 hμx)
        exact lt_of_lt_of_le hμx' hxle
      simp [hx_top, htop]
    · have hx_bot : f x ≠ (⊥ : EReal) := hf_proper.2.2 x (by simp)
      set r : Real := (f x).toReal
      have hr : f x = (r : EReal) := by
        simpa [r] using (EReal.coe_toReal (x := f x) hx_top hx_bot).symm
      -- `⊥ < clConv n f x` since `f` has an affine minorant (properness).
      obtain ⟨b0, β0, hb0⟩ :=
        properConvexFunctionOn_exists_linear_lowerBound (n := n) (f := f) hf_proper
      let φ0 : (Fin n → Real) →ₗ[ℝ] Real :=
        { toFun := fun y => y ⬝ᵥ b0
          map_add' := by
            intro y z
            simp [dotProduct_comm, dotProduct_add]
          map_smul' := by
            intro c y
            simp [dotProduct_comm, dotProduct_smul, smul_eq_mul] }
      let g : AffineMap ℝ (Fin n → Real) Real :=
        φ0.toAffineMap + AffineMap.const ℝ (Fin n → Real) (-β0)
      have hg : ∀ y : Fin n → Real, (g y : EReal) ≤ f y := by
        intro y
        have : f y ≥ ((y ⬝ᵥ b0 - β0 : Real) : EReal) := hb0 y
        simpa [g, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using! this
      have hbot_lt : (⊥ : EReal) < clConv n f x := by
        have hxg : (g x : EReal) ≤ clConv n f x := affine_le_clConv (n := n) (f := f) g hg x
        have hbotg : (⊥ : EReal) < (g x : EReal) := by simp
        exact lt_of_lt_of_le hbotg hxg
      -- Now use `le_of_forall_lt` on `EReal`.
      refine le_of_forall_lt ?_
      intro y hy
      cases y using EReal.rec with
      | bot =>
          simpa using hbot_lt
      | top =>
          -- `⊤ < f x` is impossible.
          simp [hr] at hy
      | coe μ =>
          have hμ : (μ : EReal) < f x := by simpa using hy
          obtain ⟨h, hh, hμx⟩ :=
            exists_affineMap_strictly_above_below_point_ereal (f := f) hf_closed hf_proper x μ hμ
          have hxle : (h x : EReal) ≤ clConv n f x := affine_le_clConv (n := n) (f := f) h hh x
          have hμx' : (μ : EReal) < (h x : EReal) := (EReal.coe_lt_coe_iff.2 hμx)
          exact lt_of_lt_of_le hμx' hxle
