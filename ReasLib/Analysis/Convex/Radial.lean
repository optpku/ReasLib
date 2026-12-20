/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.Radial
public import ReasLib.Analysis.Convex.ProperFunctionOn
public import Mathlib.Topology.Semicontinuity.Basic
import ReasLib.Data.EReal.RealBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed proper convex radial functions

In positive Euclidean dimension, the radial composition `x ↦ g (‖x‖)`
is closed proper convex exactly when the extended-real profile `g` is convex,
nondecreasing, and lower semicontinuous on the nonnegative ray and finite at
zero. The module also proves the convexity and lower semicontinuity implications
individually.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 12.
-/

namespace ERealConvex

/-- If `g` is monotone on `nonnegRay` and `g 0` is finite, then `x ↦ g (euclidNorm n x)` never
takes the value `⊥`. -/
private theorem radial_ne_bot_of_mono_g0_finite {n : Nat} {g : (Fin 1 → Real) → EReal}
    (hg_mono : MonotoneOn g (nonnegRay))
    (hg0 : ∃ c : Real, g 0 = (c : EReal)) :
    ∀ x : Fin n → Real, g (fun _ : Fin 1 => euclidNorm n x) ≠ (⊥ : EReal) := by
  intro x hx
  rcases hg0 with ⟨c, hc⟩
  have h0mem : (0 : Fin 1 → Real) ∈ nonnegRay := by simp [nonnegRay]
  have hrmem : (fun _ : Fin 1 => euclidNorm n x) ∈ nonnegRay := by
    simp [nonnegRay, euclidNorm]
  have hle : g 0 ≤ g (fun _ : Fin 1 => euclidNorm n x) := by
    refine hg_mono h0mem hrmem ?_
    intro i
    fin_cases i
    simp [euclidNorm]
  have h0eq : g 0 = (⊥ : EReal) := by
    have : g 0 ≤ (⊥ : EReal) := by simpa [hx] using hle
    exact le_bot_iff.1 this
  have h0ne : (g 0) ≠ (⊥ : EReal) := by simp [hc]
  exact h0ne h0eq

/-- Convexity of the radial composition `x ↦ g (‖x‖)` from convexity and monotonicity of `g`
on the nonnegative ray, assuming `g 0` is finite. -/
public theorem radial_convex_of_convexOn_monoOn (n : Nat) {g : (Fin 1 → Real) → EReal}
    (hg_conv : ConvexFunctionOn (nonnegRay) g)
    (hg_mono : MonotoneOn g (nonnegRay))
    (hg0 : ∃ c : Real, g 0 = (c : EReal)) :
    let f : (Fin n → Real) → EReal := fun x => g (fun _ : Fin 1 => euclidNorm n x)
    ConvexFunction f := by
  classical
  intro f
  have hnotbot_f : ∀ x ∈ (Set.univ : Set (Fin n → Real)), f x ≠ (⊥ : EReal) := by
    intro x hx
    simpa [f] using (radial_ne_bot_of_mono_g0_finite (n := n) (g := g) hg_mono hg0 x)
  have hnotbot_g : ∀ r ∈ nonnegRay, g r ≠ (⊥ : EReal) := by
    intro r hr hbot
    rcases hg0 with ⟨c, hc⟩
    have h0mem : (0 : Fin 1 → Real) ∈ nonnegRay := by simp [nonnegRay]
    have h0le : (0 : Fin 1 → Real) ≤ r := by
      intro i
      fin_cases i
      simpa [nonnegRay] using hr
    have hle : g 0 ≤ g r := hg_mono h0mem hr h0le
    have : g 0 = (⊥ : EReal) := by
      have : g 0 ≤ (⊥ : EReal) := by simpa [hbot] using hle
      exact le_bot_iff.1 this
    have h0ne : (g 0) ≠ (⊥ : EReal) := by simp [hc]
    exact h0ne this
  have hg_seg :=
    (convexFunctionOn_iff_segment_inequality (C := nonnegRay) (f := g)
      (hC := convex_nonnegRay) (hnotbot := hnotbot_g)).1 hg_conv
  have hf_seg :
      ∀ x ∈ (Set.univ : Set (Fin n → Real)), ∀ y ∈ (Set.univ : Set (Fin n → Real)),
        ∀ t : Real, 0 < t → t < 1 →
          f ((1 - t) • x + t • y) ≤
            ((1 - t : Real) : EReal) * f x + ((t : Real) : EReal) * f y := by
    intro x hx y hy t ht0 ht1
    have ht0' : 0 ≤ t := le_of_lt ht0
    have ht1' : 0 ≤ 1 - t := sub_nonneg.2 (le_of_lt ht1)
    have hnorm_le :
        euclidNorm n ((1 - t) • x + t • y) ≤
          (1 - t) * euclidNorm n x + t * euclidNorm n y := by
      let eL : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → Real) := EuclideanSpace.equiv (Fin n) ℝ
      have hlin :
          eL.symm ((1 - t) • x + t • y) =
            (1 - t) • eL.symm x + t • eL.symm y := by
        simp [eL, map_add, map_smul]
      calc
        euclidNorm n ((1 - t) • x + t • y) = ‖eL.symm ((1 - t) • x + t • y)‖ := by
          simp [euclidNorm, eL]
        _ = ‖(1 - t) • eL.symm x + t • eL.symm y‖ := by simp [hlin]
        _ ≤ ‖(1 - t) • eL.symm x‖ + ‖t • eL.symm y‖ := norm_add_le _ _
        _ = ‖1 - t‖ * ‖eL.symm x‖ + ‖t‖ * ‖eL.symm y‖ := by simp [norm_smul]
        _ = (1 - t) * ‖eL.symm x‖ + t * ‖eL.symm y‖ := by
              simp [Real.norm_of_nonneg ht1', Real.norm_of_nonneg ht0']
        _ = (1 - t) * euclidNorm n x + t * euclidNorm n y := by simp [euclidNorm, eL]
    let rx : Fin 1 → Real := fun _ => euclidNorm n x
    let ry : Fin 1 → Real := fun _ => euclidNorm n y
    let rz : Fin 1 → Real := fun _ => euclidNorm n ((1 - t) • x + t • y)
    have hrx : rx ∈ nonnegRay := by
      dsimp [nonnegRay, rx, euclidNorm]
      exact norm_nonneg _
    have hry : ry ∈ nonnegRay := by
      dsimp [nonnegRay, ry, euclidNorm]
      exact norm_nonneg _
    have hrz : rz ∈ nonnegRay := by
      dsimp [nonnegRay, rz, euclidNorm]
      exact norm_nonneg _
    have hcomb : ((1 - t) • rx + t • ry) ∈ nonnegRay := by
      have hxnonneg : 0 ≤ euclidNorm n x := by
        dsimp [euclidNorm]
        exact norm_nonneg _
      have hynonneg : 0 ≤ euclidNorm n y := by
        dsimp [euclidNorm]
        exact norm_nonneg _
      have : 0 ≤ ((1 - t) • rx + t • ry) 0 := by
        simpa [rx, ry, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          add_nonneg (mul_nonneg ht1' hxnonneg) (mul_nonneg ht0' hynonneg)
      simpa [nonnegRay] using this
    have hmono : g rz ≤ g ((1 - t) • rx + t • ry) := by
      refine hg_mono hrz hcomb ?_
      intro i
      fin_cases i
      simpa [rz, rx, ry, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hnorm_le
    have hconv :
        g ((1 - t) • rx + t • ry) ≤
          ((1 - t : Real) : EReal) * g rx + ((t : Real) : EReal) * g ry := by
      exact hg_seg rx hrx ry hry t ht0 ht1
    simpa [f, rx, ry, rz] using le_trans hmono hconv
  have hf_on : ConvexFunctionOn (Set.univ : Set (Fin n → Real)) f :=
    (convexFunctionOn_iff_segment_inequality (C := (Set.univ : Set (Fin n → Real))) (f := f)
      (hC := convex_univ) (hnotbot := hnotbot_f)).2 hf_seg
  simpa [ConvexFunction, f] using hf_on

/-- Lower semicontinuity of `g` on `nonnegRay` implies lower semicontinuity of the radial
composition `x ↦ g (‖x‖)`. -/
public theorem radial_lsc_of_lscOn (n : Nat) (g : (Fin 1 → Real) → EReal)
    (hg : LowerSemicontinuousOn g (nonnegRay)) :
    let f : (Fin n → Real) → EReal := fun x => g (fun _ : Fin 1 => euclidNorm n x)
    LowerSemicontinuous f := by
  classical
  intro f
  let h : (Fin n → Real) → (Fin 1 → Real) := fun x => fun _ : Fin 1 => euclidNorm n x
  have hcont_scalar : Continuous fun x : Fin n → Real => euclidNorm n x :=
    continuous_norm.comp (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
  have hcont : Continuous h := by
    classical
    refine continuous_pi ?_
    intro i
    fin_cases i
    simpa [h] using hcont_scalar
  have hmaps : Set.MapsTo h (Set.univ : Set (Fin n → Real)) (nonnegRay) := by
    intro x hx
    simp [h, nonnegRay, euclidNorm]
  have hg' : LowerSemicontinuousOn (g ∘ h) (Set.univ : Set (Fin n → Real)) :=
    hg.comp hcont.continuousOn hmaps
  exact (lowerSemicontinuousOn_univ_iff).1 hg'

/-- Properness of the radial function follows from finiteness at `0` and monotonicity of `g` on
the ray, once convexity is known. -/
private theorem radial_proper_of_mono_g0_finite (n : Nat) {g : (Fin 1 → Real) → EReal}
    (hg_mono : MonotoneOn g (nonnegRay)) (hg0 : ∃ c : Real, g 0 = (c : EReal))
    (hf_conv :
      let f : (Fin n → Real) → EReal := fun x => g (fun _ : Fin 1 => euclidNorm n x)
      ConvexFunction f) :
    let f : (Fin n → Real) → EReal := fun x => g (fun _ : Fin 1 => euclidNorm n x)
    ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f := by
  classical
  intro f
  have hconv : ConvexFunctionOn (Set.univ : Set (Fin n → Real)) f := by
    simpa [ConvexFunction] using hf_conv
  refine ⟨hconv, ?_, ?_⟩
  · rcases hg0 with ⟨c, hc⟩
    refine ⟨(0, c), ?_⟩
    refine And.intro (by trivial) ?_
    have hnorm0 : (fun _ : Fin 1 => euclidNorm n (0 : Fin n → Real)) = (0 : Fin 1 → Real) := by
      ext i
      fin_cases i
      simp [euclidNorm]
    simp [f, hnorm0, hc]
  · intro x hx
    simpa [f] using (radial_ne_bot_of_mono_g0_finite (n := n) (g := g) hg_mono hg0 x)

/-- From closed proper convexity of the radial function `x ↦ g (‖x‖)`, recover the one-dimensional
ray conditions on `g`. -/
private theorem radial_ray_props_of_closedProperConvex (n : Nat) (hn : 0 < n) (g : (Fin 1 → Real) → EReal) :
    let f : (Fin n → Real) → EReal := fun x => g (fun _ : Fin 1 => euclidNorm n x)
    (LowerSemicontinuous f ∧ ConvexFunction f ∧
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) →
      (ConvexFunctionOn (nonnegRay) g ∧
          MonotoneOn g (nonnegRay) ∧
          LowerSemicontinuousOn g (nonnegRay) ∧
          ∃ c : Real, g 0 = (c : EReal)) := by
  classical
  intro f hf
  rcases hf with ⟨hf_lsc, hf_conv, hf_proper⟩
  have hf_notbot : ∀ x ∈ (Set.univ : Set (Fin n → Real)), f x ≠ (⊥ : EReal) := hf_proper.2.2
  have hf_seg :=
    (convexFunctionOn_iff_segment_inequality (C := (Set.univ : Set (Fin n → Real))) (f := f)
      (hC := convex_univ) (hnotbot := hf_notbot)).1 (by simpa [ConvexFunction] using hf_conv)

  let eL : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → Real) := EuclideanSpace.equiv (Fin n) ℝ
  let i0 : Fin n := ⟨0, hn⟩
  let u0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
  have hu0 : ‖u0‖ = 1 := by simp [u0]
  let v0 : Fin n → Real := eL u0
  let φ : (Fin 1 → Real) → (Fin n → Real) := fun r => (r 0) • v0
  have hφ_cont : Continuous φ := by
    -- `r ↦ r 0` is continuous and scalar multiplication is continuous.
    exact (continuous_apply (0 : Fin 1)).smul
      (continuous_const : Continuous fun _ : Fin 1 → Real => v0)

  have hfg : ∀ r ∈ nonnegRay, f (φ r) = g r := by
    intro r hr
    have hr0 : 0 ≤ r 0 := hr
    have hr_eq : r = (fun _ : Fin 1 => r 0) := by
      ext i
      fin_cases i
      simp
    have hnorm : euclidNorm n (φ r) = r 0 := by
      have : eL.symm (φ r) = (r 0 : Real) • u0 := by
        -- `eL.symm` is linear.
        simp [φ, v0, eL]
      calc
        euclidNorm n (φ r) = ‖eL.symm (φ r)‖ := by simp [euclidNorm, eL]
        _ = ‖(r 0 : Real) • u0‖ := by simp [this]
        _ = ‖(r 0 : Real)‖ * ‖u0‖ := norm_smul _ _
        _ = r 0 := by simp [hu0, Real.norm_of_nonneg hr0]
    -- Unfold `f` and rewrite the `Fin 1` argument.
    have harg : (fun _ : Fin 1 => euclidNorm n (φ r)) = r := by
      ext i
      fin_cases i
      simp [hnorm]
    simp [f, harg]

  have hnotbot_g : ∀ r ∈ nonnegRay, g r ≠ (⊥ : EReal) := by
    intro r hr
    have : f (φ r) ≠ (⊥ : EReal) := hf_proper.2.2 (φ r) (by simp)
    simpa [hfg r hr] using this

  -- Convexity of `g` on the ray.
  have hg_conv : ConvexFunctionOn (nonnegRay) g := by
    refine
      (convexFunctionOn_iff_segment_inequality (C := nonnegRay) (f := g)
          (hC := convex_nonnegRay) (hnotbot := hnotbot_g)).2 ?_
    intro r hr s hs t ht0 ht1
    have hcomb : ((1 - t) • r + t • s) ∈ nonnegRay := by
      dsimp [nonnegRay] at hr hs ⊢
      have ht0' : 0 ≤ t := le_of_lt ht0
      have ht1' : 0 ≤ 1 - t := sub_nonneg.2 (le_of_lt ht1)
      have : 0 ≤ ((1 - t) • r + t • s) 0 := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          add_nonneg (mul_nonneg ht1' hr) (mul_nonneg ht0' hs)
      simpa using this
    -- Apply convexity of `f` along the line `r0 • v`.
    have hφ_combo :
        (1 - t) • φ r + t • φ s = φ ((1 - t) • r + t • s) := by
      ext j
      simp [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hseg_f :
        f (φ ((1 - t) • r + t • s)) ≤
          ((1 - t : Real) : EReal) * f (φ r) + ((t : Real) : EReal) * f (φ s) := by
      -- `φ r`, `φ s` are in `Set.univ`, so memberships are trivial.
      simpa [hφ_combo] using
        hf_seg (φ r) (by simp) (φ s) (by simp) t ht0 ht1
    -- Rewrite `f (φ ·)` back into `g ·`.
    simpa [hfg r hr, hfg s hs, hfg ((1 - t) • r + t • s) hcomb] using hseg_f

  -- Monotonicity of `g` on the ray.
  have hg_mono : MonotoneOn g (nonnegRay) := by
    intro r hr s hs hrs
    have ha : 0 ≤ r 0 := hr
    have hb : 0 ≤ s 0 := hs
    have hab : r 0 ≤ s 0 := by
      have := hrs (0 : Fin 1)
      simpa using this
    by_cases hs0 : s 0 = 0
    · have hr0 : r 0 = 0 := le_antisymm (by simpa [hs0] using hab) ha
      have hrs' : r = s := by
        ext i
        fin_cases i
        simp [hr0, hs0]
      simp [hrs']
    · have hs0_pos : 0 < s 0 := lt_of_le_of_ne hb (Ne.symm hs0)
      by_cases hEq : r 0 = s 0
      · have hrs' : r = s := by
          ext i
          fin_cases i
          simp [hEq]
        simp [hrs']
      · have hr_lt : r 0 < s 0 := lt_of_le_of_ne hab hEq
        let t : Real := (s 0 - r 0) / (2 * s 0)
        have ht0 : 0 < t := by
          have hnum : 0 < s 0 - r 0 := sub_pos.2 hr_lt
          have hden : 0 < 2 * s 0 := by nlinarith [hs0_pos]
          exact div_pos hnum hden
        have ht1 : t < 1 := by
          have hspos : 0 < s 0 := hs0_pos
          have hnum : s 0 - r 0 < 2 * s 0 := by nlinarith [hspos, ha]
          have hden : 0 < 2 * s 0 := by nlinarith [hspos]
          exact (div_lt_one hden).2 hnum
        -- Work on the line spanned by `v0` (i.e. along `φ`).
        have hcomb : ((1 - t) • φ s + t • (-φ s) : Fin n → Real) = φ r := by
          ext j
          simp [φ, t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_mul, sub_eq_add_neg,
            mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv]
          field_simp [hs0]
          ring
        have hseg_line :
            f (φ r) ≤
              ((1 - t : Real) : EReal) * f (φ s) + ((t : Real) : EReal) * f (-φ s) := by
          have := hf_seg (φ s) (by simp) (-φ s) (by simp) t ht0 ht1
          have hcomb' : ((1 - t) • φ s + -(t • φ s) : Fin n → Real) = φ r := by
            simpa [smul_neg] using hcomb
          simpa [hcomb', smul_neg] using this
        have h_even : f (-φ s) = f (φ s) := by
          simp [f, euclidNorm]
        by_cases htop : f (φ s) = (⊤ : EReal)
        ·
          have hgs : g s = (⊤ : EReal) := by
            calc
              g s = f (φ s) := (hfg s hs).symm
              _ = ⊤ := htop
          simp [hgs]
        ·
          have hnotbot_s : f (φ s) ≠ (⊥ : EReal) := hf_proper.2.2 (φ s) (by simp)
          have hs_toReal : ((f (φ s)).toReal : EReal) = f (φ s) := EReal.coe_toReal htop hnotbot_s
          have hRHS :
              ((1 - t : Real) : EReal) * f (φ s) + ((t : Real) : EReal) * f (-φ s) = f (φ s) := by
            let a : Real := (f (φ s)).toReal
            have ha : f (φ s) = (a : EReal) := by simpa [a] using hs_toReal.symm
            have ha' : f (-φ s) = (a : EReal) := by simp [h_even, ha]
            calc
              ((1 - t : Real) : EReal) * f (φ s) + ((t : Real) : EReal) * f (-φ s)
                  = ((1 - t : Real) : EReal) * (a : EReal) + ((t : Real) : EReal) * (a : EReal) := by
                        simp [ha, ha']
                  _ = (↑((1 - t) * a) : EReal) + (↑(t * a) : EReal) := by
                    have hx : ((1 - t : Real) : EReal) * (a : EReal) = (↑((1 - t) * a) : EReal) := by
                      simp
                    have hy : ((t : Real) : EReal) * (a : EReal) = (↑(t * a) : EReal) := by
                      simp
                    rw [hx, hy]
                  _ = (↑(((1 - t) * a) + (t * a)) : EReal) := by
                    simp
                  _ = (a : EReal) := by
                    have : ((1 - t) * a) + (t * a) = a := by ring
                    exact (EReal.coe_eq_coe_iff).2 this
                  _ = f (φ s) := by simp [ha]
          have hle' : f (φ r) ≤ f (φ s) := by
            have hs' : f (φ r) ≤ (1 - (↑t : EReal)) * f (φ s) + (↑t : EReal) * f (-φ s) := by
              simpa using hseg_line
            have hRHS' :
                (1 - (↑t : EReal)) * f (φ s) + (↑t : EReal) * f (-φ s) = f (φ s) := by
              simpa [EReal.coe_sub] using hRHS
            simpa [hRHS'] using hs'
          have hgr : g r = f (φ r) := (hfg r hr).symm
          have hgs : g s = f (φ s) := (hfg s hs).symm
          simpa [hgr, hgs] using hle'

  -- Lower semicontinuity of `g` on the ray: reduce to the restriction of `f` along `φ`.
  have hg_lsc : LowerSemicontinuousOn g (nonnegRay) := by
    have hh : LowerSemicontinuous (fun r : Fin 1 → Real => f (φ r)) :=
      hf_lsc.comp hφ_cont
    intro r hr
    have hh_within : LowerSemicontinuousWithinAt (fun r : Fin 1 → Real => f (φ r)) (nonnegRay) r :=
      hh.lowerSemicontinuousWithinAt (nonnegRay) r
    have hEq :
        ∀ᶠ r' in nhdsWithin r (nonnegRay), (fun r' : Fin 1 → Real => f (φ r')) r' = g r' := by
      filter_upwards [self_mem_nhdsWithin] with r' hr'
      exact hfg r' hr'
    -- Transfer along eventual equality.
    exact
      (LowerSemicontinuousWithinAt.congr_of_eventuallyEq hh_within hr hEq)

  -- Finiteness of `g 0`: `g 0 = f 0` is neither `⊥` (properness) nor `⊤` (epigraph nonempty).
  have hg0_ne_bot : g 0 ≠ (⊥ : EReal) := by
    have hnorm0 : (fun _ : Fin 1 => euclidNorm n (0 : Fin n → Real)) = (0 : Fin 1 → Real) := by
      ext i
      fin_cases i
      simp [euclidNorm]
    have hf0 : f (0 : Fin n → Real) = g 0 := by simp [f, hnorm0]
    have : f (0 : Fin n → Real) ≠ (⊥ : EReal) := hf_proper.2.2 0 (by simp)
    simpa [hf0] using this
  have hg0_ne_top : g 0 ≠ (⊤ : EReal) := by
    rcases hf_proper.2.1 with ⟨p, hp⟩
    have hp' : Set.univ p.1 ∧ f p.1 ≤ (p.2 : EReal) := by
      simpa [epigraph] using hp
    have hp_le : f p.1 ≤ (p.2 : EReal) := hp'.2
    -- `f 0 ≤ f p.1` from convexity and evenness.
    have h0_le : f (0 : Fin n → Real) ≤ f p.1 := by
      have hhalf0 : (0 : Real) < (1 / 2 : Real) := by norm_num
      have hhalf1 : (1 / 2 : Real) < 1 := by norm_num
      have hmid :
          f ((1 - (1 / 2 : Real)) • p.1 + (1 / 2 : Real) • (-p.1)) ≤
            ((1 - (1 / 2 : Real) : Real) : EReal) * f p.1 +
              ((1 / 2 : Real) : EReal) * f (-p.1) :=
        hf_seg p.1 (by simp) (-p.1) (by simp) (1 / 2 : Real) hhalf0 hhalf1
      -- The midpoint is `0`, and `f` is even.
      have hmid0 :
          (1 - (1 / 2 : Real)) • p.1 + (1 / 2 : Real) • (-p.1) = (0 : Fin n → Real) := by
        ext i
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hmid0' :
          (1 - (1 / 2 : Real)) • p.1 + -((1 / 2 : Real) • p.1) = (0 : Fin n → Real) := by
        simpa [smul_neg] using hmid0
      have hmid0'' :
          (1 - (2⁻¹ : Real)) • p.1 + -((2⁻¹ : Real) • p.1) = (0 : Fin n → Real) := by
        ext i
        have : (1 - (2⁻¹ : Real)) * p.1 i + -((2⁻¹ : Real) * p.1 i) = 0 := by ring
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
      have hEven : f (-p.1) = f p.1 := by simp [f, euclidNorm]
      -- Simplify RHS to `f p.1`.
      by_cases htop : f p.1 = (⊤ : EReal)
      · simp [htop]
      ·
        have hnotbot : f p.1 ≠ (⊥ : EReal) := hf_proper.2.2 p.1 (by simp)
        have hp_toReal : ((f p.1).toReal : EReal) = f p.1 := EReal.coe_toReal htop hnotbot
        have hRHS :
            ((1 - (1 / 2 : Real) : Real) : EReal) * f p.1 +
                ((1 / 2 : Real) : EReal) * f (-p.1) = f p.1 := by
          let a : Real := (f p.1).toReal
          have ha : f p.1 = (a : EReal) := by simpa [a] using hp_toReal.symm
          have ha' : f (-p.1) = (a : EReal) := by simp [hEven, ha]
          calc
            ((1 - (1 / 2 : Real) : Real) : EReal) * f p.1 +
                ((1 / 2 : Real) : EReal) * f (-p.1)
                = ((1 - (1 / 2 : Real) : Real) : EReal) * (a : EReal) +
                    ((1 / 2 : Real) : EReal) * (a : EReal) := by
                      simp [ha, ha']
            _ = (↑((1 - (1 / 2 : Real)) * a) : EReal) + (↑((1 / 2 : Real) * a) : EReal) := by
                  have hx :
                      ((1 - (1 / 2 : Real) : Real) : EReal) * (a : EReal) =
                        (↑((1 - (1 / 2 : Real)) * a) : EReal) := by
                    simp
                  have hy :
                      ((1 / 2 : Real) : EReal) * (a : EReal) = (↑((1 / 2 : Real) * a) : EReal) := by
                    simp
                  simp
            _ = (↑(((1 - (1 / 2 : Real)) * a) + ((1 / 2 : Real) * a)) : EReal) := by
                  simp
            _ = (a : EReal) := by
                  have : ((1 - (1 / 2 : Real)) * a) + ((1 / 2 : Real) * a) = a := by ring
                  exact (EReal.coe_eq_coe_iff).2 this
            _ = f p.1 := by simp [ha]
        have hRHS' :
            ((1 - (2⁻¹ : Real) : Real) : EReal) * f p.1 + ((2⁻¹ : Real) : EReal) * f (-p.1) = f p.1 := by
          simpa using hRHS
        have : f (0 : Fin n → Real) ≤
            ((1 - (1 / 2 : Real) : Real) : EReal) * f p.1 +
              ((1 / 2 : Real) : EReal) * f (-p.1) := by
          -- `simp` prefers the form `-(t • p.1)`, so we rewrite via `hmid0''`.
          have hmid' :
              f ((1 - (2⁻¹ : Real)) • p.1 + -((2⁻¹ : Real) • p.1)) ≤
                ((1 - (2⁻¹ : Real) : Real) : EReal) * f p.1 +
                  ((2⁻¹ : Real) : EReal) * f (-p.1) := by
            simpa [smul_neg] using hmid
          simpa [hmid0''] using hmid'
        have hRHS'' :
            (1 - (↑(2⁻¹ : Real) : EReal)) * f p.1 + ((2⁻¹ : Real) : EReal) * f (-p.1) = f p.1 := by
          simpa [EReal.coe_sub] using hRHS'
        simpa [hRHS''] using this
    have : f (0 : Fin n → Real) ≤ (p.2 : EReal) := le_trans h0_le hp_le
    intro htop
    have hnorm0 : (fun _ : Fin 1 => euclidNorm n (0 : Fin n → Real)) = (0 : Fin 1 → Real) := by
      ext i
      fin_cases i
      simp [euclidNorm]
    have hf0 : f (0 : Fin n → Real) = g 0 := by simp [f, hnorm0]
    have htop_le : (⊤ : EReal) ≤ (p.2 : EReal) := by
      have h := this
      simp [hf0, htop] at h
    exact (not_top_le_coe p.2) htop_le

  have hg0_finite : ∃ c : Real, g 0 = (c : EReal) := by
    refine ⟨(g 0).toReal, ?_⟩
    simpa using (EReal.coe_toReal (x := g 0) hg0_ne_top hg0_ne_bot).symm

  exact ⟨hg_conv, hg_mono, hg_lsc, hg0_finite⟩

/-- In positive dimension, the radial composition of an extended-real profile is closed proper
convex exactly when the profile is convex, nondecreasing, and lower semicontinuous on the
nonnegative ray and has a finite value at zero. -/
public theorem radial_closedProperConvex_iff (n : Nat) (hn : 0 < n) (g : (Fin 1 → Real) → EReal) :
    let f : (Fin n → Real) → EReal := fun x => g (fun _ : Fin 1 => euclidNorm n x)
    (LowerSemicontinuous f ∧ ConvexFunction f ∧
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) ↔
      (ConvexFunctionOn nonnegRay g ∧
          MonotoneOn g nonnegRay ∧
          LowerSemicontinuousOn g nonnegRay ∧
          ∃ c : Real, g 0 = (c : EReal)) := by
  classical
  -- Work with the `nonnegRay` abbreviation.
  constructor
  · intro hf
    -- Recover the ray properties of `g`.
    have : (ConvexFunctionOn nonnegRay g ∧ MonotoneOn g nonnegRay ∧
        LowerSemicontinuousOn g nonnegRay ∧ ∃ c : Real, g 0 = (c : EReal)) :=
      radial_ray_props_of_closedProperConvex (n := n) (hn := hn) (g := g) (by simpa using hf)
    simpa [nonnegRay] using this
  · rintro ⟨hg_conv, hg_mono, hg_lsc, hg0⟩
    -- Build the closed proper convex properties of `f`.
    refine ⟨?_, ?_, ?_⟩
    ·
      -- Lower semicontinuity.
      simpa [nonnegRay] using (radial_lsc_of_lscOn (n := n) (g := g) (by simpa [nonnegRay] using hg_lsc))
    ·
      -- Convexity.
      simpa [nonnegRay] using
        (radial_convex_of_convexOn_monoOn (n := n) (g := g)
          (by simpa [nonnegRay] using hg_conv) (by simpa [nonnegRay] using hg_mono) hg0)
    ·
      -- Properness, using the convexity already obtained.
      have hf_conv :
          (let f : (Fin n → Real) → EReal := fun x => g (fun _ : Fin 1 => euclidNorm n x);
            ConvexFunction f) :=
        radial_convex_of_convexOn_monoOn (n := n) (g := g)
          (by simpa [nonnegRay] using hg_conv) (by simpa [nonnegRay] using hg_mono) hg0
      simpa [nonnegRay] using
        (radial_proper_of_mono_g0_finite (n := n) (g := g)
          (by simpa [nonnegRay] using hg_mono) hg0 hf_conv)

end ERealConvex
