/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yunfei Zhang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Restricted
public import ReasLib.Analysis.Convex.Conjugate.Envelope
public import ReasLib.Analysis.Convex.EpigraphHull.CompactGraph
import ReasLib.Analysis.Convex.AffineMinorant.Proper
import ReasLib.Analysis.Convex.Compactness

/-!
# Conjugation on a compact coordinate domain

A real function continuous on a nonempty compact coordinate set has a finite
restricted Fenchel conjugate in every direction. Conjugating again gives the
convex hull function of the original function extended by positive infinity
off the set. For this extension, the affine-minorant envelope already equals
the convex hull function.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 17.
-/

public section

namespace ERealConvex

/-- For a real function continuous on a nonempty closed bounded coordinate set, the
affine-minorant envelope of its `+∞` extension equals its convex hull function. -/
lemma clConv_add_indicator_eq_convexHullFunction
    {n : Nat} {S : Set (Fin n → Real)} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hS_bdd : Bornology.IsBounded S) {f : (Fin n → Real) → Real} (hf : ContinuousOn f S) :
    (let fExt : (Fin n → Real) → EReal := fun x => (f x : EReal) + extendedIndicator S x
    clConv n fExt = convexHullFunction fExt) := by
  classical
  intro fExt
  have hclosed_proper :
      ERealFunction.ClosedConvexFunction (convexHullFunction fExt) ∧
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (convexHullFunction fExt) :=
    ReasLib.Analysis.Convex.closed_proper_convexHullFunction_add_indicator
      hS_ne hS_closed hS_bdd hf
  have hcl_eq :
      clConv n (convexHullFunction fExt) = convexHullFunction fExt := by
    have hls : LowerSemicontinuous (convexHullFunction fExt) := hclosed_proper.1.2
    have hproper := hclosed_proper.2
    simpa using
      (clConv_eq_of_closedProperConvex (n := n) (f := convexHullFunction fExt) hls hproper)
  have hle_fExt : convexHullFunction fExt ≤ fExt :=
    (convexHullFunction_greatest_convex_minorant (g := fExt)).2.1
  have hcl_mono :
      clConv n (convexHullFunction fExt) ≤ clConv n fExt :=
    clConv_mono (n := n) (f₁ := convexHullFunction fExt) (f₂ := fExt) hle_fExt
  have hle1 : convexHullFunction fExt ≤ clConv n fExt := by
    simpa [hcl_eq] using hcl_mono
  have hconv_cl : ConvexFunctionOn (Set.univ : Set (Fin n → Real)) (clConv n fExt) := by
    have hconv : ConvexFunction (clConv n fExt) := by
      have hcc := (fenchelConjugate_closedConvex (n := n) (f := fenchelConjugate fExt))
      have hconv' : ConvexFunction (fenchelConjugate (fenchelConjugate fExt)) := hcc.2
      simpa [fenchelConjugate_biconjugate_eq_clConv (n := n) (f := fExt)] using hconv'
    simpa [ConvexFunction] using hconv
  have hcl_le : clConv n fExt ≤ fExt := clConv_le (n := n) (f := fExt)
  have hle2 :
      clConv n fExt ≤ convexHullFunction fExt :=
    (convexHullFunction_greatest_convex_minorant (g := fExt)).2.2
      (h := clConv n fExt) hconv_cl hcl_le
  exact le_antisymm hle2 hle1

/-- On a nonempty closed bounded coordinate set, a continuous real function has a finite
restricted Fenchel conjugate in every direction. The conjugate of this restricted conjugate
is the convex hull function of the original function extended by `+∞` off the set. -/
theorem restrictedConjugate_finite_and_conjugate_eq_convexHull
    {n : Nat} {S : Set (Fin n → Real)} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hS_bdd : Bornology.IsBounded S) {f : (Fin n → Real) → Real} (hf : ContinuousOn f S) :
    (let fExt : (Fin n → Real) → EReal := fun x => (f x : EReal) + extendedIndicator S x
    let h : (Fin n → Real) → EReal :=
      fun z => ERealConvex.restrictedFenchelConjugate S (fun x => (f x.1 : EReal)) z
    (∀ z, h z ≠ (⊤ : EReal) ∧ h z ≠ (⊥ : EReal)) ∧
      fenchelConjugate h = convexHullFunction fExt) := by
  classical
  intro fExt h
  have hfinite :
      ∀ z, h z ≠ (⊤ : EReal) ∧ h z ≠ (⊥ : EReal) := by
    simpa [h] using
      (restrictedFenchelConjugate_finite_of_compact
        (S := S) hS_ne (Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd) (f := f) hf)
  have hconj' : ∀ z, h z = fenchelConjugate fExt z := by
    simpa [h, fExt] using
      (restrictedFenchelConjugate_eq_conjugate_add_indicator (S := S) (f := f))
  have hEq : h = fenchelConjugate fExt := by
    funext z
    exact hconj' z
  have hcl : clConv n fExt = convexHullFunction fExt := by
    simpa [fExt] using
      (clConv_add_indicator_eq_convexHullFunction
        (S := S) hS_ne hS_closed hS_bdd (f := f) hf)
  have hconj : fenchelConjugate h = convexHullFunction fExt := by
    calc
      fenchelConjugate h = fenchelConjugate (fenchelConjugate fExt) := by
        simp [hEq]
      _ = clConv n fExt := by
        simpa using (fenchelConjugate_biconjugate_eq_clConv (n := n) (f := fExt))
      _ = convexHullFunction fExt := hcl
  exact ⟨hfinite, hconj⟩

end ERealConvex
