/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.WithTop
public import ReasLib.Optimization.Problems.TwoBlockObjective
import ReasLib.Analysis.Calculus.Gradient.Add
import ReasLib.Analysis.Calculus.Gradient.ProdL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Limiting subdifferentials of two-block objectives

For proper lower semicontinuous block penalties and a continuously
differentiable coupling, the limiting subdifferential in Euclidean product
coordinates is the Cartesian product of the block subdifferentials shifted
by the respective partial gradients. Equivalently, the two factors can be
taken as the limiting subdifferentials of the objective's one-block slices.
Both product identities also hold outside the effective domain.
-/

public section

open Subdifferential
open scoped RealInnerProductSpace

namespace Subdifferential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite constant in the perturbation does not
change the gradient translating the limiting subdifferential. -/
private lemma limitingOnDomain_add_smooth_const [CompleteSpace E] (σ : E → WithTop ℝ)
    {h : E → ℝ} (hh : ContDiff ℝ 1 h) (x : E) (c : ℝ) :
    limitingOnDomain (fun z ↦ σ z + (c : WithTop ℝ) + (h z : WithTop ℝ)) x =
      (fun v ↦ gradient h x + v) '' limitingOnDomain σ x := by
  -- Absorb the constant into the perturbation, then compare its derivative with that of `h`.
  have hobj : (fun z ↦ σ z + (c : WithTop ℝ) + (h z : WithTop ℝ)) =
      fun z ↦ σ z + ((h z + c : ℝ) : WithTop ℝ) := by
    funext z
    rw [WithTop.coe_add, add_comm (h z : WithTop ℝ), add_assoc]
  have hgrad : gradient (fun z ↦ h z + c) x = gradient h x :=
    gradient_add_const c
  rw [hobj, limitingOnDomain_add_smooth σ (hh.add contDiff_const), hgrad]

end Subdifferential

namespace PALM

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The gradient on the `L²` product has the two slice
gradients as its coordinates. -/
private lemma ofLp_gradient_comp {H : E × F → ℝ} {x : E} {y : F}
    (hH : DifferentiableAt ℝ H (x, y)) :
    WithLp.ofLp (gradient (H ∘ WithLp.ofLp) (WithLp.toLp 2 (x, y))) =
      (gradient (fun a ↦ H (a, y)) x, gradient (fun b ↦ H (x, b)) y) := by
  have hlift : DifferentiableAt ℝ (H ∘ WithLp.ofLp) (WithLp.toLp 2 (x, y)) :=
    hH.comp (WithLp.toLp 2 (x, y)) (WithLp.prodContinuousLinearEquiv 2 ℝ E F).differentiableAt
  apply Prod.ext
  · -- Test the gradient pairing on an increment supported in the first coordinate.
    apply ext_inner_right ℝ
    intro a
    simpa only [Function.comp_def, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
      inner_zero_right, add_zero]
      using (sum_partialGradient_pairings_eq_inner_gradient_pair
        (u := a) (v := (0 : F)) hlift).symm
  · -- Test the gradient pairing on an increment supported in the second coordinate.
    apply ext_inner_right ℝ
    intro b
    simpa only [Function.comp_def, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
      inner_zero_right, zero_add]
      using (sum_partialGradient_pairings_eq_inner_gradient_pair
        (u := (0 : E)) (v := b) hlift).symm

/-- A translation on a `WithLp` product becomes a
coordinatewise translation in block coordinates. -/
private lemma image_ofLp_translate {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {p : ENNReal} (d : WithLp p (A × B)) (s : Set (WithLp p (A × B))) :
    WithLp.ofLp '' ((fun v ↦ d + v) '' s) =
      (fun p ↦ ((WithLp.ofLp d).1 + p.1, (WithLp.ofLp d).2 + p.2)) '' (WithLp.ofLp '' s) := by
  -- Both images use the same composite map because `ofLp` preserves addition.
  simp only [Set.image_image, WithLp.ofLp_add]
  rfl

/-- For proper lower semicontinuous blocks and a real `C¹` coupling, the limiting
subdifferential of the objective in block coordinates is the Cartesian product of the
block subdifferentials translated by the corresponding partial gradients. This holds
also outside the effective domain. -/
theorem limitingOnDomain_objective_eq_prod_translates {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
    (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) (hH : ContDiff ℝ 1 H)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    WithLp.ofLp '' limitingOnDomain (objective f g H ∘ WithLp.ofLp) (WithLp.toLp 2 (x, y)) =
      ((fun v ↦ gradient (fun a ↦ H (a, y)) x + v) '' limitingOnDomain f x) ×ˢ
      ((fun v ↦ gradient (fun b ↦ H (x, b)) y + v) '' limitingOnDomain g y) := by
  clear hfProper hgProper
  -- On the `L²` product, the objective is a separable sum plus a smooth coupling.
  have hnorm : objective f g H ∘ WithLp.ofLp =
      fun p : WithLp 2 (_ × _) ↦
        (f (WithLp.ofLp p).1 + g (WithLp.ofLp p).2) + ((H ∘ WithLp.ofLp) p : WithTop ℝ) :=
    funext fun p ↦ objective_apply f g H (WithLp.ofLp p).1 (WithLp.ofLp p).2
  have hc : ContDiff ℝ 1 (H ∘ (WithLp.ofLp : WithLp 2 (_ × _) → _)) :=
    hH.comp WithLp.contDiff_ofLp
  -- Translate the separated limiting sets, using the two gradient projections.
  rw [hnorm, limitingOnDomain_add_smooth _ hc, image_ofLp_translate,
    limitingOnDomain_separable (hfLsc x) (hgLsc y),
    ofLp_gradient_comp (hH.differentiable one_ne_zero (x, y)),
    Set.prod_image_image_eq]

/-- For proper lower semicontinuous blocks and a real `C¹` coupling, the limiting
subdifferential of the objective in block coordinates is the Cartesian product of the
limiting subdifferentials of the two slices obtained by freezing the other coordinate.
This holds also outside the effective domain. -/
theorem limitingOnDomain_objective_eq_prod_slices {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
    (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) (hH : ContDiff ℝ 1 H)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    WithLp.ofLp '' limitingOnDomain (objective f g H ∘ WithLp.ofLp) (WithLp.toLp 2 (x, y)) =
      limitingOnDomain (fun a ↦ objective f g H (a, y)) x ×ˢ
      limitingOnDomain (fun b ↦ objective f g H (x, b)) y := by
  rw [limitingOnDomain_objective_eq_prod_translates f g hfProper hfLsc hgProper hgLsc H hH x y]
  by_cases hx : f x = ⊤
  · -- Outside the first block domain, the first factor and the second slice vanish.
    have hfEmpty : limitingOnDomain f x = ∅ :=
      limitingOnDomain_eq_empty hx
    have hsTop : objective f g H (x, y) = ⊤ := by
      rw [objective_apply, hx, WithTop.top_add, WithTop.top_add]
    have hsEmpty : limitingOnDomain (fun b ↦ objective f g H (x, b)) y = ∅ :=
      limitingOnDomain_eq_empty hsTop
    rw [hfEmpty, Set.image_empty, Set.empty_prod, hsEmpty, Set.prod_empty]
  by_cases hy : g y = ⊤
  · -- Outside the second block domain, the second factor and the first slice vanish.
    have hgEmpty : limitingOnDomain g y = ∅ :=
      limitingOnDomain_eq_empty hy
    have hsTop : objective f g H (x, y) = ⊤ := by
      rw [objective_apply, hy, WithTop.add_top, WithTop.top_add]
    have hsEmpty : limitingOnDomain (fun a ↦ objective f g H (a, y)) x = ∅ :=
      limitingOnDomain_eq_empty hsTop
    rw [hgEmpty, Set.image_empty, Set.prod_empty, hsEmpty, Set.empty_prod]
  -- Inside the domain, freeze the finite block values and apply smooth translation to each slice.
  obtain ⟨fx, hfx⟩ := WithTop.ne_top_iff_exists.mp hx
  obtain ⟨gy, hgy⟩ := WithTop.ne_top_iff_exists.mp hy
  have hleft : (fun a ↦ objective f g H (a, y)) =
      fun a ↦ f a + (gy : WithTop ℝ) + (H (a, y) : WithTop ℝ) := by
    funext a
    rw [objective_apply, ← hgy]
  have hright : (fun b ↦ objective f g H (x, b)) =
      fun b ↦ g b + (fx : WithTop ℝ) + (H (x, b) : WithTop ℝ) := by
    funext b
    rw [objective_apply, add_comm (f x), ← hfx]
  have hleftSmooth : ContDiff ℝ 1 (fun a ↦ H (a, y)) := hH.comp (contDiff_prodMk_left y)
  have hrightSmooth : ContDiff ℝ 1 (fun b ↦ H (x, b)) := hH.comp (contDiff_prodMk_right x)
  rw [hleft, hright, limitingOnDomain_add_smooth_const f hleftSmooth,
    limitingOnDomain_add_smooth_const g hrightSmooth]

end PALM
