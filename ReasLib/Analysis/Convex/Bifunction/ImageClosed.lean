/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Pairing
public import ReasLib.Analysis.Convex.Bifunction.GraphPairing
public import ReasLib.Analysis.Convex.Bifunction.Closure
public import ReasLib.Analysis.Convex.Bifunction.Domain
import ReasLib.Analysis.Convex.Bifunction.Closure.Sections
public import ReasLib.Analysis.Convex.Conjugate.Envelope
public import ReasLib.Analysis.Convex.Jensen.BallExtrema

/-!
# Image-closed convex bifunctions

An image-closed convex bifunction satisfies Rockafellar convexity, avoids
negative infinity, and has decision sections fixed by the lower ball envelope.
Graph-closed convex bifunctions without negative-infinite values satisfy this
condition.

Taking the Fenchel conjugate of the pairing at a fixed parameter recovers the
corresponding decision section, so the sectionwise pairings determine the
bifunction. Image closure also gives joint convexity on the packed parameter
and decision coordinates, and properness gives a proper convex graph function.
-/

@[expose] public section

open scoped Matrix

/-- An image-closed convex bifunction satisfies Rockafellar convexity, avoids bottom,
and each decision section is fixed by the lower ball envelope. -/
def IsClosedConvexBifunction {m n : ℕ}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  Bifunction.IsRockafellarConvex F ∧ (∀ u x, F u x ≠ ⊥) ∧
    ∀ u, F u = ERealFunction.ballInfEnvelope (F u)

namespace Bifunction

variable {m n : ℕ}

/-- A graph-closed convex bifunction without bottom values is image-closed. -/
theorem imageClosed_of_closedConvex_of_noBot
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hClosed : ClosedConvexBifunction F) (hNoBot : ∀ u x, F u x ≠ ⊥) :
    IsClosedConvexBifunction F := by
  refine ⟨isRockafellarConvex_of_graphConvex
    (graphConvex_and_rawClosed_of_closedConvex hClosed hNoBot).1 hNoBot, hNoBot, ?_⟩
  intro u
  have hAppend : Continuous (fun x : Fin n → ℝ => Fin.append u x) := by
    apply continuous_pi
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa only [Fin.append_left] using
        (continuous_const : Continuous (fun _ : Fin n → ℝ => u j))
    · intro j
      simpa only [Fin.append_right] using
        (continuous_apply j : Continuous (fun x : Fin n → ℝ => x j))
  have hSection : LowerSemicontinuous (F u) := by
    simpa [Function.comp_def, bifunctionGraphFunction] using
      (hClosed.2.2.comp hAppend)
  exact (ERealFunction.ballInfEnvelope_eq_self_of_lowerSemicontinuous hSection).symm

private theorem lowerSemicontinuous_of_ballInfEnvelope_fixed
    {f : (Fin n → ℝ) → EReal} (hf : f = ERealFunction.ballInfEnvelope f) :
    LowerSemicontinuous f := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  apply Metric.isOpen_iff.mpr
  intro x hx
  change a < f x at hx
  rw [congrFun hf x, ERealFunction.ballInfEnvelope] at hx
  obtain ⟨ε, hε⟩ := lt_iSup_iff.mp hx
  refine ⟨ε.1, ε.2, ?_⟩
  intro y hy
  have hy' : ‖y - x‖ < ε.1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  exact hε.trans_le (iInf_le (fun w : {w : Fin n → ℝ // ‖w - x‖ < ε.1} => f w.1) ⟨y, hy'⟩)

/-- Each decision section of an image-closed convex bifunction is recovered by taking
the Fenchel conjugate of its pairing section. -/
theorem fenchelConjugate_pairing_eq_of_imageClosed
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hF : IsClosedConvexBifunction F) (u : Fin m → ℝ) :
    ERealConvex.fenchelConjugate (convexBifunctionClosedKernel F u) = F u :=
  fenchelConjugate_biconjugate_eq_of_closedConvex n (F u)
    (lowerSemicontinuous_of_ballInfEnvelope_fixed (hF.2.2 u))
    (ERealFunction.convexFunction_of_jensenConvexOn_univ (hF.1.1 u)) (hF.2.1 u)

private theorem weightedValue_ne_bot {t : EReal} {a : ℝ} (ha : 0 ≤ a) (ht : t ≠ ⊥) :
    (a : EReal) * t ≠ ⊥ := by
  rw [EReal.mul_ne_bot]
  exact ⟨Or.inl (EReal.coe_ne_bot _), Or.inr ht, Or.inl (EReal.coe_ne_top _),
    Or.inl (EReal.coe_nonneg.mpr ha)⟩

/-- An image-closed convex bifunction is jointly convex on its packed coordinates. -/
theorem convexBifunction_of_imageClosed
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (hF : IsClosedConvexBifunction F) :
    ConvexBifunction F := by
  apply ERealFunction.convexFunction_of_jensenConvexOn_univ
  intro z₁ z₂ _ _ a b ha hb hab _
  rcases ha.eq_or_lt with rfl | ha
  · simp_all
  rcases hb.eq_or_lt with rfl | hb
  · simp_all
  let u₁ : Fin m → ℝ := fun i => z₁ (Fin.castAdd n i)
  let u₂ : Fin m → ℝ := fun i => z₂ (Fin.castAdd n i)
  let x₁ : Fin n → ℝ := fun j => z₁ (Fin.natAdd m j)
  let x₂ : Fin n → ℝ := fun j => z₂ (Fin.natAdd m j)
  change F (a • u₁ + b • u₂) (a • x₁ + b • x₂) ≤ ↑a * F u₁ x₁ + ↑b * F u₂ x₂
  by_cases h₁ : F u₁ x₁ = ⊤
  · rw [h₁, EReal.coe_mul_top_of_pos ha,
      EReal.top_add_of_ne_bot (weightedValue_ne_bot hb.le (hF.2.1 u₂ x₂))]
    exact le_top
  by_cases h₂ : F u₂ x₂ = ⊤
  · rw [h₂, EReal.coe_mul_top_of_pos hb,
      EReal.add_top_of_ne_bot (weightedValue_ne_bot ha.le (hF.2.1 u₁ x₁))]
    exact le_top
  let r := (F u₁ x₁).toReal
  let s := (F u₂ x₂).toReal
  have hr : (r : EReal) = F u₁ x₁ := EReal.coe_toReal h₁ (hF.2.1 u₁ x₁)
  have hs : (s : EReal) = F u₂ x₂ := EReal.coe_toReal h₂ (hF.2.1 u₂ x₂)
  rw [← fenchelConjugate_pairing_eq_of_imageClosed hF (a • u₁ + b • u₂),
    fenchelConjugate_eq_iSup, ← hr, ← hs]
  refine iSup_le fun p => ?_
  let K := convexBifunctionClosedKernel F
  have h₁Lower : (((x₁ ⬝ᵥ p) - r : ℝ) : EReal) ≤ K u₁ p := by
    rw [EReal.coe_sub, hr]
    exact le_sSup ⟨x₁, rfl⟩
  have h₂Lower : (((x₂ ⬝ᵥ p) - s : ℝ) : EReal) ≤ K u₂ p := by
    rw [EReal.coe_sub, hs]
    exact le_sSup ⟨x₂, rfl⟩
  have hLower : ((a * ((x₁ ⬝ᵥ p) - r) + b * ((x₂ ⬝ᵥ p) - s) : ℝ) : EReal) ≤
      K (a • u₁ + b • u₂) p := by
    push_cast
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁Lower (EReal.coe_nonneg.mpr ha.le))
      (mul_le_mul_of_nonneg_left h₂Lower (EReal.coe_nonneg.mpr hb.le))).trans
        (hF.1.2 p (Set.mem_univ u₁) (Set.mem_univ u₂) ha.le hb.le hab (Set.mem_univ _))
  refine (EReal.sub_le_sub le_rfl hLower).trans_eq ?_
  rw [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  congr 1
  rw [dotProduct_comm p (a • x₁ + b • x₂), add_dotProduct, smul_dotProduct, smul_dotProduct]
  simp only [smul_eq_mul]
  ring

/-- An image-closed proper convex bifunction has a proper convex graph function on
its packed parameter and decision coordinates. -/
theorem properGraph_of_imageClosed
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hF : IsClosedConvexBifunction F) (hproper : IsProperConvexBifunction F) :
    ProperConvexFunctionOn Set.univ (bifunctionGraphFunction F) := by
  obtain ⟨u, x, hx⟩ := hproper.2
  exact (properGraph_iff (convexBifunction_of_imageClosed hF)).mpr
    ⟨hproper.1, u, x, hx.ne⟩

/-- Image-closed convex bifunctions with equal sectionwise Fenchel pairings are equal. -/
theorem eq_of_imageClosed_of_pairing_eq
    {F G : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hF : IsClosedConvexBifunction F) (hG : IsClosedConvexBifunction G)
    (hPairEq : ∀ u xStar, convexBifunctionClosedKernel F u xStar =
      convexBifunctionClosedKernel G u xStar) :
    F = G := by
  funext u
  rw [← fenchelConjugate_pairing_eq_of_imageClosed hF u,
    ← fenchelConjugate_pairing_eq_of_imageClosed hG u, funext (hPairEq u)]

end Bifunction
