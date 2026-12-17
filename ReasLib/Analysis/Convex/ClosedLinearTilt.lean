/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Y. Nesterov, Lectures on Convex Optimization, §5.2.
-/

module

public import ReasLib.Analysis.Convex.ClosedWithTopFunction
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Linear tilts of closed convex objectives

The epigraph after a continuous linear tilt is the preimage of the original
epigraph under the linear map sending (x,r) to (x,r + L x).
-/

public section

open scoped WithTopConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subtracting a continuous linear functional from an objective on a fixed
domain preserves closed convexity of its extension by positive infinity. -/
theorem ClosedConvexFunction.sub_continuousLinearMap
    {D : Set E} {f : E → ℝ} (hf : ClosedConvexFunction (fenchelPrimalExtension D f))
    (L : E →L[ℝ] ℝ) :
    ClosedConvexFunction (fenchelPrimalExtension D (fun x ↦ f x - L x)) := by
  let T : (E × ℝ) →ₗ[ℝ] E × ℝ :=
    (LinearMap.fst ℝ E ℝ).prod
      (LinearMap.snd ℝ E ℝ + L.toLinearMap.comp (LinearMap.fst ℝ E ℝ))
  have ht : Continuous T :=
    continuous_fst.prodMk (continuous_snd.add (L.continuous.comp continuous_fst))
  have he :
      constrainedEpigraph D (fenchelPrimalExtension D (fun x ↦ f x - L x)) =
        T ⁻¹' constrainedEpigraph D (fenchelPrimalExtension D f) := by
    ext ⟨x, r⟩
    change (x ∈ D ∧ fenchelPrimalExtension D (fun z ↦ f z - L z) x ≤ (r : WithTop ℝ)) ↔
      x ∈ D ∧ fenchelPrimalExtension D f x ≤ ((r + L x : ℝ) : WithTop ℝ)
    apply and_congr_right
    intro hx
    rw [fenchelPrimalExtension_apply_of_mem hx, fenchelPrimalExtension_apply_of_mem hx,
      WithTop.coe_le_coe, WithTop.coe_le_coe]
    exact sub_le_iff_le_add
  unfold ClosedConvexFunction ClosedConvexOn at hf ⊢
  rw [dom_fenchelPrimalExtension] at hf ⊢
  rw [he]
  exact ⟨Set.Subset.rfl, hf.2.1.preimage ht, hf.2.2.linear_preimage T⟩

/-- The canonical extension of the finite representative recovers the original function. -/
theorem fenchelPrimalExtension_dom_withTopRealPart (f : E → WithTop ℝ) :
    fenchelPrimalExtension (dom f) (withTopRealPart f) = f := by
  funext y
  by_cases hy : y ∈ dom f
  · rw [fenchelPrimalExtension_apply_of_mem hy, coe_withTopRealPart hy]
  · rw [fenchelPrimalExtension_apply_of_not_mem hy]
    exact (not_lt_top_iff.mp hy).symm

/-- Characterize closed convexity by the ordinary epigraph over the specified domain. -/
theorem closedConvexFunction_fenchelPrimalExtension_iff {D : Set E} {f : E → ℝ} :
    ClosedConvexFunction (fenchelPrimalExtension D f) ↔
      IsClosed (constrainedEpigraph D (fun y ↦ (f y : WithTop ℝ))) ∧ ConvexOn ℝ D f := by
  have he : constrainedEpigraph D (fenchelPrimalExtension D f) =
      {p : E × ℝ | p.1 ∈ D ∧ f p.1 ≤ p.2} := by
    ext ⟨y,t⟩
    change (y ∈ D ∧ fenchelPrimalExtension D f y ≤ (t : WithTop ℝ)) ↔ _
    apply and_congr_right
    intro hy
    rw [fenchelPrimalExtension_apply_of_mem hy, WithTop.coe_le_coe]
  have he' : constrainedEpigraph D (fun y ↦ (f y : WithTop ℝ)) =
      {p : E × ℝ | p.1 ∈ D ∧ f p.1 ≤ p.2} := by
    ext ⟨y,t⟩
    exact and_congr_right fun _ => WithTop.coe_le_coe
  unfold ClosedConvexFunction ClosedConvexOn
  rw [dom_fenchelPrimalExtension,he,he']
  exact ⟨fun h => ⟨h.2.1,convexOn_of_convex_epigraph h.2.2⟩,
    fun h => ⟨Set.Subset.rfl,h.1,h.2.convex_epigraph⟩⟩

/-- Closedness of an ordinary sublevel of an extended objective. -/
theorem ClosedConvexFunction.isClosed_sublevel_extension {D : Set E} {f : E → ℝ}
    (hc : ClosedConvexFunction (fenchelPrimalExtension D f)) (a : ℝ) :
    IsClosed {y | y ∈ D ∧ f y ≤ a} := by
  have he : {y | y ∈ D ∧ f y ≤ a} =
      {y | fenchelPrimalExtension D f y ≤ (a : WithTop ℝ)} := by
    ext y
    by_cases hy : y ∈ D <;> simp [fenchelPrimalExtension,hy]
  rw [he]
  exact (hc.isClosed_convex_sublevelSet a).1
