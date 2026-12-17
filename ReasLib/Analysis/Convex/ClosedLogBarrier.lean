/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Y. Nesterov, Lectures on Convex Optimization, §5.4.5.
-/

module

public import ReasLib.Analysis.Convex.ClosedLinearTilt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Closedness of convex logarithmic barriers

A barrier may be defined piecewise outside its domain. A continuous
extension of the exponential of its negative that vanishes on the
boundary suffices for closedness of its extended-real epigraph.
-/

public section

open scoped WithTopConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An exponential certificate for closedness. The extension need
only be positive on the domain and can have arbitrary sign away from
its closure. -/
theorem ConvexOn.closedConvexFunction_of_exp_neg
    {D : Set E} {f g : E → ℝ} (hf : ConvexOn ℝ D f) (hg : Continuous g)
    (he : ∀ x ∈ D, g x = Real.exp (-f x))
    (hpos : ∀ x ∈ closure D, 0 < g x → x ∈ D) :
    ClosedConvexFunction (fenchelPrimalExtension D f) := by
  refine closedConvexFunction_fenchelPrimalExtension_iff.mpr ⟨?_, hf⟩
  have hset : constrainedEpigraph D (fun y ↦ (f y : WithTop ℝ)) =
      Prod.fst ⁻¹' closure D ∩ {p : E × ℝ | Real.exp (-p.2) ≤ g p.1} := by
    ext ⟨x,t⟩
    change (x ∈ D ∧ (f x : WithTop ℝ) ≤ t) ↔ x ∈ closure D ∧ Real.exp (-t) ≤ g x
    rw [WithTop.coe_le_coe]
    constructor
    · rintro ⟨hx,ht⟩
      exact ⟨subset_closure hx, (he x hx).symm ▸ Real.exp_le_exp.mpr (neg_le_neg ht)⟩
    · rintro ⟨hx,ht⟩
      have hmem := hpos x hx ((Real.exp_pos _).trans_le ht)
      rw [he x hmem, Real.exp_le_exp, neg_le_neg_iff] at ht
      exact ⟨hmem, ht⟩
  rw [hset]
  exact (isClosed_closure.preimage continuous_fst).inter
    (isClosed_le continuous_snd.neg.rexp (hg.comp continuous_fst))

/-- Closedness criterion for a convex negative log of a positive product. -/
theorem ConvexOn.closedConvexFunction_of_neg_log
    {D : Set E} {f g : E → ℝ} (hf : ConvexOn ℝ D f) (hg : Continuous g)
    (he : ∀ x ∈ D, 0 < g x ∧ f x = -Real.log (g x))
    (hpos : ∀ x ∈ closure D, 0 < g x → x ∈ D) :
    ClosedConvexFunction (fenchelPrimalExtension D f) := by
  refine hf.closedConvexFunction_of_exp_neg hg (fun x hx => ?_) hpos
  obtain ⟨h,eq⟩ := he x hx
  rw [eq, neg_neg, Real.exp_log h]
