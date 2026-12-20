/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.RelativeInterior.Regularity

/-!
# Strong relative interior of effective-domain differences

For functions with nonempty convex effective domains in a real Hilbert space,
five regularity conditions suffice to put the origin in the strong relative
interior of the difference of the domains. They cover the Attouch–Brézis cone
condition, membership of the origin in the core or interior, continuity of a
real representative on the first domain at a point of the second with an
ambient neighborhood in the first, and intersecting relative interiors in
finite dimension.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 15.
-/

public section

open Set Topology
open scoped Pointwise

universe u

namespace ERealFunction

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Five regularity alternatives for the difference of the effective domains of `f` and `g`.
The Attouch–Brézis cone condition equates the convex-cone hull of the difference with its closed
linear span. The other alternatives are origin membership in the core or interior of the
difference, a point in the effective domain of `g` with a ball inside the effective domain of `f`
where the real representative of `f` is continuous at the center, or intersecting relative
interiors of the effective domains in finite dimension. -/
@[expose] def effectiveDomainStrongRelativeInteriorRegularity
    (f g : H → Set.Ioi (⊥ : EReal)) : Prop :=
  let S := effectiveDomain f - effectiveDomain g
  cone S = (((Submodule.span ℝ S).topologicalClosure : Submodule ℝ H) : Set H) ∨
    (0 : H) ∈ core S ∨
    (0 : H) ∈ interior S ∨
    (∃ x ∈ effectiveDomain g, ∃ ρ : ℝ, 0 < ρ ∧
      Metric.ball x ρ ⊆ effectiveDomain f ∧
      ContinuousAt (fun y : H ↦ (f y : EReal).toReal) x) ∨
    (FiniteDimensional ℝ H ∧ (ri (effectiveDomain f) ∩ ri (effectiveDomain g)).Nonempty)

variable [hCompleteH : CompleteSpace H]

include hCompleteH in
/-- If the effective domains of `f` and `g` in a real Hilbert space are nonempty and convex,
any of the five regularity alternatives puts the origin in the strong relative interior of
the effective domain of `f` minus that of `g`. -/
theorem zero_mem_sri_sub_effectiveDomain_of_regularity
    {f g : H → Set.Ioi (⊥ : EReal)}
    (hf_nonempty : (effectiveDomain f).Nonempty) (hg_nonempty : (effectiveDomain g).Nonempty)
    (hf_convex : Convex ℝ (effectiveDomain f)) (hg_convex : Convex ℝ (effectiveDomain g))
    (hreg : effectiveDomainStrongRelativeInteriorRegularity f g) :
    (0 : H) ∈ sri (effectiveDomain f - effectiveDomain g) := by
  rw [effectiveDomainStrongRelativeInteriorRegularity] at hreg
  rcases hreg with hcone | hreg
  · exact (Convex.zero_mem_strongRelativeInterior_iff_cone_eq_closedSpan
      (hf_nonempty.sub hg_nonempty) (hf_convex.sub hg_convex)).2 hcone
  · have hregular :
        strongRelativeInteriorSubImageRegularity (effectiveDomain g) (effectiveDomain f)
          (ContinuousLinearMap.id ℝ H) := by
      rcases hreg with hcore | hint | hcont | hri
      · dsimp [strongRelativeInteriorSubImageRegularity]
        refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ?_
        simpa using hcore
      · exact strongRelativeInteriorSubImageRegularity_of_zero_mem_interior
          (ContinuousLinearMap.id ℝ H) (by simpa using hint)
      · rcases hcont with ⟨x, hxg, ρ, hρ, hball, _⟩
        have hx_int : x ∈ interior (effectiveDomain f) :=
          mem_interior_iff_mem_nhds.mpr <|
            Filter.mem_of_superset (Metric.ball_mem_nhds x hρ) hball
        have hinter :
            ((ContinuousLinearMap.id ℝ H) '' effectiveDomain g ∩
              interior (effectiveDomain f)).Nonempty :=
          ⟨x, ⟨⟨x, hxg, rfl⟩, hx_int⟩⟩
        dsimp [strongRelativeInteriorSubImageRegularity]
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <| Or.inr hinter
      · dsimp [strongRelativeInteriorSubImageRegularity]
        refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ?_
        simpa using hri
    simpa using (_root_.zero_mem_strongRelativeInterior_sub_image_of_regularity
      hg_nonempty hf_nonempty hg_convex hf_convex (ContinuousLinearMap.id ℝ H) hregular)

end ERealFunction
