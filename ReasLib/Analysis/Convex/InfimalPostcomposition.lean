/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.FiberInfimum
public import ReasLib.Order.Minimizer

/-!
# Exactness of infimal postcomposition

Infimal postcomposition along a map takes the infimum of a function over
each fiber. For functions with values strictly above `⊥`, exactness at a
point means that a point in the fiber attains the infimum with finite
value. The module gives equivalent formulations in terms of a fiber
minimizer and defines exactness on the entire effective domain.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 12.
-/

@[expose] public section

open Set

universe u v

namespace ERealFunction

variable {H : Type u} {K : Type v}

/-- The infimal postcomposition of `f` along `L` at `y` is the infimum of the values of `f`
on the fiber `L ⁻¹' {y}`, after coercion to `EReal`. -/
theorem infimalPostcomposition_apply {α : Type*} [CoeTC α EReal]
    (L : H → K) (f : H → α) (y : K) :
    fiberInfimum L (fun x ↦ (f x : EReal)) y =
      sInf ((fun x ↦ (f x : EReal)) '' (L ⁻¹' {y})) :=
  rfl

namespace infimalPostcomposition

/-- Exactness at `y` means that the infimum on the fiber `L ⁻¹' {y}` is attained by a finite
value of `f`. -/
def ExactAt (L : H → K) (f : H → Set.Ioi (⊥ : EReal)) (y : K) : Prop :=
  ∃ x : H, x ∈ effectiveDomain f ∧ L x = y ∧ fiberInfimum L f.asEReal y = (f x : EReal)

/-- Exactness at `y` is equivalent to membership of `y` in the effective domain of the infimal
postcomposition, together with a point of the fiber `L ⁻¹' {y}` attaining the infimum. -/
theorem exactAt_iff_exists_eq (L : H → K) (f : H → Set.Ioi (⊥ : EReal)) (y : K) :
    ExactAt L f y ↔ y ∈ effective_domain (fiberInfimum L f.asEReal) ∧
      ∃ x : H, L x = y ∧ fiberInfimum L f.asEReal y = (f x : EReal) := by
  constructor
  · rintro ⟨x, hxdom, hxLy, hxy⟩
    refine ⟨mem_effective_domain.mpr ?_, ⟨x, hxLy, hxy⟩⟩
    rw [hxy]
    exact mem_effectiveDomain_iff.mp hxdom
  · rintro ⟨hy, x, hxLy, hxy⟩
    refine ⟨x, mem_effectiveDomain_iff.mpr ?_, hxLy, hxy⟩
    rw [← hxy]
    exact mem_effective_domain.mp hy

/-- Exactness at `y` is equivalent to the existence of a minimizer on the fiber `L ⁻¹' {y}`
where `f` is finite. -/
theorem exactAt_iff_exists_isMinOn (L : H → K) (f : H → Set.Ioi (⊥ : EReal)) (y : K) :
    ExactAt L f y ↔
      ∃ x ∈ L ⁻¹' {y}, x ∈ effectiveDomain f ∧ IsMinOn f.asEReal (L ⁻¹' {y}) x := by
  let fiber : Set H := L ⁻¹' {y}
  have happly : fiberInfimum L f.asEReal y = sInf (f.asEReal '' fiber) :=
    infimalPostcomposition_apply L f y
  constructor
  · rintro ⟨x, hxdom, hxLy, hxy⟩
    have hxmem : x ∈ fiber := by
      simpa [fiber] using hxLy
    have hsInf : f.asEReal x = sInf (f.asEReal '' fiber) := hxy.symm.trans happly
    refine ⟨x, hxmem, hxdom, ?_⟩
    rw [isMinOn_iff]
    intro z hzmem
    rw [hsInf]
    exact sInf_le (mem_image_of_mem f.asEReal hzmem)
  · rintro ⟨x, hxmem, hxdom, hmin⟩
    refine ⟨x, hxdom, ?_, ?_⟩
    · simpa [fiber] using hxmem
    · exact happly.trans (IsMinOn.eq_sInf_image hxmem hmin).symm

/-- Infimal postcomposition is exact if it is exact at every point of its effective domain. -/
def Exact (L : H → K) (f : H → Set.Ioi (⊥ : EReal)) : Prop :=
  ∀ ⦃y : K⦄, y ∈ effective_domain (fiberInfimum L f.asEReal) → ExactAt L f y

end infimalPostcomposition

end ERealFunction
