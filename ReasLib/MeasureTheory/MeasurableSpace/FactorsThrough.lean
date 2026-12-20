/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Measurability and factorization

An extended-real-valued function on a nonempty space is measurable for the
sigma-algebra pulled back along a map exactly when it factors through that map
by a measurable function on the codomain.

For a finite observation space, with measurable singletons in both codomains,
measurability for the pullback is equivalent to being constant on the fibers.
For real-valued functions, finite range of the observation map suffices for
fiberwise constancy to imply pullback measurability when singletons are measurable.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 1.
-/

open scoped MeasureTheory

universe u v

namespace Measurable

/-- An extended-real-valued function `g` is measurable for the pullback σ-algebra along `f`
if and only if it is exactly the composite `φ ∘ f` for a measurable extended-real-valued
function `φ` on the codomain of `f`. -/
public theorem iff_exists_eq_measurable_comp_ereal
    {Ω : Type u} {Ω' : Type v} [Nonempty Ω] [mΩ' : MeasurableSpace Ω']
    {f : Ω → Ω'} {g : Ω → EReal} :
    Measurable[mΩ'.comap f] g ↔ ∃ φ : Ω' → EReal, Measurable φ ∧ g = φ ∘ f := by
  constructor
  · intro hg
    classical
    -- Factor the real part and recover the two infinite values from their measurable fibers.
    obtain ⟨r, hr, hreal⟩ := hg.ereal_toReal.exists_eq_measurable_comp
    obtain ⟨sTop, hsTop, hTop⟩ :=
      MeasurableSpace.measurableSet_comap.mp (hg (measurableSet_singleton (⊤ : EReal)))
    obtain ⟨sBot, hsBot, hBot⟩ :=
      MeasurableSpace.measurableSet_comap.mp (hg (measurableSet_singleton (⊥ : EReal)))
    refine ⟨sTop.piecewise (fun _ => ⊤) (sBot.piecewise (fun _ => ⊥) (fun y => (r y : EReal))),
      Measurable.piecewise hsTop measurable_const
        (Measurable.piecewise hsBot measurable_const hr.coe_real_ereal), ?_⟩
    funext x
    have hxTop : f x ∈ sTop ↔ g x = ⊤ := by
      rw [← Set.mem_preimage, hTop, Set.mem_preimage, Set.mem_singleton_iff]
    have hxBot : f x ∈ sBot ↔ g x = ⊥ := by
      rw [← Set.mem_preimage, hBot, Set.mem_preimage, Set.mem_singleton_iff]
    rw [Function.comp_apply]
    by_cases ht : f x ∈ sTop
    · rw [Set.piecewise_eq_of_mem _ _ _ ht]
      exact hxTop.mp ht
    rw [Set.piecewise_eq_of_notMem _ _ _ ht]
    by_cases hb : f x ∈ sBot
    · rw [Set.piecewise_eq_of_mem _ _ _ hb]
      exact hxBot.mp hb
    rw [Set.piecewise_eq_of_notMem _ _ _ hb]
    have hxReal : (g x).toReal = r (f x) := congrFun hreal x
    rw [← hxReal, EReal.coe_toReal (mt hxTop.mpr ht) (mt hxBot.mpr hb)]
  · rintro ⟨φ, hφ, rfl⟩
    -- The map `f` is measurable from its pullback σ-algebra.
    exact hφ.comp (comap_measurable f)

open Set in
/-- If the observation space `Y` is finite and both codomains have measurable singletons,
then `g` is measurable for the pullback along `f` exactly when `g` is constant on each
fiber of `f`. -/
public theorem iff_factorsThrough_of_finite
    {X Y Z : Type*} [mY : MeasurableSpace Y] [Finite Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {f : X → Y} {g : X → Z} :
    Measurable[mY.comap f] g ↔ g.FactorsThrough f := by
  refine ⟨Measurable.factorsThrough, ?_⟩
  intro h s _
  refine MeasurableSpace.measurableSet_comap.mpr
    ⟨f '' (g ⁻¹' s), (Set.toFinite _).measurableSet, ?_⟩
  ext x
  change f x ∈ f '' (g ⁻¹' s) ↔ g x ∈ s
  constructor
  · rintro ⟨y, hy, hfy⟩
    exact h hfy ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- If a function factors through a history map with finite range, then
it is measurable with respect to the pullback σ-algebra of that history map. -/
public theorem of_factorsThrough_of_finiteRange
    {Ω β : Type*} [mβ : MeasurableSpace β] [MeasurableSingletonClass β]
    {f : Ω → β} {u : Ω → ℝ} (hu : u.FactorsThrough f) (hfin : (Set.range f).Finite) :
    Measurable[mβ.comap f] u := by
  intro s _
  have hImage : (f '' (u ⁻¹' s)).Finite :=
    hfin.subset (Set.image_subset_range f _)
  refine MeasurableSpace.measurableSet_comap.mpr
    ⟨f '' (u ⁻¹' s), hImage.measurableSet, ?_⟩
  ext x
  change f x ∈ f '' (u ⁻¹' s) ↔ u x ∈ s
  constructor
  · rintro ⟨y, hy, hfy⟩
    exact hu hfy ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

end Measurable
