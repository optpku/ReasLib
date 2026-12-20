/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Limits/Shapes/IsTerminal.lean
  StacksCore/CategoryTheory/Limits/Shapes/ZeroMorphisms.lean
  StacksCore/CategoryTheory/Limits/Shapes/FiniteProducts.lean
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.Data.Set.Finite.Basic
import ReasLib.Tactic.StacksAttribute

/-! # Initial objects, zero morphisms and coproducts with finite support -/

@[expose] public section

namespace CategoryTheory.Limits.IsInitial

variable {C : Type*} [Category* C]

/-- A monomorphism into an initial object is an isomorphism: it is split epi
(`IsInitial.isSplitEpi_to`). -/
lemma isIso_of_mono {Y Z : C} (hZ : IsInitial Z) (g : Y ⟶ Z) [Mono g] : IsIso g :=
  have := hZ.isSplitEpi_to g
  isIso_of_mono_of_isSplitEpi g

/-- The source of a monomorphism into an initial object is initial. -/
noncomputable def ofMono {Y Z : C} (hZ : IsInitial Z) (g : Y ⟶ Z) [Mono g] : IsInitial Y :=
  have := hZ.isIso_of_mono g
  hZ.ofIso (asIso g).symm

end CategoryTheory.Limits.IsInitial

add_to_stacks 00ZZ CategoryTheory.Limits.IsInitial.isZero
add_to_stacks 00ZZ CategoryTheory.Limits.IsTerminal.isZero
add_to_stacks 00ZZ CategoryTheory.Limits.IsZero.iff_id_eq_zero

namespace CategoryTheory

variable {C : Type*} [Category* C] [Limits.HasZeroMorphisms C]

/-- If `Z` is a zero object, then a morphism `α : y ⟶ z` factors through `Z` if
and only if `α = 0`. -/
@[stacks 00ZZ "part 2"]
theorem factors_through_zero_iff_eq_zero
    (Z : C) (hZ : Limits.IsZero Z) {y z : C} (α : y ⟶ z) :
    (∃ (f : y ⟶ Z) (g : Z ⟶ z), α = f ≫ g) ↔ α = 0 := by
  refine ⟨fun ⟨f, g, hα⟩ => ?_, fun h => ⟨0, 0, by rw [h, Limits.zero_comp]⟩⟩
  rw [hα, hZ.eq_of_src g 0, Limits.comp_zero]

end CategoryTheory

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C]

/-- A family that is zero outside a finite set of indices has a coproduct when finite coproducts
exist. -/
theorem hasCoproduct_of_finite_not_isZero {J : Type*} [HasFiniteCoproducts C] (f : J → C)
    (hf : {j | ¬ IsZero (f j)}.Finite) : HasCoproduct f :=
  HasColimit.mk
    { cocone := Cofan.mk (∐ fun j : hf.toFinset => f j) fun j =>
        open scoped Classical in
        if h : IsZero (f j) then h.to_ _
        else Sigma.ι (fun j : hf.toFinset => f j) ⟨j, hf.mem_toFinset.2 h⟩
      isColimit := Cofan.IsColimit.mk _ (fun t => Sigma.desc fun j : hf.toFinset => t.inj j)
        (fun t j => by
          by_cases h : IsZero (f j)
          · exact h.eq_of_src _ _
          · simp [h])
        (fun t m hm => Sigma.hom_ext (f := fun j : hf.toFinset => f j) _ _ fun j => by
          have hj : ¬ IsZero (f j) := hf.mem_toFinset.1 j.2
          simpa [hj] using hm j) }

end CategoryTheory.Limits
