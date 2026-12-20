/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Testing the identity via infinite cyclic retractions

A split retraction from `R` onto the infinite cyclic group induces a map from
`F ∗ R` to the free product of `F` with that cyclic group. If the family of
induced maps separates points, a word is the identity exactly when every map
sends it to the identity. A decision procedure for this universal test then
gives a decision procedure for equality with the identity.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 1.
-/

@[expose] public section

universe u v

open scoped Monoid.Coprod

/-- A split retraction of a group `R` onto the infinite cyclic group consists of a homomorphism
and a chosen homomorphic section whose composite with the retraction is the identity on
`Multiplicative ℤ`. -/
structure SplitToInfiniteCyclic (R : Type u) [Group R] where
  hom : R →* Multiplicative ℤ
  section_ : Multiplicative ℤ →* R
  id : hom.comp section_ = MonoidHom.id (Multiplicative ℤ)

namespace Monoid.Coprod

variable {F : Type u} {R : Type v} [Group F] [Group R]

/-- The homomorphism from `F ∗ R` to `F ∗ Multiplicative ℤ` induced by the identity on `F`
and the split retraction `ρ` on the parameter group `R`. -/
def inducedSplitRetraction (ρ : SplitToInfiniteCyclic R) : F ∗ R →* F ∗ Multiplicative ℤ :=
  map (MonoidHom.id F) ρ.hom

/-- The family of functions from `F ∗ R` to `F ∗ Multiplicative ℤ` underlying the induced
homomorphisms as the split retraction of `R` varies. -/
def inducedRetractionMaps (F : Type u) [Group F] (R : Type v) [Group R] :
    Set (F ∗ R → F ∗ Multiplicative ℤ) :=
  Set.range fun ρ : SplitToInfiniteCyclic R ↦
    (inducedSplitRetraction ρ : F ∗ R → F ∗ Multiplicative ℤ)

/-- If the maps induced by split retractions onto the infinite cyclic group separate points of
`F ∗ R`, then a word `w` sent to `1` by every such map is itself `1`. -/
theorem eq_one_of_forall_induced_retraction_eq_one
    (hsep : (inducedRetractionMaps F R).SeparatesPoints)
    (w : F ∗ R)
    (hw : ∀ ρ : SplitToInfiniteCyclic R, inducedSplitRetraction ρ w = 1) :
    w = 1 := by
  by_contra hw_ne
  rcases hsep hw_ne with ⟨f, ⟨ρ, rfl⟩, hf⟩
  exact hf ((hw ρ).trans (map_one (inducedSplitRetraction (F := F) ρ)).symm)

/-- If the maps induced by split retractions of `R` onto the infinite cyclic group separate points
of `F ∗ R`, a decision procedure for whether a word maps to `1` under every induced map gives a
decision procedure for whether the word equals `1` in `F ∗ R`. -/
@[reducible] def decidableEqOneOfInducedRetractionTest
    (hsep : (inducedRetractionMaps F R).SeparatesPoints)
    (htest : DecidablePred fun w : F ∗ R ↦
      ∀ ρ : SplitToInfiniteCyclic R, inducedSplitRetraction ρ w = 1) :
    DecidablePred fun w : F ∗ R ↦ w = 1 :=
  fun w ↦
    @decidable_of_iff (w = 1)
      (∀ ρ : SplitToInfiniteCyclic R, inducedSplitRetraction ρ w = 1)
      ⟨eq_one_of_forall_induced_retraction_eq_one hsep w, fun hw ρ ↦ by
        subst w
        exact map_one (inducedSplitRetraction ρ)⟩
      (htest w)

end Monoid.Coprod
