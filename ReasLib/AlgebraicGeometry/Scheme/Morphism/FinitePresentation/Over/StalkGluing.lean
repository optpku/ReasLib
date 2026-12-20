/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
public import Mathlib.CategoryTheory.Localization.Construction
public import Mathlib.AlgebraicGeometry.Stalk
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Limit.Preservation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Over
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite-presentation gluing over a stalk

This leaf packages the neighborhood index, punctured-stalk open, and categorical pullback used to
compare finite-presentation schemes near a point with gluing data over the open complement and the
local scheme.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open AlgebraicGeometry
open scoped AlgebraicGeometry
open scoped CategoryTheory.Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The opposite ordered index of open neighborhoods `W` of `s` containing a fixed open `U`. -/
abbrev OpenNeighborhoodIndex (S : Scheme.{u}) (U : S.Opens) (s : S) : Type u :=
  ({ W : S.Opens // U ≤ W ∧ s ∈ (W : Set S) })ᵒᵖ

namespace OpenNeighborhoodIndex

/-- The underlying open subset of an open-neighborhood index object. -/
abbrev toOpen {S : Scheme.{u}} {U : S.Opens} {s : S}
    (W : OpenNeighborhoodIndex S U s) : S.Opens :=
  W.unop.1

end OpenNeighborhoodIndex

/-- The open `Spec(𝒪_{S,s}) ×_S U`, i.e. the intersection of the canonical stalk scheme with
`U`. -/
abbrev stalkOpenIntersection (S : Scheme.{u}) (U : S.Opens) (s : S) :
    (Spec (S.presheaf.stalk s)).Opens :=
  (S.fromSpecStalk s) ⁻¹ᵁ U

namespace FinitePresentationOver.OpenNeighborhood

end FinitePresentationOver.OpenNeighborhood

namespace FinitePresentationOver

end FinitePresentationOver

namespace FinitePresentationOver.OpenNeighborhood

/-- The canonical maps from the stalk scheme to open neighborhoods commute with inclusions. -/
theorem stalkRestriction_compatibility
    (S : Scheme.{u}) (U : S.Opens) (s : S)
    {W W' : OpenNeighborhoodIndex S U s} (f : W ⟶ W') :
    W'.toOpen.fromSpecStalkOfMem s W'.unop.property.2 ≫
        S.homOfLE (leOfHom f.unop) =
      W.toOpen.fromSpecStalkOfMem s W.unop.property.2 := by
  apply (cancel_mono W.toOpen.ι).1
  simp only [Category.assoc, Scheme.homOfLE_ι, Scheme.Opens.fromSpecStalkOfMem_ι]

/-- The maps from the stalk-open intersection to any neighborhood agree over that neighborhood. -/
theorem intersection_commutes
    (S : Scheme.{u}) (U : S.Opens) (s : S) (W : OpenNeighborhoodIndex S U s) :
    ((S.fromSpecStalk s) ∣_ U) ≫ S.homOfLE W.unop.property.1 =
      (stalkOpenIntersection S U s).ι ≫
        W.toOpen.fromSpecStalkOfMem s W.unop.property.2 := by
  apply (cancel_mono W.toOpen.ι).1
  simp only [Category.assoc, Scheme.homOfLE_ι, Scheme.Opens.fromSpecStalkOfMem_ι,
    morphismRestrict_ι]

end FinitePresentationOver.OpenNeighborhood

end AlgebraicGeometry
