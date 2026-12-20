/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Restriction
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Locally bounded complexes and derived modules on ringed spaces

Local boundedness is owned by isomorphism-stable object properties.  The complex and derived
interfaces are symmetric in the upper and lower directions; representative theorems form the
bridge between them.
-/

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

namespace CochainComplex

/-- Complexes which become bounded above on a neighborhood of every point. -/
@[stacks 09V7 "locally bounded-above complexes"]
def locallyBoundedAbove :
    ObjectProperty (_root_.CochainComplex (Modules X) ℤ) :=
  fun K ↦ ∀ x : X, ∃ U : Opens X.carrier, x ∈ U ∧
    _root_.CochainComplex.minus
      (Modules (X.restrict U.isOpenEmbedding))
      ((moduleRestrictionComplexToOpen X U).obj K)

/-- A complex is locally bounded above when it belongs to `locallyBoundedAbove`. -/
@[stacks 09V7 "locally bounded-above complex predicate"]
abbrev IsLocallyBoundedAbove
    (K : _root_.CochainComplex (Modules X) ℤ) : Prop :=
  locallyBoundedAbove K

/-- Locally bounded-above complexes, as a full subcategory. -/
abbrev LocallyBoundedAbove :=
  (locallyBoundedAbove (X := X)).FullSubcategory

namespace LocallyBoundedAbove

/-- The canonical inclusion of locally bounded-above complexes. -/
abbrev ι : LocallyBoundedAbove (X := X) ⥤
    _root_.CochainComplex (Modules X) ℤ :=
  ObjectProperty.ι _

end LocallyBoundedAbove

/-- Complexes which become bounded below on a neighborhood of every point. -/
def locallyBoundedBelow :
    ObjectProperty (_root_.CochainComplex (Modules X) ℤ) :=
  fun K ↦ ∀ x : X, ∃ U : Opens X.carrier, x ∈ U ∧
    _root_.CochainComplex.plus
      (Modules (X.restrict U.isOpenEmbedding))
      ((moduleRestrictionComplexToOpen X U).obj K)

/-- A complex is locally bounded below when it belongs to `locallyBoundedBelow`. -/
abbrev IsLocallyBoundedBelow
    (K : _root_.CochainComplex (Modules X) ℤ) : Prop :=
  locallyBoundedBelow K

/-- Locally bounded-below complexes, as a full subcategory. -/
abbrev LocallyBoundedBelow :=
  (locallyBoundedBelow (X := X)).FullSubcategory

namespace LocallyBoundedBelow

/-- The canonical inclusion of locally bounded-below complexes. -/
abbrev ι : LocallyBoundedBelow (X := X) ⥤
    _root_.CochainComplex (Modules X) ℤ :=
  ObjectProperty.ι _

end LocallyBoundedBelow

/-- The neighborhoodwise characterization of local boundedness above. -/
theorem isLocallyBoundedAbove_iff
    (K : _root_.CochainComplex (Modules X) ℤ) :
    IsLocallyBoundedAbove K ↔
      ∀ x : X, ∃ U : Opens X.carrier, x ∈ U ∧
        _root_.CochainComplex.minus
          (Modules (X.restrict U.isOpenEmbedding))
          ((moduleRestrictionComplexToOpen X U).obj K) := Iff.rfl

/-- The neighborhoodwise characterization of local boundedness below. -/
theorem isLocallyBoundedBelow_iff
    (K : _root_.CochainComplex (Modules X) ℤ) :
    IsLocallyBoundedBelow K ↔
      ∀ x : X, ∃ U : Opens X.carrier, x ∈ U ∧
        _root_.CochainComplex.plus
          (Modules (X.restrict U.isOpenEmbedding))
          ((moduleRestrictionComplexToOpen X U).obj K) := Iff.rfl

/-- Local boundedness above is invariant under isomorphisms of complexes. -/
instance locallyBoundedAbove_isClosedUnderIsomorphisms :
    (locallyBoundedAbove (X := X)).IsClosedUnderIsomorphisms where
  of_iso := by
    intro K L e hK x
    obtain ⟨U, hx, hU⟩ := hK x
    exact ⟨U, hx, ObjectProperty.prop_of_iso _
      ((moduleRestrictionComplexToOpen X U).mapIso e) hU⟩

/-- Local boundedness below is invariant under isomorphisms of complexes. -/
instance locallyBoundedBelow_isClosedUnderIsomorphisms :
    (locallyBoundedBelow (X := X)).IsClosedUnderIsomorphisms where
  of_iso := by
    intro K L e hK x
    obtain ⟨U, hx, hU⟩ := hK x
    exact ⟨U, hx, ObjectProperty.prop_of_iso _
      ((moduleRestrictionComplexToOpen X U).mapIso e) hU⟩

/-- Transport local boundedness above along an isomorphism. -/
theorem IsLocallyBoundedAbove.of_iso
    {K L : _root_.CochainComplex (Modules X) ℤ}
    (hK : IsLocallyBoundedAbove K) (e : K ≅ L) :
    IsLocallyBoundedAbove L :=
  ObjectProperty.prop_of_iso locallyBoundedAbove e hK

/-- Transport local boundedness below along an isomorphism. -/
theorem IsLocallyBoundedBelow.of_iso
    {K L : _root_.CochainComplex (Modules X) ℤ}
    (hK : IsLocallyBoundedBelow K) (e : K ≅ L) :
    IsLocallyBoundedBelow L :=
  ObjectProperty.prop_of_iso locallyBoundedBelow e hK

/-- A globally bounded-above complex is locally bounded above. -/
theorem isLocallyBoundedAbove_of_minus
    {K : _root_.CochainComplex (Modules X) ℤ}
    (hK : _root_.CochainComplex.minus (Modules X) K) :
    IsLocallyBoundedAbove K := by
  obtain ⟨n, hn⟩ := hK
  intro x
  refine ⟨⊤, by trivial, n, ?_⟩
  infer_instance

/-- A globally bounded-below complex is locally bounded below. -/
theorem isLocallyBoundedBelow_of_plus
    {K : _root_.CochainComplex (Modules X) ℤ}
    (hK : _root_.CochainComplex.plus (Modules X) K) :
    IsLocallyBoundedBelow K := by
  obtain ⟨n, hn⟩ := hK
  intro x
  refine ⟨⊤, by trivial, n, ?_⟩
  infer_instance

end CochainComplex

namespace ModuleDerived

namespace LocallyBoundedAbove

end LocallyBoundedAbove

namespace LocallyBoundedBelow

end LocallyBoundedBelow

end ModuleDerived

namespace CochainComplex

end CochainComplex

end AlgebraicGeometry.RingedSpace
