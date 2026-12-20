/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Reduced closures of points

This file provides the canonical reduced induced scheme structure on the
closure of a point and its functorial maps along scheme morphisms.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PointClosure

variable {X Y Z : Scheme.{u}}

/-- The closed subset given by the closure of a singleton point. -/
def closedSubset {X : Scheme.{u}} (x : X) : Closeds X :=
  .closure ({x} : Set X)

/-- The canonical reduced induced scheme structure on the closure of a point. -/
noncomputable def reducedStructure {X : Scheme.{u}} (x : X) :
    ClosedSubschemeStructure (closedSubset x) :=
  ClosedSubschemeStructure.reduced (closedSubset x)

/-- The scheme with the reduced induced structure on the closure of a point. -/
noncomputable def scheme {X : Scheme.{u}} (x : X) : Scheme.{u} :=
  (reducedStructure x).subscheme

/-- The canonical closed immersion from the reduced point closure into the ambient scheme. -/
noncomputable def ι {X : Scheme.{u}} (x : X) : scheme x ⟶ X :=
  (reducedStructure x).ι

/-- The canonical inclusion of the reduced closure of a point is a closed immersion. -/
instance iota_isClosedImmersion {X : Scheme.{u}} (x : X) : IsClosedImmersion (ι x) :=
  inferInstanceAs (IsClosedImmersion (reducedStructure x).ideal.subschemeι)

/-- The canonical morphism between reduced point closures induced by a scheme morphism. -/
noncomputable def map (f : X ⟶ Y) (x : X) : scheme x ⟶ scheme (f x) :=
  IdealSheafData.subschemeMap
    (IdealSheafData.vanishingIdeal (closedSubset x))
    (IdealSheafData.vanishingIdeal (closedSubset (f x))) f <| by
      rw [IdealSheafData.map_vanishingIdeal]
      apply IdealSheafData.vanishingIdeal_antimono
      apply Closeds.closure_le.mpr
      simpa [closedSubset] using
        (image_closure_subset_closure_image (s := ({x} : Set X)) f.continuous)

/-- The map on reduced point closures with its target indexed by a specified image point. -/
noncomputable def mapOfEq (f : X ⟶ Y) (x : X) (y : Y) (h : f x = y) :
    scheme x ⟶ scheme y :=
  map f x ≫ eqToHom (congrArg (fun z : Y ↦ scheme z) h)

end AlgebraicGeometry.Scheme.PointClosure
