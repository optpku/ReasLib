/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Factorization
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Reduced structures on image closures

This module packages the reduced induced structure on the closure of the range of a morphism,
and compares it with the scheme-theoretic image when the source is reduced.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The reduced induced scheme on the closure of the range of a morphism over a base scheme,
equipped with its structure morphism to that base. -/
noncomputable def reducedImageClosureOver
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) : Over S :=
  Over.mk
    ((Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure (Set.range f.left))).subschemeι ≫ Y.hom)

/-- The canonical inclusion of the reduced image closure into the target, as a morphism over
the base scheme. -/
noncomputable def reducedImageClosureιOver
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) : reducedImageClosureOver f ⟶ Y :=
  Over.homMk
    (Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure (Set.range f.left))).subschemeι (by rfl)

/-- A source point regarded as a point of the reduced closure of the morphism's image. -/
noncomputable def asReducedImageClosureOver
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) (x : X.left) :
    (reducedImageClosureOver f).left :=
  ⟨f.left x, subset_closure ⟨x, rfl⟩⟩

end AlgebraicGeometry.Scheme.Hom
