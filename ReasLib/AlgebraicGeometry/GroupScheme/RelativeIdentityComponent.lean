/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.GroupScheme
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.SectionComponent

/-!
# Relative identity component of a group scheme

The unit section selects an identity point in each fibre of the structure morphism.
The set `identityComponentLocus` consists of the images in the total space of the
connected components containing those points in their respective fibres.
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory MonObj
open AlgebraicGeometry.Scheme.Hom.Section
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.GroupScheme

/-- The relative identity component of a group scheme, as the fibrewise
connected-component locus of the unit section. -/
noncomputable def identityComponentLocus {S : Scheme.{u}} (G : GroupScheme S) :
    Set G.X.left :=
  componentLocus G.X.hom (η[G.X]).left (Over.w (η[G.X]))

end AlgebraicGeometry.GroupScheme
