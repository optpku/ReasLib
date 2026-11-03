/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Defs.Induced
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology

/-!
# Universal homeomorphisms of algebraic spaces

A morphism of algebraic spaces is a universal homeomorphism when every base change
induces a homeomorphism on underlying point spaces. The canonical topology on
`Points` comes from its canonical instance. Equivalent presentations of that topology
remain explicit parameters in the characterization theorems.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
  CategoryTheory.MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace UniversalHomeomorphism

end UniversalHomeomorphism

end AlgebraicGeometry.AlgebraicSpace
