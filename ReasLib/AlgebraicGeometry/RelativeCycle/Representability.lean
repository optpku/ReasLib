/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import ReasLib.AlgebraicGeometry.RelativeCycle.Functor
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Nagata.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.Presentation
public import ReasLib.CategoryTheory.Sites.Sheafification.Map

/-!
# The h-topology for relative cycle representability

For a base scheme `S`, this module equips the category of schemes locally of finite
type over `S` with a Grothendieck topology for studying relative cycle functors.
The definition `locallyOfFiniteTypeOverHTopology` restricts the big h-topology over
`S` along the forgetful functor to all schemes over `S`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeCycle

/-- The big `h` topology restricted to schemes locally of finite type over `S`. -/
def locallyOfFiniteTypeOverHTopology (S : Scheme.{u}) :
    GrothendieckTopology (Scheme.RelativeFiniteType S) :=
  (MorphismProperty.Over.forget (@LocallyOfFiniteType) ⊤ S).restrictedTopology
    ((Scheme.hPrecoverage.toGrothendieck).over S)

end AlgebraicGeometry.RelativeCycle
