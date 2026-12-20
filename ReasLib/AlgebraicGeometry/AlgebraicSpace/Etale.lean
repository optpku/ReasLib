/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints

/-!
# Étale morphisms of algebraic spaces

A morphism of algebraic spaces is étale when postcomposition preserves étale morphisms
from schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism `f : X ⟶ Y` of algebraic spaces over `S` is étale if for every étale morphism
`φ` from a scheme to `X`, the composite `φ ≫ f` is étale as a morphism from a scheme to an
algebraic space. -/
@[mk_iff]
class Etale {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop where
  /-- Postcomposition with `f` preserves étale morphisms from schemes. -/
  of_etale {U : Over S} (φ : yoneda.obj U ⟶ X.functorOfPoints)
    (hφ : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf φ) :
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf (φ ≫ f)

namespace Etale

end Etale

end AlgebraicGeometry.AlgebraicSpace
