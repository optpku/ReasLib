/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.RingTheory.RingHomProperties
public import ReasLib.AlgebraicGeometry.RingedSpace.Definition
public import ReasLib.RingTheory.RingHom.Local.Properties

/-!
# Prime spectra over a fixed base

For a commutative ring `A`, taking prime spectra sends an `A`-algebra to its
spectrum as a topological space over `Spec A`. This construction is
contravariant in the algebra and restricts to algebras whose structure map
induces isomorphisms on local rings.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace RingHom.IsIsoOnLocalRings

/-- The category of `A`-algebras whose structure map identifies local rings. -/
abbrev Under (A : CommRingCat.{u}) :=
  (toMorphismProperty IsIsoOnLocalRings).Under ⊤ A

end RingHom.IsIsoOnLocalRings

namespace AlgebraicGeometry.Spec

/-- Spec as a contravariant functor from `A`-algebras to topological spaces over `Spec A`. -/
def toOverTop (A : CommRingCat.{u}) : (Under A)ᵒᵖ ⥤ Over (topObj A) :=
  (Over.opEquivOpUnder A).inverse ⋙ Over.post toTop

/-- Spec as a functor from `A`-algebras identifying local rings to spaces over `Spec A`. -/
abbrev toOverTopOnLocalRings (A : CommRingCat.{u}) :
    (RingHom.IsIsoOnLocalRings.Under A)ᵒᵖ ⥤ Over (topObj A) :=
  (MorphismProperty.Under.forget (RingHom.toMorphismProperty RingHom.IsIsoOnLocalRings) ⊤ A).op ⋙
    toOverTop A

end AlgebraicGeometry.Spec
