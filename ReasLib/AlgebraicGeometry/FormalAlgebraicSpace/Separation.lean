/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable

/-!
# Separation conditions for morphisms of presheaves over a scheme

For morphisms of presheaves on the over-category of a scheme, separatedness and
quasi-separatedness record representable properties of the relative pullback
diagonal. These predicates apply in particular to morphisms of formal algebraic
spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

/-- A morphism of presheaves over a scheme is separated when its relative pullback
diagonal is a representable closed immersion. -/
@[mk_iff]
class Separated {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) : Prop where
  /-- The relative pullback diagonal is a representable closed immersion. -/
  isClosedImmersion_diagonal :
    (over (@AlgebraicGeometry.IsClosedImmersion : MorphismProperty Scheme.{u})).presheaf
      (pullback.diagonal f)

/-- A morphism of presheaves over a scheme is quasi-separated when its relative pullback
diagonal is a representable quasi-compact morphism. -/
@[mk_iff]
class QuasiSeparated {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) : Prop where
  /-- The relative pullback diagonal is a representable quasi-compact morphism. -/
  quasiCompact_diagonal :
    (over (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u})).presheaf
      (pullback.diagonal f)

namespace Separated

end Separated

namespace QuasiSeparated

end QuasiSeparated

end AlgebraicGeometry.FormalAlgebraicSpace
