/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Artinian.Local
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Noetherian.Objects

/-! The Rim-Schlessinger condition for set-valued functors on locally Noetherian schemes. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite ObjectProperty

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Over

section Comparison

variable {S : Scheme.{u}}
variable (F : (locallyNoetherian S).FullSubcategoryᵒᵖ ⥤ Type v)
variable {X X' Y Y' : Over S}
variable [IsSpecLocalArtinian X.left] [IsSpecLocalArtinian X'.left]
  [IsSpecLocalArtinian Y.left] [IsSpecLocalArtinian Y'.left]
variable [Scheme.Hom.FiniteType X.hom] [Scheme.Hom.FiniteType X'.hom]
  [Scheme.Hom.FiniteType Y.hom] [Scheme.Hom.FiniteType Y'.hom]
variable {toX' : X ⟶ X'} {toY : X ⟶ Y} {fromX' : X' ⟶ Y'} {fromY : Y ⟶ Y'}
variable [IsClosedImmersion toX'.left]

end Comparison

end AlgebraicGeometry.Scheme.Over
