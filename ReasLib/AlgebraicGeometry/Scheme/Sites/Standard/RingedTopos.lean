/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ringed
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.LowerShriek
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Hom
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous.SheafCompose

@[expose] public section
open AlgebraicGeometry CategoryTheory Functor Opposite
open scoped MorphismOfTopoiIn
noncomputable section
universe u

namespace AlgebraicGeometry.StandardTopology.Big

section RingedToposHom

variable (τ : StandardTopology) {T S : Scheme.{u}} (f : T ⟶ S)
variable [HasSheafify (τ.overTopology T) (Type u)]
variable [∀ P : (Over T)ᵒᵖ ⥤ Type u, (Over.map f).op.HasPointwiseRightKanExtension P]
variable [∀ P : (Over T)ᵒᵖ ⥤ RingCat.{u}, (Over.map f).op.HasPointwiseRightKanExtension P]
variable [(forget RingCat.{u}).PreservesRightKanExtensions (Over.map f).op]

end RingedToposHom

end AlgebraicGeometry.StandardTopology.Big

