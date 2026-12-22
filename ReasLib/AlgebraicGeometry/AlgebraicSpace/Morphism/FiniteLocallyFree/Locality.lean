/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiCover.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine

/-!
# Characterizations of finite locally free morphisms of algebraic spaces

A morphism of algebraic spaces is finite locally free iff it is representable
and finite locally free, iff some surjective étale scheme atlas has finite
locally free projection, and iff some Zariski covering of the target has finite
locally free inverse images.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace FiniteLocallyFree

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

/-- The morphism is relatively representable and all its scheme base changes
are finite locally free. -/
def representable : Prop :=
  yoneda.relativelyRepresentable f ∧
    (over (@IsFiniteLocallyFree : MorphismProperty Scheme.{u})).presheaf f

/-- `representable f` means `f` is relatively representable and finite locally
free as a presheaf morphism. -/
theorem representable_iff : representable f ↔
    yoneda.relativelyRepresentable f ∧
      (over (@IsFiniteLocallyFree : MorphismProperty Scheme.{u})).presheaf f :=
  Iff.rfl

namespace representable

/-- Relative representability together with the finite locally free
presheaf condition witnesses `representable f`. -/
theorem of (hf : yoneda.relativelyRepresentable f)
    (h : (over (@IsFiniteLocallyFree : MorphismProperty Scheme.{u})).presheaf f) :
    representable f := ⟨hf, h⟩

/-- `representable f` supplies relative representability and the
finite locally free presheaf condition. -/
theorem spec (h : representable f) :
    yoneda.relativelyRepresentable f ∧
      (over (@IsFiniteLocallyFree : MorphismProperty Scheme.{u})).presheaf f :=
  h

end representable

namespace existsSurjectiveEtaleTarget

end existsSurjectiveEtaleTarget

namespace existsZariskiCover

end existsZariskiCover

end FiniteLocallyFree

end AlgebraicGeometry.AlgebraicSpace
