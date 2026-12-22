/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SmallSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Coproduct
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import ReasLib.CategoryTheory.Limits.ChosenPullback.Canonical
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Sheafification

/-!
# Descent data as sheaves over an algebraic space

An fppf covering of algebraic spaces identifies descent data with small-valued fppf
sheaves over the base space whose covering pullbacks are algebraic spaces. Gluing
is the universe-preserving sheafification of the coequalizer of the coproduct
relation determined by the descent comparisons.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open AlgebraicGeometry.AlgebraicSpace.ReasLibPullback
open AlgebraicGeometry.Scheme.FppfSheafification

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

namespace DescentData

variable {I : Type v} {S : Scheme.{u}} {X : AlgebraicSpace S}
variable (Xᵢ : I → AlgebraicSpace S) (f : ∀ i, Xᵢ i ⟶ X)

/-- A sheaf `F` over `toSmallSheaf X` is locally an algebraic space along `{Xᵢ → X}` when
each fibre product `Xᵢ ×_X F` is an algebraic space. -/
def locallyAlgebraicSpaceAlong : ObjectProperty (Over (toSmallSheaf X)) :=
  fun F ↦ ∀ i, IsAlgebraicSpace (pullback (toSmallSheafMap (f i)) F.hom).obj

/-- Membership in `locallyAlgebraicSpaceAlong` is componentwise algebraicity of the
fibre products `Xᵢ ×_X F`. -/
theorem mem_locallyAlgebraicSpaceAlong_iff (F : Over (toSmallSheaf X)) :
    locallyAlgebraicSpaceAlong Xᵢ f F ↔
      ∀ i, IsAlgebraicSpace (pullback (toSmallSheafMap (f i)) F.hom).obj :=
  Iff.rfl

/-- The category of sheaves on `(Sch/S)_fppf` over `X` whose pullbacks along the family
`{Xᵢ → X}` are algebraic spaces. -/
abbrev LocallyAlgebraicSpaceAlong :=
  (locallyAlgebraicSpaceAlong Xᵢ f).FullSubcategory

variable [Small.{u} I]

-- Local declaration justification (metaprogramming implementation): make the private
-- compatibility proof available inside exposed constructors while retaining its private name.

-- Local declaration justification (metaprogramming implementation): the exposed map uses
-- a private compatibility theorem only in its proof field, without publishing proof-only API.

/-- The sheaf fibre product `Xᵢ ×_X F` is an algebraic space. -/
instance instIsAlgebraicSpace_sheafFiber (F : LocallyAlgebraicSpaceAlong Xᵢ f) (i : I) :
    IsAlgebraicSpace (pullback (toSmallSheafMap (f i)) F.obj.hom).obj :=
  F.property i

/-- The algebraic space `Xᵢ ×_X F` associated to a sheaf over `X` whose pullbacks along
the covering family are algebraic spaces. -/
def sheafFiber (F : LocallyAlgebraicSpaceAlong Xᵢ f) (i : I) : AlgebraicSpace S :=
  ofIsAlgebraicSpace (pullback (toSmallSheafMap (f i)) F.obj.hom).obj

/-- The structure morphism `Xᵢ ×_X F ⟶ Xᵢ` is the first projection of the sheaf
fibre product. -/
def fiberToCover (F : LocallyAlgebraicSpaceAlong Xᵢ f) (i : I) :
    sheafFiber Xᵢ f F i ⟶ Xᵢ i :=
  (pullback.fst (toSmallSheafMap (f i)) F.obj.hom).hom

/-- The structure morphism `Xᵢ ×_X F ⟶ F` is the second projection of the sheaf
fibre product. -/
def fiberToSheaf (F : LocallyAlgebraicSpaceAlong Xᵢ f) (i : I) :
    toSmallSheaf (sheafFiber Xᵢ f F i) ⟶ F.obj.left :=
  ObjectProperty.homMk (pullback.snd (toSmallSheafMap (f i)) F.obj.hom).hom

-- Local declaration justification (metaprogramming implementation): make the private
-- compatibility proof available inside exposed constructors while retaining its private name.

-- Local declaration justification (metaprogramming implementation): the exposed map uses
-- a private compatibility theorem only in its proof field, without publishing proof-only API.

-- Local declaration justification (metaprogramming implementation): make the private
-- compatibility proof available inside exposed constructors while retaining its private name.

-- Local declaration justification (metaprogramming implementation): the exposed map uses
-- a private compatibility theorem only in its proof field, without publishing proof-only API.

-- Local declaration justification (metaprogramming implementation): make the private
-- compatibility proof available inside exposed constructors while retaining its private name.

-- Local declaration justification (metaprogramming implementation): the exposed map uses
-- a private compatibility theorem only in its proof field, without publishing proof-only API.

-- Local declaration justification (metaprogramming implementation): make the private
-- compatibility proof available inside exposed constructors while retaining its private name.

-- Local declaration justification (metaprogramming implementation): the exposed map uses
-- a private compatibility theorem only in its proof field, without publishing proof-only API.

end DescentData

end AlgebraicGeometry.AlgebraicSpace
