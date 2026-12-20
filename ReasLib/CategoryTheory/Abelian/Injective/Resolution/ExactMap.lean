/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# Degree-zero comparison for injective resolutions

Let `L` be an additive exact functor between abelian categories. Given an injective
resolution of `X` and one of `L.obj X`, the image under `L` of the first augmentation
is a monomorphism. Injectivity of the target resolution's degree-zero object extends
its augmentation along this monomorphism. The resulting private map is the
degree-zero step of a comparison between the mapped and target resolutions.
-/

@[expose] public section

noncomputable section

open CategoryTheory.Limits

universe u v u' v'

namespace CategoryTheory.InjectiveResolution.ExactMap

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {B : Type u'} [Category.{v'} B] [Abelian B]
variable (L : A ⥤ B) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
variable {X : A} (I : InjectiveResolution X) (J : InjectiveResolution (L.obj X))

set_option backward.privateInPublic true in
set_option backward.isDefEq.respectTransparency false in
/-- The augmentation of the target resolution extends across the mapped source augmentation. -/
private def zero : L.obj (I.cocomplex.X 0) ⟶ J.cocomplex.X 0 :=
  Injective.factorThru (J.ι.f 0) (L.map (I.ι.f 0))

end CategoryTheory.InjectiveResolution.ExactMap
