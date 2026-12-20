/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Sites.Sheafification

/-!
# Extension of scalars for étale module sheaves

`scalarExtensionSheaf` extends coefficients along a homomorphism of commutative
rings. It tensors the sections over each étale object with the new coefficient
ring and sheafifies the resulting presheaf of modules. The module also re-exports
constructibility for étale module sheaves.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u v

namespace CategoryTheory.Sheaf

noncomputable section

/-- The sheafification of pointwise extension of scalars along a ring homomorphism. -/
noncomputable def scalarExtensionSheaf
    {X : Scheme.{u}} {Λ Λ' : Type v} [CommRing Λ] [CommRing Λ']
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{v} Λ')]
    (f : Λ →+* Λ') (F : Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) :
    Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ') :=
  (presheafToSheaf X.smallEtaleTopology (ModuleCat.{v} Λ')).obj
    (F.obj ⋙ ModuleCat.extendScalars f)

namespace IsConstructibleEtaleModule

end IsConstructibleEtaleModule

end

end CategoryTheory.Sheaf
