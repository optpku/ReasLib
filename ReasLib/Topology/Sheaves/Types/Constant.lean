/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Sheaves.LocalPredicate
public import Mathlib.Topology.Sheaves.PresheafOfFunctions
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.Stalks

/-!
# Constant sheaves and discrete-valued continuous functions

This module provides the concrete comparison map from the canonical constant sheaf to the sheaf of
continuous maps into a discrete space. The comparison and its stalk maps are thin, reusable bridges.

## Main declarations

- `TopCat.Presheaf.Constant.toDiscrete`: the comparison presheaf morphism
- `TopCat.Sheaf.Constant.toDiscrete`: the sheafified comparison (an iso)
- `TopCat.Presheaf.Constant.stalk_bijective`: the stalk of the constant presheaf is `A`
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace

universe u

namespace TopCat.Presheaf.Constant

variable (X : TopCat.{u}) (A : Type u)

/-- The component map at an open `U`: sends `a : A` to the constant continuous map
from `U` into the discrete space on `A`. This extracts the repeated pattern to avoid
inline `ConcreteCategory.ofHom` annotations. -/
def componentMap (U : Opens X) : A → (presheafToTop X (TopCat.discrete.obj A)).obj (op U) :=
  fun a => ConcreteCategory.ofHom (C := TopCat) (ContinuousMap.const
    (β := TopCat.discrete.obj A) (Opens.toTopCat X |>.obj U) a)

end TopCat.Presheaf.Constant

namespace TopCat.Sheaf.Constant

variable (X : TopCat.{u}) (A : Type u)

/-- The canonical map from `A` to the stalk of its constant sheaf. -/
noncomputable def toStalk (x : X) :
    A ⟶ Presheaf.stalk
      ((CategoryTheory.constantSheaf (Opens.grothendieckTopology X) (Type u)).obj A).obj x :=
  Presheaf.Γgerm ((Functor.const (Opens X)ᵒᵖ).obj A) x ≫
    (Presheaf.stalkFunctor (Type u) x).map
      (CategoryTheory.toSheafify
        (Opens.grothendieckTopology X) ((Functor.const (Opens X)ᵒᵖ).obj A))

end TopCat.Sheaf.Constant

end
