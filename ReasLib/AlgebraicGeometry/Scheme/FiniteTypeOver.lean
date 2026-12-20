/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-! The full subcategory of finite-type schemes over a Noetherian base. -/

/-- The full category of schemes of finite type over a Noetherian scheme `S`. -/
abbrev FiniteTypeOver (S : Scheme.{u}) [IsNoetherian S] :=
  ObjectProperty.FullSubcategory (fun X : Over S ↦ Hom.FiniteType X.hom)

namespace FiniteTypeOver

variable {S : Scheme.{u}} [IsNoetherian S]

end FiniteTypeOver

end AlgebraicGeometry.Scheme
