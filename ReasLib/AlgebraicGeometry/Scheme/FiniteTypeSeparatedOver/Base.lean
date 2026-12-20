/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver
public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeOver

/-!
# Forgetting separatedness over a Noetherian base

`toFiniteTypeOver` regards a separated finite-type scheme over a Noetherian
scheme as an object of the full subcategory of finite-type schemes over that
base. `homToFiniteTypeOver` gives the same map over the base between the
resulting objects.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver

variable {S : Scheme.{u}} [IsNoetherian S]

/-- Forget separatedness and retain only finite type over the base. -/
def toFiniteTypeOver (X : FiniteTypeSeparatedOver S) : FiniteTypeOver S :=
  ⟨X.obj, X.property.2⟩

/-- A morphism of separated finite-type schemes, regarded as a finite-type morphism. -/
def homToFiniteTypeOver {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y) :
    toFiniteTypeOver X ⟶ toFiniteTypeOver Y := ObjectProperty.homMk f.hom

end AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver
