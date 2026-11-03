/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.FieldTheory.IsAlgClosed.Basic

open CategoryTheory Opposite

universe u

@[expose] public section

namespace AlgebraicGeometry.Scheme.GeometricPoint

/-- The étale neighborhoods of a field-valued scheme morphism, represented by the category
of elements of its lift functor. -/
abbrev EtaleNeighborhoodOf {S : Scheme.{u}} {K : Type u} [Field K]
    (point : Spec (.of K) ⟶ S) :=
  (Etale.forget S ⋙ coyoneda.obj (op (Over.mk point))).Elements

namespace EtaleNeighborhood

end EtaleNeighborhood

end AlgebraicGeometry.Scheme.GeometricPoint
