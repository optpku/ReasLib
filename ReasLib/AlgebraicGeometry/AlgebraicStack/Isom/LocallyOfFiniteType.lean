/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Isom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType

/-!
# Isomorphism spaces and finite type morphisms

This module re-exports the construction of the algebraic space of
isomorphisms between two objects of an algebraic stack over a scheme.
It also re-exports the locally finite type property for morphisms of
algebraic spaces, tested on commutative squares with étale vertical maps
from schemes, and the finite type property, which additionally requires
quasi-compactness.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.Isom

end AlgebraicGeometry.AlgebraicStack.Isom
