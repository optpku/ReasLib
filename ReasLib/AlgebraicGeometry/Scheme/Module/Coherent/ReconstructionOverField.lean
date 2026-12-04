/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.CategoryTheory.Equivalence
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Linearity

/-!
# Ingredients for coherent reconstruction over a field

This module re-exports finite-type and separated scheme morphisms, invertible
scheme modules, and linearity for module sheaves over a field. The geometric
hypotheses concern the morphism to the spectrum of the field. Invertibility
means having an inverse under the tensor product of module sheaves.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
