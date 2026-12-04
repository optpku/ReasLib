/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Contraction.RimSchlessinger
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Noetherian.TangentSpace

/-!
# Tangent spaces in algebraic-space contraction

This module reexports the Rim–Schlessinger comparison setup, tangent-space
constructions for functors on locally Noetherian schemes, and the
finite-dimensional vector space predicate. At a field-valued point, the
tangent construction restricts the functor to spectra of local Artinian
algebras and considers lifts of that point to the dual numbers.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Over

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ContractionSituation

variable {S : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian S]

end AlgebraicGeometry.AlgebraicSpace.ContractionSituation
