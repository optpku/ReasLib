/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AffineSpace.MorphismProperties
public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Operations

/-!
# Affine space and separated finite-type schemes

This module gathers affine space and smooth morphisms together with
operations on finite-type morphisms and the category of separated
finite-type schemes over a Noetherian base. The affine line is the
one-dimensional case of the affine-space construction.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver

variable {S : Scheme.{u}} [IsNoetherian S]

end AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver
