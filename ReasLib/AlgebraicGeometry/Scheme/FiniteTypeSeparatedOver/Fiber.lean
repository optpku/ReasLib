/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver.Morphism

/-!
# Fibers in separated finite-type geometry

This module re-exports the scheme-theoretic fiber construction, which pulls
a morphism back along the spectrum of the residue field at a point. It also
brings in separated finite-type schemes over a Noetherian base and the
finite-type morphism API.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver

end AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver
