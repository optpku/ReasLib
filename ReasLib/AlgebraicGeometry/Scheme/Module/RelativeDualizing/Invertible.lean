/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing.Invertible
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.FiberCriterion.FreeNeighborhood

/-!
# Invertibility of relative dualizing modules

This module brings together the algebra of invertibility for relative dualizing modules
and the affine-section constructions for schemes. It also exports the pullback theory
of invertible module sheaves and the finite free neighborhood criterion for finitely
presented sheaves using relative flatness and flatness on a scheme-theoretic fiber.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf

end AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf
