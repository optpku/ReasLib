/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.Directed
public import ReasLib.AlgebraicGeometry.Scheme.Cover.AffineFamily.Refinement.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Cover.H.Affine

/-!
# Directed-affine descent of h coverings

Finite affine h-covering families, their refinements, and equality of
refinements descend along directed inverse limits of affine schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.HCovering.Affine

noncomputable section

namespace Refinement

end Refinement

end

end AlgebraicGeometry.Scheme.HCovering.Affine
