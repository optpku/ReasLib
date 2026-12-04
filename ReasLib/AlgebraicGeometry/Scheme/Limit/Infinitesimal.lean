/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.InverseSystem
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

/-!
# Inverse systems for infinitesimal thickenings

This module re-exports sequential inverse systems of commutative rings and
their transition-map conditions, including surjectivity and locally
nilpotent or eventually nilpotent kernels. It also re-exports finite-type
scheme morphisms, which are quasi-compact and locally of finite type.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Limit

end AlgebraicGeometry.Scheme.Limit
