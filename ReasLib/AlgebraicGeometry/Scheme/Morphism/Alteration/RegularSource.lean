/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Alteration
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.LocallyNoetherian
public import ReasLib.AlgebraicGeometry.Scheme.Regular

/-!
# Alterations and regular schemes

This module re-exports alterations of integral schemes and the theory of regular
schemes, alongside the normalization import for locally Noetherian schemes.
An alteration is proper and dominant and becomes finite over a nonempty open
of the target. Regularity is expressed by regular coordinate rings on an affine
open cover and implies local Noetherianity.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.IsAlteration

end AlgebraicGeometry.IsAlteration
