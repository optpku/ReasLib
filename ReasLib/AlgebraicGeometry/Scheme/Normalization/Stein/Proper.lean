/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Stein
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Connected.EtaleNeighborhood

/-!
# Imports for Stein factorization of proper morphisms

This module re-exports the relative normalization and relative spectrum
material used for Stein factorization. Its other public import brings in
geometric connectedness over finite separable field extensions and the use of
étale neighborhoods to realize such extensions of residue fields.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
