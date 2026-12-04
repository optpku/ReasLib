/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.GroupScheme.AbelianVariety.Projective
public import ReasLib.AlgebraicGeometry.GroupScheme.AbelianVariety.Smooth
public import ReasLib.AlgebraicGeometry.GroupScheme.Connected
public import ReasLib.AlgebraicGeometry.GroupScheme.GeometricallyIrreducible

/-!
# Imports for characterizations of abelian varieties

This module brings together the abelian variety API and results on smoothness,
projectivity, and quasi-projectivity. It also re-exports material on connectedness
and geometric irreducibility for group schemes over fields, along with the
`List.TFAE` API for expressing equivalences among propositions.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.AbelianVariety

variable {k : Type u} [Field k]

end AlgebraicGeometry.AbelianVariety
