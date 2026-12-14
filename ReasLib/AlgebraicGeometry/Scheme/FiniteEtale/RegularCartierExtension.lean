/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.CodimensionOneRamification
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Complement
public import ReasLib.AlgebraicGeometry.Scheme.Regular

/-!
# Imports for finite étale extension across Cartier divisors

This module brings together codimension-one ramification, effective Cartier
divisors and their open complements, and regular schemes. The regular-scheme API
expresses regularity through affine neighborhoods with regular coordinate rings
and gives local Noetherianity.
-/

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.FiniteEtale

end AlgebraicGeometry.Scheme.FiniteEtale
