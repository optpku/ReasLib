/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FundamentalGroup
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# Closed immersions and the étale fundamental group

This module brings together affine schemes and closed immersions with the
geometric fiber functors used in the étale fundamental group. It also
re-exports schemes over a field and the prime fields `ZMod p`.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {p : ℕ} [Fact p.Prime]

end AlgebraicGeometry.SchemeOverField
