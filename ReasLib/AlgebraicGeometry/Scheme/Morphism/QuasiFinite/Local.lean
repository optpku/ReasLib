/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite
public import ReasLib.RingTheory.RingHom.FiniteType.QuasiFinite

/-!
# Local finite-type quasi-finiteness

This file relates local finite type together with finite-fibre local
quasi-finiteness to a local property of ring homomorphisms. It records affine,
open-cover, affine-open-cover, and restriction criteria.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom.FiniteType

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom.FiniteType
