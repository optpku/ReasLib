/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent

/-!
# Stalks and exactness for quasi-coherent modules

This module re-exports the quasi-coherent category on a scheme, stalks of
module sheaves, and exactness and short exactness for short complexes.
The stalk imports provide the module structure over the commutative ring
stalk and identify the underlying additive stalk of the unit module with
that of the ring sheaf.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.QCoh

end AlgebraicGeometry.Scheme.QCoh
