/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin.Relative
public import ReasLib.AlgebraicGeometry.ChowGroup.KeyFormula
public import ReasLib.AlgebraicGeometry.ChowGroup.LocallyFiniteSum
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme.Interchange

/-!
# Gysin imports for commutativity

This module reexports the relative Gysin imports alongside the key formula for
divisors of meromorphic sections and the interface for rational equivalence of
locally finite sums. It also exposes the zero-scheme imports for comparing the
two orders of taking zero loci.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

end AlgebraicGeometry.ChowGroup
