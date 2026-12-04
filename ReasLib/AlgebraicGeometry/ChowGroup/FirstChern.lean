/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.LocallyFiniteSum
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.MeromorphicSection
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback

/-!
# Chow groups and divisors of meromorphic sections

This module reexports the interfaces for rational equivalence of locally finite sums
and for the Weil divisor and divisor class of a nonzero meromorphic section of an
invertible module on a locally Noetherian integral scheme. It also reexports the
preservation of invertibility under pullback of scheme modules.
-/

@[expose] public section

open CategoryTheory Function Set Topology
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace WeilDivisor

end WeilDivisor

namespace Scheme

namespace Modules

end Modules

end Scheme

end AlgebraicGeometry
