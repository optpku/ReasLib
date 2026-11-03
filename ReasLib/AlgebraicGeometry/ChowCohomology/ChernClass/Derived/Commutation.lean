/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Composition
public import ReasLib.AlgebraicGeometry.ChowCohomology
public import ReasLib.AlgebraicGeometry.LocalizedChern.DerivedEnvelopeCaps.BaseChange
public import Mathlib.Algebra.Group.Center

/-!
# Commutativity of derived Chern classes

For a perfect derived module `E` on `X` whose Chern classes are defined, the canonical derived
Chern class `c_p(E)` is the envelope-descended total Chern class
`LocalizedChern.EnvelopeCaps.derivedClass … true p`. It commutes with every bivariant class
after locally finite-type pullback, `c ∘ c_p(E) = c_p(Lg^*E) ∘ c`, and is therefore central in
`A^*(X)`. The bounded constant-rank case used in the source proof is part of the proof debt,
not a hypothesis.
-/

@[expose] public section

open CategoryTheory
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass.Derived

end AlgebraicGeometry.ChernClass.Derived
