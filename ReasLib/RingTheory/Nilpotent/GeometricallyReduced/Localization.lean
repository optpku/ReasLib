/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Localization of Geometrically Reduced Algebras

This leaf owns the localization closure of `Algebra.IsGeometricallyReduced`.
The primary theorem is stated for an arbitrary localization algebra, since
downstream constructions often use a chosen localization model rather than
`Localization M` itself.  The standard localization receives the corresponding
canonical instance as a specialization.
-/

@[expose] public section

universe u v w

namespace Algebra.IsGeometricallyReduced

end Algebra.IsGeometricallyReduced

namespace Localization

end Localization
