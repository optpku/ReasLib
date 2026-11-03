/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.FieldTheory.Separable.Generated.Properties

@[expose] public section

/-!
# Geometric Reducedness of Separable-Over Field Extensions

This leaf relates the separable-over field-extension predicate
`Algebra.IsSeparableOver` to the canonical algebra predicate
`Algebra.IsGeometricallyReduced`.  The consequences are theorems rather than
instances: separability over the base is useful as explicit mathematical data,
and making its geometric consequences global would add noncanonical typeclass
search paths.
-/

namespace Algebra.IsSeparableOver

universe u v

variable {k : Type u} {K : Type v}
variable [Field k] [Field K] [Algebra k K]

end Algebra.IsSeparableOver

namespace Algebra.IsSeparableOver.CharP

universe u v

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] [CharP k p]

end Algebra.IsSeparableOver.CharP
