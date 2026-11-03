/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedAffineSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.DoubleAlong.QuasiSeparated
import Mathlib.Tactic.CrossRefAttribute

/-!
# Affine space with its zero section doubled

This module specializes the general doubling construction to the complement
of the zero section in affine space.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedAffineSpace.DoubleAlong

section CommRing

variable (ι : Type u) (k : Type u) [CommRing k]

namespace globalSectionsComparison

end globalSectionsComparison

end CommRing

section Field

variable (ι : Type u) (k : Type u) [Field k]

end Field

section Infinite

variable (ι : Type u) [Infinite ι] (k : Type u) [CommRing k] [Nontrivial k]

end Infinite

end AlgebraicGeometry.PuncturedAffineSpace.DoubleAlong
