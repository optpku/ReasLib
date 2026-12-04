/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.Perfect
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Topology.RegularLocus

/-!
# Regular loci over perfect fields

This module brings together perfect fields, schemes locally of finite type over
a field, and pointwise smoothness. It re-exports the regular and singular loci
of a scheme, defined by the regularity of its local rings.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

section

variable {k : Type u} [Field k] [PerfectField k]

namespace SchemeOverField

namespace RegularLocus

end RegularLocus

end SchemeOverField

end

end AlgebraicGeometry
