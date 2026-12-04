/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Proper

/-!
# Cycles on fibres and proper closed subsets

This module brings together the cycle group and support API for scheme-theoretic
fibres and the properness predicate for closed subsets. The dimension function on
a fibre uses relative dimension over its residue field. Properness of a closed
subset over the base is defined using its reduced induced closed subscheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom.CyclesOnFibers

end AlgebraicGeometry.Scheme.Hom.CyclesOnFibers
