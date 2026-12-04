/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Complementary
public import ReasLib.AlgebraicGeometry.Scheme.Module.ClosedImmersion.Exact

/-!
# Module imports for complementary closures

This module re-exports the scheme-theoretic closure of the open complement
of a closed immersion and the description of its intersection with the
original closed subscheme. The intersection is defined by the sum of the
two ideals. The module also exposes the closed-immersion module interfaces
used in exactness arguments.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.ClosedImmersion

end AlgebraicGeometry.Scheme.Modules.ClosedImmersion

end
