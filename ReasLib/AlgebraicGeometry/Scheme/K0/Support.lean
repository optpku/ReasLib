/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Support
public import ReasLib.AlgebraicGeometry.Scheme.K0

/-!
# Grothendieck groups with support

This module re-exports the theory of support for perfect complexes on ringed
spaces alongside scheme Grothendieck groups. The support condition here is
that a perfect complex restricts to zero on the open complement of a
prescribed closed set.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace K0WithSupport

end K0WithSupport

end AlgebraicGeometry.Scheme
