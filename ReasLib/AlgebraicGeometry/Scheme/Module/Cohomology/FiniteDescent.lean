/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections

/-!
# Imports for finite descent in scheme cohomology

This module re-exports proper and finite morphisms and the module
structure on scheme cohomology over the global section ring. For a
scheme over an affine base, the latter structure lets one view the
cohomology groups as modules over the base ring by restriction of
scalars.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom.FiniteDescent

end Scheme.Hom.FiniteDescent
end AlgebraicGeometry
