/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Module.FinitePresentation.Relative
import ReasLib.Algebra.Module.FinitePresentation.Relative.BaseChange

/-!
# Base change of relative finite presentation for scheme modules

Relative finite presentation of quasi-coherent scheme modules is preserved by pullback along
an arbitrary morphism of base schemes.
-/

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

namespace IsFinitePresentationOver

end IsFinitePresentationOver

end AlgebraicGeometry.Scheme.Modules
