/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal

/-!
# Normal sheaves of scheme morphisms

The normal sheaf of a scheme morphism is the internal-Hom dual of its conormal sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalClosed

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {Z X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
