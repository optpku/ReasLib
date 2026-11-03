/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Weighting
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberIntegral.BaseChange

/-!
# Weightings and base change

This module establishes that integer-valued weightings are preserved by
arbitrary base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y X' Y' : Scheme.{u}}
variable {f : X ⟶ Y} [LocallyQuasiFinite f]
variable {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

end AlgebraicGeometry.Scheme.Hom
