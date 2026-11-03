/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Diagonal

/-!
# Sections of unramified scheme morphisms
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom.Section

variable {X S : Scheme.{u}} {f : X ⟶ S} {s : S ⟶ X}

end AlgebraicGeometry.Scheme.Hom.Section
