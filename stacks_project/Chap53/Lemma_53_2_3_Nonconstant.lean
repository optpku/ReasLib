/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Curve.Nonconstant

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/- Compatibility checks for the promoted nonconstancy declarations. -/
#check (AlgebraicGeometry.Scheme.Hom.IsNonconstant :
  ∀ {X Y : Scheme.{u}}, (X ⟶ Y) → Prop)

end AlgebraicGeometry.Scheme.Hom
