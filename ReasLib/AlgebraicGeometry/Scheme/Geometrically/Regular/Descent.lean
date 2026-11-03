/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.PointwiseRegular
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat

/-!
# Descent of geometric regularity

Geometric regularity over a field descends pointwise along flat morphisms between locally
Noetherian schemes, and globally along flat surjective morphisms.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {k : Type u} [Field k]
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Spec (CommRingCat.of k))
variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

end AlgebraicGeometry.Scheme.Hom
