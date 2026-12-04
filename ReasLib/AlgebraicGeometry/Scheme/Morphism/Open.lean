/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import ReasLib.RingTheory.Ideal.GoingDown

/-!
# Open morphisms and going down

This module re-exports the theory of scheme morphisms that are open on
underlying spaces after every base change. The imports include universal
openness for flat morphisms locally of finite presentation and the
going-down property for prime ideals of flat algebras.
-/

@[expose] public section

open CategoryTheory.MorphismProperty

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} {f : X ⟶ Y}

end AlgebraicGeometry
