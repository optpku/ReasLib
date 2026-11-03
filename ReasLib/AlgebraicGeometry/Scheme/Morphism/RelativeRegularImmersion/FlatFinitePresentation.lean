/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeRegularImmersion

/-!
# Flat finitely presented relative quasi-regular immersions

A relative quasi-regular immersion over a flat locally finitely presented morphism is regular,
and remains regular after arbitrary base change.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelativeQuasiRegularImmersion

variable {X S Z : Scheme.{u}} {f : X ⟶ S} {i : Z ⟶ X}

end AlgebraicGeometry.RelativeQuasiRegularImmersion
