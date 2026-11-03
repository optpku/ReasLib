/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeRegularImmersion.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeRegularImmersion.FlatAt
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeRegularImmersion.FlatFinitePresentation

/-!
# Flat neighborhoods of relative H₁-regular immersions

A relative `H₁`-regular immersion over a locally finitely presented morphism has a flat open
neighborhood. It is regular, and remains regular after arbitrary base change.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelativeH1RegularImmersion

variable {X S Z : Scheme.{u}} {f : X ⟶ S} {i : Z ⟶ X}

end AlgebraicGeometry.RelativeH1RegularImmersion
