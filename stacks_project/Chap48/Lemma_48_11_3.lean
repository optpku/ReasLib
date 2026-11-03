/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.Coextension
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace.ModuleDerived.KFlat

/- Lemma 48.11.3: for an affine morphism `f : Y ⟶ X`, derived coextension along
`𝒪_X ⟶ f_*𝒪_Y`, followed by derived restriction of scalars, is naturally isomorphic to
derived internal Hom from `f_*𝒪_Y` in `D(𝒪_X)`. -/

