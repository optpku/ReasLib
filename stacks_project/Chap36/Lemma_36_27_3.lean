/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Perfect.InternalHom

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace.ModuleDerived
open CategoryTheory.DerivedCategory
open CategoryTheory.MonoidalClosed
open scoped CartesianClosed

noncomputable section

universe u

/- Lemma 36.27.3: for a locally finite type morphism `f : X ⟶ S` to a Noetherian
scheme, the derived pushforward of the derived internal Hom from a perfect object to a
bounded, termwise coherent and relatively flat complex with cohomologically proper support
over `S` is perfect. -/

