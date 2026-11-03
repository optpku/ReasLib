/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Composition
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.BivariantClass
open Scheme.Hom Scheme.Hom.VirtualNormalBundle AlgebraicGeometry.BivariantClass.Gysin

universe u

/- Lemma 42.59.6. For composable local complete intersection morphisms, existence of the
Gysin maps for the second morphism and the composite implies existence for the first,
and the Gysin map of the composite is their composition. -/

