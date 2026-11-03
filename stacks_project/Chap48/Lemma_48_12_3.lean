/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RightAdjoint.ProperFlat
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace.ModuleDerived.KFlat
open RingedSite.Hom.DerivedAdjunction

universe u

/- Lemma 48.12.3: if `f : X ⟶ Y` is proper, flat, and of finite presentation over
a quasi-compact and quasi-separated scheme, then the comparison
`Lf^* K ⊗ᴸ a(𝒪_Y) ⟶ a(K)` is an isomorphism for every `K : DerivedQCoh Y`. -/

