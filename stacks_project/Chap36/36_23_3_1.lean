/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth.SingleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open RingedSpace.Module.Derived
open RingedSpace.ModuleDerived
open RingedSite.Hom.DerivedAdjunction

universe u

/- 36.23.3.1: For `F : X.Modules` and `G : Y.Modules`, this is the canonical morphism
`RΓ(X, F) ⊗ᴸ_A RΓ(Y, G) ⟶ RΓ(X ×_S Y, p^*F ⊗ q^*G)`, where
`A = Scheme.globalSectionsRing S`. -/

