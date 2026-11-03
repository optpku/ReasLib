/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Linearity
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# Ext cup-product and trace pairings over a field

Yoneda composition supplies a concrete `k`-bilinear pairing of Ext groups on a scheme over `k`.
Postcomposition with a supplied trace yields the corresponding pairing with values in `k`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
