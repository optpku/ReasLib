/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic

/-!
# Quasi-coherent modules on an algebraic space

A quasi-coherent `𝒪_X`-module is a quasi-coherent module sheaf on the small étale ringed
site of `X`. The category of such sheaves is the full subcategory `QCoh 𝒪_X`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Modules

end Modules

namespace QCoh

end QCoh

end AlgebraicGeometry.AlgebraicSpace
