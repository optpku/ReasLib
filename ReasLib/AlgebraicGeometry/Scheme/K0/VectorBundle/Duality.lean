/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Dual

/-!
# Duality on the Grothendieck ring of vector bundles

Dualization of finite locally free modules descends to a ring endomorphism of their
Grothendieck group and commutes with pullback.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.VectorBundleK0

variable {X Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.VectorBundleK0
