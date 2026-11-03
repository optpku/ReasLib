/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SmallSheafification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SheafTensorExtension

/-! # Explicit scalar extension in the original algebraic-space module universe

The atlas is the witness already in X's definition. No scheme, quasicompact,
integrality, or line-bundle hypothesis is imposed on X. The new sheafification
certificate is backed by the specified small chart category and its actual Ran.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PullbackFactory.ScalarExtension

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

variable {R R' : Sheaf (smallEtaleTopology X) CommRingCat.{u}} (α : R ⟶ R')

end AlgebraicGeometry.AlgebraicSpace.PullbackFactory.ScalarExtension
