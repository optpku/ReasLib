/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.CartesianSystem
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Colimit.Etale
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u v

/- Lemma 81.3.3
A cocone of algebraic spaces over a base is colimiting if spaces-étale pullback is
an equivalence and affine étale cocones of maps extend uniquely. -/

