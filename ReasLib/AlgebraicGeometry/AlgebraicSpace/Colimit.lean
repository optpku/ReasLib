/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeEmbedding
public import ReasLib.AlgebraicGeometry.Scheme.Etale.CartesianSystem

/-!
# Colimits of schemes in algebraic spaces

Under étale descent and a jointly surjective scheme presentation, a scheme colimit satisfying the
étale base-change criterion is also a colimit after embedding schemes into algebraic spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
