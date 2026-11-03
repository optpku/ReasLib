/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite presentation morphisms into Noetherian algebraic spaces

A morphism of algebraic spaces of finite presentation into a Noetherian
target has Noetherian source.
Over a locally Noetherian target, locally finite type morphisms are locally of
finite presentation, and quasi-separated finite type morphisms are of finite
presentation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace FinitePresentation

end FinitePresentation

end AlgebraicGeometry.AlgebraicSpace
