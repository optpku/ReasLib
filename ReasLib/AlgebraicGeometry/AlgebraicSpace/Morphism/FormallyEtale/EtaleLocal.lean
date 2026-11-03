/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FormallyEtale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallyEtale

/-!
# Formal étaleness via étale scheme squares

A morphism of algebraic spaces is formally étale if and only if its induced
morphism is formally étale on étale scheme charts, and if and only if this
holds on one square with surjective charts.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FormallyEtale

end AlgebraicGeometry.AlgebraicSpace.FormallyEtale
