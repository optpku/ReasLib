/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.Tensor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.Order

/-!
# Tensor additivity of meromorphic section orders

Orders are computed in henselian local rings of algebraic spaces. Generalizing
these orders to arbitrary ringed sites requires corresponding divisor theory.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.MeromorphicSection

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable [IsLocallyNoetherian X] 

end AlgebraicGeometry.AlgebraicSpace.MeromorphicSection
