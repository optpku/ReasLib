/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InvertiblePullback
public import ReasLib.CategoryTheory.Monoidal.InvertibleQuotient.IsoClass

/-!
# Pullback of invertible quotients of algebraic-space modules

An epimorphism onto an invertible module pulls back to an epimorphism onto the
actual pulled-back module. These maps descend to compatible-isomorphism classes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

open CategoryTheory.InvertibleQuotient

end AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient
