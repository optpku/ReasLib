/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.Pullback
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

open AlgebraicGeometry

/- Lemma 38.2.8: for an étale morphism, a point is weakly associated to the pullback of a
quasicoherent module if and only if its image is weakly associated to the original module. -/

