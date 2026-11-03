/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatMorphism
import StacksCheckRecall

/-!
# Lemma 17.20.2

Exactness of pullback along a flat morphism is owned for arbitrary ringed spaces in ReasLib.
-/

@[expose] public section

/- Lemma 17.20.2: pullback along a flat morphism of ringed spaces is exact. -/

/- The finite-limit half of exactness is available directly to categorical downstream code. -/

/- Stalkwise construction and categorical stability are part of the shared flatness API. -/

#check @RingedSpace.Hom.IsFlat.comp
