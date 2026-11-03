/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.InternalHom
import StacksCheckRecall

@[expose] public section

/- Lemma 20.51.3 (1): derived pullback preserves internal Hom out of a perfect object. -/

/- Lemma 20.51.3 (2): flat derived pullback preserves internal Hom from a pseudo-coherent object
into a locally bounded-below object. -/

/- Lemma 20.51.3 (3): the same comparison is invertible for a finite-Tor-dimension morphism. -/

#check @RingedSpace.Hom.HasFiniteTorDimension
