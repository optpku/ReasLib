/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.Derived.TorDimension.Descent
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 36.12.1: derived pullback along a surjective flat morphism of locally ringed spaces
detects Tor-amplitude in a fixed interval. -/

