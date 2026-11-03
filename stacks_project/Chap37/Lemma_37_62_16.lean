/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.TorAmplitude
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 37.62.16: for a perfect morphism `f : X ⟶ Y` of locally Noetherian
schemes, being a local complete intersection, having `NL[f.toShHom]` of Tor-amplitude in
`[-1, 0]`, and having it perfect with that Tor-amplitude are equivalent. -/

