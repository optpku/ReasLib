/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Limit.Purity
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe u

/- Lemma 38.18.5: a finitely presented scheme and finitely presented quasicoherent module over
a directed inverse limit of affine schemes descend to one stage while remaining pure and flat
along the fibre over the projected point. -/

