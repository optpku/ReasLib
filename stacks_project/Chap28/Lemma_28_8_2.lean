/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 28.8.2: for a scheme `X`, Cohen-Macaulayness is equivalent to local Noetherianity
together with Cohen-Macaulayness of every stalk, and equivalently it suffices to test the stalks
at closed points. -/

