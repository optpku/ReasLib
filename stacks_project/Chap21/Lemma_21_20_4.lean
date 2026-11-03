/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization.Pushforward
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 21.20.4

The localized derived pushforward comparison is owned by
`RingedSite.Hom.LocalizedPushforward` in `ReasLib`.  This chapter file is a recall surface only:
the underived comparison, its homotopy transport, the two right-derived units, and the functor
and component isomorphisms are all checked directly from that namespace.
-/

/- Lemma 21.20.4 (0D6G): for `f : X ⟶ Y`, `V : Y`, and a derived module `E`, the restriction of
`Rf_* E` to `Y/V` is canonically isomorphic to the direct image along `f.localization V` of the
restriction of `E` to `X/f(V)`. -/

