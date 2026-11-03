/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0.Pushforward.Derived
import StacksCheckRecall

open CategoryTheory

universe u

/- Remark 36.38.7 (1): a proper morphism of locally Noetherian schemes induces
`f_* : K0' X →+ K0' Y`, defined using its higher direct images. -/

/- Remark 36.38.7 (2): proper pushforward sends the class of a coherent module to
the difference between the even and odd higher-direct-image classes. -/

/- Remark 36.38.7 (3): on a quasi-compact target, proper pushforward is the
canonical Euler alternating sum of the classes of all higher direct images. -/

/- Remark 36.38.7 (4): on a quasi-compact target, the proper-pushforward class
of a coherent module is the Euler class `[Rf_* F]` of its bounded derived pushforward. -/

