/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.RelativeLeray
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.RelativeLeray
import StacksCheckRecall

@[expose] public section

/-!
# Relative Leray spectral sequence

The shared ringed-site owner packages the classical second page, the composite-pushforward
abutment, coherent maps, and the bounded-below derived extension.  Ringed spaces specialize it
through `opensRingedSiteHom`.
-/

/- Lemma 20.13.8 (Relative Leray spectral sequence): for composable morphisms, relative Leray
realizations can be chosen functorially in the module, with second page
`R^p g_* (R^q f_* F)` and abutment `R^(p + q) (f ≫ g)_* F`. -/

/- The objectwise realization, its targets, and maps are independently reusable. -/

/- The same owner supplies the bounded-below derived-complex version from the source. -/

/- Association and convergence data are inherited from the neutral realization. -/

/- Ringed spaces enter the generic owner through their canonical opens ringed site. -/

