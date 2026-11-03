/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Comparison
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.GlobalSections
import StacksCheckRecall

@[expose] public section

/-!
# Remark 21.14.4

The source statement concerns an arbitrary morphism of ringed topoi.  Its presentation-independent
owner lives under `RingedSite.ToposHom`; the module-valued comparison for a morphism of ringed
sites remains available as a stronger companion retaining the global-sections ring action.
-/

/- Remark 21.14.4 (08J6): `RΓ(Y, Rf_* -) ≅ RΓ(X, -)` for an arbitrary morphism of
site-presented ringed topoi, functorially in the derived coefficient object. -/

/- The canonical total right-derived direct image used in the source-facing theorem. -/

/- For a morphism presented by ringed sites, the comparison additionally retains the module over
the target global-sections ring. -/

/- The ringed-site specialization at one derived object is obtained from the component API. -/

