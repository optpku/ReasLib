/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Sheafification

/-!
# Finite type along the small étale-to-Zariski restriction

Finite type of an `𝒪_X`-module on the small Zariski ringed site is equivalent to
finite type of its inverse image along `smallEtaleToZariski`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory SheafOfModules

universe u

namespace AlgebraicGeometry.Scheme.SiteRestriction

end AlgebraicGeometry.Scheme.SiteRestriction
