/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Base
public import ReasLib.AlgebraicGeometry.Crystalline.Site
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous

/-!
# Crystalline and Zariski sites

This module exposes relative crystalline sites over prime-local divided-power
bases alongside the big and small Zariski sites of schemes. It also reexports
the sheaf functors and morphisms of topoi associated to cocontinuous site
functors.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Crystalline

end AlgebraicGeometry.Scheme.Crystalline
