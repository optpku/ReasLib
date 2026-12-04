/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Forgetful
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.CategoryTheory.Limits.FiniteNonempty.Preserves
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous

/-!
# Site comparison imports for crystalline and Zariski topology

This module collects crystalline site imports with continuity, cover
lifting, and preservation of finite nonempty limits. It also exports the
sheaf functors and topos morphisms associated with cocontinuous functors
of sites.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Crystalline

end AlgebraicGeometry.Scheme.Crystalline

end
