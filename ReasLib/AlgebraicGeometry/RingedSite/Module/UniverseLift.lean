/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ulift

/-!
# Module categories and universe lifts

This module re-exports the basic theory of sheaves of modules on a ringed site, including the
abelian structure on their category, together with Mathlib's universe-lift functors for categories
of modules over a ring.
-/

@[expose] public section

open CategoryTheory

universe u v w

noncomputable section

namespace RingedSite.Module

end RingedSite.Module
