/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.DividedPowers
public import ReasLib.AlgebraicGeometry.Crystalline.RingedSite
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfCocontinuous
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfSite
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.Small

/-!
# Interfaces for morphisms of ringed crystalline sites

This module reexports the interfaces for divided-power bases, ringed
crystalline sites and small Zariski sites. It also brings in morphisms of
ringed topoi associated with site morphisms and the continuous and
cocontinuous functor frameworks used in site presentations.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Crystalline.Ringed

variable {p : ℕ} [Fact p.Prime]

end AlgebraicGeometry.Scheme.Crystalline.Ringed
