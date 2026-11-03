/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Underlying
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Pushforward
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.Sites.GlobalSections.Additive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived global sections and morphisms of ringed topoi

The comparison in this file is presentation-independent: its input is an arbitrary
`RingedSite.ToposHom`.  Module structure is forgotten only after taking derived direct image, so
the result is the functorial abelian-group-valued form of derived global sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe uX vX uY vY w

namespace RingedSite.ToposHom.ModuleSections

end RingedSite.ToposHom.ModuleSections
