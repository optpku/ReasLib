/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction

/-!
# Section comparison of scheme-restriction presentations

Canonical native-chart restriction and the scheme-site/open-subscheme presentation
have the same actual chart sections. This leaf owns their two-way comparison,
identity restriction data, and section computation rules.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme
