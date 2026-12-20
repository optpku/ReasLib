/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.SheafCohomology.ConstantPullback
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.ZMod
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Étale cohomology with constant residue class coefficients

`Etale.Small.constantZModCohomology` gives the degree-`q` cohomology group of
the constant abelian sheaf associated with `ZMod n` on a scheme's small étale
site. The module also shows that the base-change functor between small étale
sites preserves finite limits.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- Base change between small étale sites preserves finite limits. -/
instance smallEtalePullback_preservesFiniteLimits {S T : Scheme.{u}} (f : T ⟶ S) :
    PreservesFiniteLimits (smallEtalePullback f) :=
  CategoryTheory.preservesFiniteLimits_of_flat (smallEtalePullback f)

namespace Etale.Small

/-- The degree-`q` small étale cohomology group with constant `ZMod n` coefficients. -/
abbrev constantZModCohomology (X : Scheme.{u}) (n q : ℕ)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1}]
    [HasExt.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})] :
    AddCommGrpCat.{u + 1} :=
  (Sheaf.functorH X.smallEtaleTopology q).obj
    (constantZModSheaf.{u + 1, u, u + 1} X.smallEtaleTopology n)

end Etale.Small

end AlgebraicGeometry.Scheme
