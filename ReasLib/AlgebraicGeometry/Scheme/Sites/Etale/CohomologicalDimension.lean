/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion

/-!
# Étale cohomological dimension

For a quasi-compact, quasi-separated scheme, `cohomologicalDimensionBound` asks
that every locally torsion abelian sheaf on the small étale site have zero
cohomology in each degree strictly above the proposed bound.
`cohomologicalDimension` is the infimum of these bounds in `WithTop ℕ`,
which also allows infinite cohomological dimension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- A bound for the cohomological dimension of a quasi-compact and
quasi-separated scheme, expressed by vanishing of étale sheaf cohomology for
locally torsion abelian sheaves on the small étale site. -/
def cohomologicalDimensionBound (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] (n : WithTop ℕ)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] : Prop :=
  ∀ (i : ℕ), n < (i : WithTop ℕ) →
    ∀ (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}),
      Sheaf.IsLocallyTorsion F →
        IsZero ((Sheaf.functorH X.smallEtaleTopology i).obj F)

/-- The cohomological dimension of a quasi-compact and quasi-separated scheme
is the least `n : WithTop ℕ` such that every locally torsion abelian sheaf on
its small étale site has vanishing cohomology in degrees strictly above `n`. -/
def cohomologicalDimension (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] : WithTop ℕ :=
  sInf {n : WithTop ℕ | cohomologicalDimensionBound X n}

end AlgebraicGeometry.Scheme

end
