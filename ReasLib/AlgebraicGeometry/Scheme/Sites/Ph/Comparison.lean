/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Ph.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.Basic
public import ReasLib.CategoryTheory.Sites.MorphismOfSites

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PhComparison

/-- Ph sheafification of the underlying presheaf of an fppf sheaf. -/
def sheafification (S : Scheme.{u}) :
    Sheaf (Scheme.fppfTopology.over S) (Type (u + 1)) ⥤
      Sheaf (Scheme.bigPhSite S) (Type (u + 1)) :=
  sheafToPresheaf (Scheme.fppfTopology.over S) (Type (u + 1)) ⋙
    presheafToSheaf (Scheme.bigPhSite S) (Type (u + 1))

end AlgebraicGeometry.Scheme.PhComparison
