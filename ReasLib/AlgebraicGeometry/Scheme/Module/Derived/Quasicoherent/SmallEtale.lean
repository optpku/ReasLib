/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Sheafification
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.CategoryTheory.Sites.Over.SheafCompose

/-!
# Derived quasi-coherent modules on the small étale site of a scheme

`DerivedQCoh.SmallEtale X` is the full subcategory of `D(𝒪_étale)` whose objects have
quasi-coherent cohomology sheaves.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace DerivedQCoh

namespace SmallEtale

end SmallEtale

end DerivedQCoh

end AlgebraicGeometry.Scheme
