/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.CategoryTheory.Sites.Chaotic
public import ReasLib.CategoryTheory.Sites.GlobalSections.Additive
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Coskeleton.Zero

/-!
# Positive-power complexes on chaotic sites

The canonical self-product simplicial object gives the cochain complex used to compute
cohomology on a chaotic site from an object receiving a morphism from every object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SimplicialObject.ZeroCoskeleton

noncomputable section

universe w v u

namespace CategoryTheory.Sheaf.ChaoticPower

variable {C : Type u} [Category.{v} C]

end CategoryTheory.Sheaf.ChaoticPower

end
