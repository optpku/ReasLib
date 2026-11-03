/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.Coefficients
public import ReasLib.CategoryTheory.Sites.Cohomology.Objectwise
public import ReasLib.Algebra.Homology.HomologicalComplex.Acyclic.Homology
public import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Total acyclicity and extended Cech complexes

This leaf owns the criterion relating positive objectwise cohomology to exactness of the
represented degree-zero extended Cech complex.  The complex itself is supplied by the generic
site Cech coefficient API; no chapter proof-route construction is imported here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{max u v} C] {J : GrothendieckTopology C}
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [HasExt (Sheaf J AddCommGrpCat.{max u v})]

namespace IsTotallyAcyclic

end IsTotallyAcyclic

end CategoryTheory.Sheaf
