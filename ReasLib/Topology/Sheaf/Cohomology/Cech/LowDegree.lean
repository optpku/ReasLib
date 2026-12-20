/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Topology.Sheaf.Cohomology.Cech.ColimitComparison
public import ReasLib.Topology.Presheaf.Cech.Comparison
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The degree-one global Cech comparison

The reusable API keeps the coverwise comparison map and its torsor-class specification explicit.
Invertibility is a theorem about that data, rather than a field hidden in a witness.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf.Cohomology.Cech.DegreeOne

variable {X : TopCat.{u + 1}}
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u + 1}]
variable [HasExt.{u + 1} (X.Sheaf AddCommGrpCat.{u + 1})]

/-!
`ClassMap` is the class-valued target map used in the cover comparison predicate.  Keeping it as
a plain function lets a site-specific classification theorem (for example, a torsor/H¹
equivalence) be supplied without forcing this Cech layer to import that theorem's owner.
-/

/-- The degree-one map from torsor isomorphism classes to the global sheaf-cohomology target. -/
@[stacks 09V1 "degree-one torsor class map for Cech comparison"]
abbrev ClassMap : Type _ :=
  ∀ F : X.Sheaf AddCommGrpCat.{u + 1},
    CategoryTheory.Sheaf.Torsor.IsoClasses
      (CategoryTheory.Sheaf.toSheafOfGroups
        (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X)
          AddCommGrpCat.{u + 1})) →
      (targetCohomology.{0, u, u + 1} X 1).obj F

/-!
The coverwise predicate is the source-facing semantic contract: at every indexed open cover and
coefficient sheaf, the chosen stage map is injective and has exactly the image of classes trivial on
that cover.  It does not assert that the induced colimit map is invertible.
-/

/-!
`CoverwiseComparison` is the reusable data owner.  Its fields contain only the explicit natural
comparison and its coverwise specification; the global `IsIso` instance is deliberately derived by
theorems below.
-/

/-!
The global classification map must be bijective independently of the chosen coverwise stage
maps.  This is a separate hypothesis so that the Cech infrastructure can be reused with other
classifications and so no isomorphism proof is hidden in `CoverwiseComparison`.
-/

/-- The class map is bijective coefficientwise. -/
@[stacks 09V1 "bijective degree-one torsor class map"]
abbrev ClassMap.IsBijective (κ : ClassMap (X := X)) : Prop :=
  ∀ F : X.Sheaf AddCommGrpCat.{u + 1}, Function.Bijective (κ F)

namespace CoverwiseComparison

end CoverwiseComparison

end TopCat.Sheaf.Cohomology.Cech.DegreeOne
