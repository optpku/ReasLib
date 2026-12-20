/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Topology.Presheaf.Cech.Total
public import ReasLib.Topology.Opens.Instances
public import ReasLib.CategoryTheory.Sites.Cech.Refinement
import Mathlib.Tactic.CrossRefAttribute

/-!
# Total Čech refinement

@stack 08BM

This leaf lifts the coefficient-free indexed-open refinement map through the row, double, and
total Čech functors.  The morphism at each layer is concrete; only the final projection formula
is a deferred propositional companion.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace ComplexShape HomologicalComplex₂
open CategoryTheory.Limits
open AlgebraicTopology
open TopCat.Presheaf.Cech.Total

noncomputable section

universe u v

namespace CategoryTheory.Cech.Refinement

variable {X : TopCat.{u}} {I J : Type v}

/-- The row Čech refinement natural transformation induced by an indexed-open refinement. -/
@[stacks 08BM "row Cech refinement"]
noncomputable abbrev row
    (𝒰 : I → Opens X) (𝒱 : J → Opens X) (t : J → I) (ht : IsRefinement 𝒰 𝒱 t) :
    rowCechFunctor 𝒰 ⟶ rowCechFunctor 𝒱 :=
  Functor.whiskerRight (cechRefinementNatTrans 𝒰 𝒱 t ht)
    (embeddingUpNat.extendFunctor AddCommGrpCat.{max u v})

end CategoryTheory.Cech.Refinement

end
