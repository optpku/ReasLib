/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianSupport

/-!
# Supported étale sections on containing opens

Sections supported on a locally closed subscheme are canonically identified
across open subschemes in which it is closed, by restriction to their intersection.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
variable {Z : Scheme.{u}} (ι : Z ⟶ X)

/-- The image of `ι` is contained in the range of `U.ι` whenever it is contained
in the Zariski open `U`. -/
theorem range_subset_range_ι (U : X.Opens) (hU : Set.range ι ⊆ U) :
    Set.range ι ⊆ Set.range U.ι :=
  hU.trans (subset_of_eq U.range_ι.symm)

/-- A scheme morphism whose image lies in a Zariski open lifts through the
inclusion of that open. -/
def liftToOpen (U : X.Opens) (hU : Set.range ι ⊆ U) : Z ⟶ U :=
  IsOpenImmersion.lift U.ι ι (range_subset_range_ι ι U hU)

/-- If the image of `ι` is contained in Zariski opens `U` and `U'`, then it is
contained in `U ⊓ U'`. -/
theorem range_subset_inf (U U' : X.Opens) (hU : Set.range ι ⊆ U)
    (hU' : Set.range ι ⊆ U') : Set.range ι ⊆ (U ⊓ U' : X.Opens) :=
  Set.subset_inter hU hU'

/-- The morphism in `X.Etale` associated to an inclusion of Zariski opens of
`X`. -/
abbrev openEtaleHom {U U' : X.Opens} (h : U' ≤ U) : mk U'.ι ⟶ mk U.ι :=
  MorphismProperty.Over.homMk (X.homOfLE h) (X.homOfLE_ι h)

namespace SectionsSupportedInOpen

variable (U U' : X.Opens) (hU : Set.range ι ⊆ U) (hU' : Set.range ι ⊆ U')
variable (h : U' ≤ U) [IsClosedImmersion (liftToOpen ι U hU)]

end SectionsSupportedInOpen

end AlgebraicGeometry.Scheme.Etale

end
