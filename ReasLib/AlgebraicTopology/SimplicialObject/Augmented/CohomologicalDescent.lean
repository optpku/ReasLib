/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Functors
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Abutment
public import ReasLib.Topology.Sheaves.Abelian.Sheafification

/-!
# Cohomological descent for augmented simplicial spaces

This leaf owns the degreewise pullback and sheaf-cohomology objects attached to any augmented
simplicial topological space.  Neither total cohomology nor a coefficient-functorial spectral
sequence for simplicial topological spaces is yet constructed in Mathlib or ReasLib, so descent
and convergence are properties rather than fields of a placeholder data package.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open scoped Simplicial

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject.Augmented

variable (A : SimplicialObject.Augmented TopCat.{u})

/-- Pull an abelian sheaf on the augmentation point back to degree `p` of an augmented
simplicial topological space. -/
@[stacks 02N9 "degreewise pullback on an augmented simplicial space"]
abbrev pullbackSheaf
    (ℱ : A.right.Sheaf AddCommGrpCat.{u}) (p : ℕ) :
    (A.left _⦋p⦌).Sheaf AddCommGrpCat.{u} :=
  (TopCat.Sheaf.pullback AddCommGrpCat
    (A.hom.app (op <| SimplexCategory.mk p))).obj ℱ

/-- Degreewise sheaf cohomology `H^q(U_p, ε_p^*ℱ)` of an augmented simplicial
topological space. -/
@[stacks 02N9 "degreewise pullback cohomology"]
abbrev degreeCohomology
    (ℱ : A.right.Sheaf AddCommGrpCat.{u}) (p q : ℕ) : AddCommGrpCat.{u} :=
  (A.pullbackSheaf ℱ p).H' q (⊤ : Opens (A.left _⦋p⦌))

section BaseCohomology

/-- A proposed total cohomology theory for the pulled-back sheaf satisfies cohomological descent
when it is degreewise isomorphic to sheaf cohomology at the augmentation point.  The explicit
`totalCohomology` argument is the boundary for a future canonical construction of
`H^n(U_•, ε^*ℱ)`. -/
@[stacks 02N9 "cohomological descent predicate"]
def IsCohomologicalDescent
    (ℱ : A.right.Sheaf AddCommGrpCat.{u})
    (totalCohomology : ℕ → AddCommGrpCat.{u}) : Prop :=
  ∀ n : ℕ, IsIsomorphic (totalCohomology n) (ℱ.H' n (⊤ : Opens A.right))

namespace IsCohomologicalDescent

end IsCohomologicalDescent

end BaseCohomology

section PageOne

/-- A first-quadrant cohomological spectral sequence has the degreewise pullback cohomology
`H^q(U_p, ε_p^*ℱ)` of an augmented simplicial space as its `E₁` page. -/
@[stacks 02N9 "augmented-simplicial-space E1 page"]
def IsPageOne
    (ℱ : A.right.Sheaf AddCommGrpCat.{u})
    (E : CohomologicalSpectralSequenceNat AddCommGrpCat.{u} 1) : Prop :=
  ∀ p q : ℕ,
    IsIsomorphic ((E.page 1).X (p, q)) (A.degreeCohomology ℱ p q)

namespace IsPageOne

end IsPageOne

end PageOne

section DescentSpectralSequence

namespace IsDescentSpectralSequence

variable {ℱ : A.right.Sheaf AddCommGrpCat.{u}}
variable {E : CohomologicalSpectralSequenceNat AddCommGrpCat.{u} 1}

end IsDescentSpectralSequence

end DescentSpectralSequence

end CategoryTheory.SimplicialObject.Augmented
