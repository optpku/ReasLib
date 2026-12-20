/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NaiveCotangent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials.Conormal.Stalk
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Canonical
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Isomorphism
public import ReasLib.RingTheory.Extension.Section
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Category.Ring.Under.Basic

/-!
# Stalks of naive cotangent complexes

This file compares the ordinary topological stalk of the sheaf-level naive cotangent complex with
the canonical algebraic naive cotangent complex of the induced morphism on stalk rings.  It uses
`SheafOfModules.stalkFunctorOfCommRing` directly, so the API does not pass through a separately
chosen presentation of the corresponding point of the opens site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf Limits TopCat TopologicalSpace ComplexShape
open SheafOfModules.RingedSite
open scoped NaiveCotangent

noncomputable section

universe u

namespace TopCat.Sheaf.NaiveCotangent

variable {X : TopCat.{u}} {O₁ O₂ : X.Sheaf CommRingCat.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) (Type u)]
variable [HasWeakSheafify (Opens.grothendieckTopology X) CommRingCat.{u}]
variable [(Opens.grothendieckTopology X).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [(Opens.grothendieckTopology X).HasSheafCompose (CategoryTheory.forget CommRingCat.{u})]
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The algebraic naive cotangent complex of the induced morphism on stalk rings, transported to
cohomological degrees `-1` and `0`. -/
abbrev algebraicStalk (φ : O₁ ⟶ O₂) (x : X) :
    CochainComplex (ModuleCat (O₂.presheaf.stalk x)) ℤ :=
  ((CommRingCat.Hom.naiveCotangent
    ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map φ.hom)).extend embeddingDownNat)

namespace PresentationStalk

/-- The sheaf-theoretic free-algebra presentation after taking stalks, bundled under the source
stalk ring. -/
noncomputable abbrev algebra
    (φ : O₁ ⟶ O₂) (x : X) : Under (O₁.presheaf.stalk x) :=
  TopCat.Sheaf.FreeAlgebra.Stalk.sheaf O₁
    (FreeAlgebra.Presentation.generators (Under.mk φ)) x

/-- The target stalk ring, bundled under the source stalk ring. -/
noncomputable abbrev target
    (φ : O₁ ⟶ O₂) (x : X) : Under (O₁.presheaf.stalk x) :=
  Under.mk ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map φ.hom)

/-- The stalk of the sheaf of generators in the canonical free-algebra presentation. -/
@[stacks 0D09 "stalkwise generator type"]
noncomputable abbrev generatorStalk (φ : O₁ ⟶ O₂) (x : X) : Type u :=
  (TopCat.Sheaf.presheaf
    (FreeAlgebra.Presentation.generators (Under.mk φ))).stalk x

/-- The stalk of the underlying generator sheaf is canonically equivalent to the carrier of the
target stalk ring. -/
@[stacks 0D09 "stalkwise generator equivalence"]
noncomputable def generatorEquiv (φ : O₁ ⟶ O₂) (x : X) :
    generatorStalk φ x ≃ (target φ x).right :=
  (TopCat.Presheaf.stalkCompIso x (CategoryTheory.forget CommRingCat.{u})
    O₂.presheaf).symm.toEquiv

/-- The explicit section of the stalkwise free-algebra evaluation, obtained from the universal
free-algebra generator and the canonical stalk comparison. -/
@[stacks 0D09 "explicit section of the stalkwise free-algebra evaluation"]
noncomputable def extensionSection (φ : O₁ ⟶ O₂) (x : X) :
    (target φ x).right → (algebra φ x).right := fun s ↦
  TopCat.Sheaf.FreeAlgebra.Stalk.comparison O₁
    (FreeAlgebra.Presentation.generators (Under.mk φ)) x
      (TopCat.Sheaf.FreeAlgebra.Stalk.generator O₁
        (FreeAlgebra.Presentation.generators (Under.mk φ)) x
          ((generatorEquiv φ x).symm s))

/-- The polynomial presentation obtained by reindexing the self-presentation along the stalkwise
generator equivalence. -/
@[stacks 0D09 "reindexed stalk-ring presentation"]
noncomputable def generators (φ : O₁ ⟶ O₂) (x : X) :
    Algebra.Generators (O₁.presheaf.stalk x) (target φ x).right
      (generatorStalk φ x) :=
  (Algebra.Generators.self (O₁.presheaf.stalk x) (target φ x).right).reindex
    (generatorEquiv φ x)

/-- The scalar-extended kernel-cotangent module of the canonical presentation after taking
stalks. -/
abbrev conormal (φ : O₁ ⟶ O₂) (x : X) :
    ModuleCat (O₂.presheaf.stalk x) :=
  TopCat.Sheaf.Conormal.Stalk.extendedAlgebraic
    (FreeAlgebra.Presentation.map O₁ (Under.mk φ)) x

end PresentationStalk

namespace PresentationStalk

/-- The scalar extension of stalk-ring differentials in the canonical presentation. -/
abbrev differentials (φ : O₁ ⟶ O₂) (x : X) :
    ModuleCat (O₂.presheaf.stalk x) :=
  TopCat.Sheaf.Conormal.Stalk.tensorAlgebraic
    (FreeAlgebra.Presentation.base O₁ (Under.mk φ))
      (FreeAlgebra.Presentation.map O₁ (Under.mk φ)) x

end PresentationStalk

namespace AlgebraicStalk

/-- Cohomological degree `-1` of the algebraic stalk is chain degree `1` of the naive cotangent
complex of the stalk-ring map. -/
noncomputable def negOneIso (φ : O₁ ⟶ O₂) (x : X) :
    (algebraicStalk φ x).X (-1) ≅
      (CommRingCat.Hom.naiveCotangent
        ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map φ.hom)).X 1 :=
  (CommRingCat.Hom.naiveCotangent
    ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map φ.hom)).extendXIso
      embeddingDownNat rfl

/-- Cohomological degree `0` of the algebraic stalk is chain degree `0` of the naive cotangent
complex of the stalk-ring map. -/
noncomputable def zeroIso (φ : O₁ ⟶ O₂) (x : X) :
    (algebraicStalk φ x).X 0 ≅
      (CommRingCat.Hom.naiveCotangent
        ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map φ.hom)).X 0 :=
  (CommRingCat.Hom.naiveCotangent
    ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map φ.hom)).extendXIso
      embeddingDownNat rfl

end AlgebraicStalk

end TopCat.Sheaf.NaiveCotangent
