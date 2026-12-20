/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.LocallyClosedReduction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.Topology.Stratification.Partition
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.Data.List.TFAE
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Topology.Constructible

/-!
# Constructible sheaves on the small étale site

`CategoryTheory.Sheaf.IsConstructibleEtale` asks for a finite partition of each
affine open into constructible locally closed strata. It uses a supplied
restriction operation to pull the sheaf back to the reduced subscheme on each
stratum and tests a supplied local constancy predicate there.

The specializations use finite local constancy for sheaves of sets and abelian
groups, and local constancy of finite type for sheaves of modules over a Noetherian
ring.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Topology

universe u v w

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}}

/-- A sheaf on the small étale site is constructible relative to a supplied local-constancy
predicate when every affine open admits a finite partition into constructible locally closed
subschemes on which the corresponding restrictions satisfy that predicate. -/
def IsConstructibleEtale
    {D : Type w} [Category.{v} D]
    (restrict : ∀ {Y : Scheme.{u}} (_ : Y ⟶ X),
      Sheaf X.smallEtaleTopology D → Sheaf Y.smallEtaleTopology D)
    (locallyConstant : ∀ {Y : Scheme.{u}},
      Sheaf Y.smallEtaleTopology D → Prop)
    (F : Sheaf X.smallEtaleTopology D) : Prop :=
  ∀ (U : X.Opens), IsAffineOpen U →
    ∃ (Q : LocallyClosedPartition U.toScheme), Q.toSet.Finite ∧
      ∀ (s : Q.toSet),
        Topology.IsConstructible (s : Set U.toScheme) ∧
          let T : LocallyCloseds U.toScheme :=
            ⟨(s : Set U.toScheme), Q.locallyClosed_of_mem s.property⟩
          locallyConstant (restrict (Scheme.LocallyClosedReduction.ι T ≫ U.ι) F)

/-- A set-valued étale sheaf is constructible when its strata are finite locally constant. -/
abbrev IsConstructibleEtaleSet
    (restrict : ∀ {Y : Scheme.{u}} (_ : Y ⟶ X),
      Sheaf X.smallEtaleTopology (Type (u + 1)) →
        Sheaf Y.smallEtaleTopology (Type (u + 1)))
    (finiteLocallyConstant : ∀ {Y : Scheme.{u}},
      Sheaf Y.smallEtaleTopology (Type (u + 1)) → Prop)
    (F : Sheaf X.smallEtaleTopology (Type (u + 1))) : Prop :=
  IsConstructibleEtale restrict finiteLocallyConstant F

/-- An abelian-group-valued étale sheaf is constructible when its strata are finite locally
constant. -/
abbrev IsConstructibleEtaleAddCommGrp
    (restrict : ∀ {Y : Scheme.{u}} (_ : Y ⟶ X),
      Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} →
        Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})
    (finiteLocallyConstant : ∀ {Y : Scheme.{u}},
      Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1} → Prop)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) : Prop :=
  IsConstructibleEtale restrict finiteLocallyConstant F

/-- For a Noetherian ring `Λ`, a module-valued étale sheaf is constructible when its strata are
locally constant of finite type. -/
abbrev IsConstructibleEtaleModule
    {Λ : Type w} [Ring Λ] [IsNoetherianRing Λ]
    (restrict : ∀ {Y : Scheme.{u}} (_ : Y ⟶ X),
      Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ) →
        Sheaf Y.smallEtaleTopology (ModuleCat.{w} Λ))
    (finiteTypeLocallyConstant : ∀ {Y : Scheme.{u}},
      Sheaf Y.smallEtaleTopology (ModuleCat.{w} Λ) → Prop)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) : Prop :=
  IsConstructibleEtale restrict finiteTypeLocallyConstant F

end CategoryTheory.Sheaf
