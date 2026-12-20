/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Stalk
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.RingTheory.Finiteness.Projective
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Constructible étale modules and stalks

For a commutative Noetherian coefficient ring, `IsConstructibleModule` uses the
canonical inverse images to the strata of a finite constructible locally closed
partition on each affine open. Each restricted sheaf must be locally constant of
finite type. The module also re-exports étale module stalks and algebraic tools for
finite presentation, flatness, projectivity, and perfect complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ (Y : Scheme.{u}) (U : Y.Etale),
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [∀ (Y Z : Scheme.{u}) (f : Y ⟶ Z) (P : Z.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ),
  (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
variable {X : Scheme.{u}}

/-- An étale module sheaf is constructible if every affine open has a finite constructible
locally closed stratification on which its canonical pullbacks are locally constant of finite
type. -/
def IsConstructibleModule (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) : Prop :=
  Sheaf.IsConstructibleEtaleModule
    (fun {Y} f ↦
      ((Scheme.smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
        X.smallEtaleTopology Y.smallEtaleTopology).obj)
    (fun {Y} (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) ↦
      Sheaf.IsFiniteTypeLocallyConstantModule G) F

end AlgebraicGeometry.Scheme.Etale
