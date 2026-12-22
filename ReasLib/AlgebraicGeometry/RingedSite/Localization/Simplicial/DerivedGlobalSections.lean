/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.GlobalSections
public import ReasLib.CategoryTheory.Sites.Over.Topos
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous.SheafCompose
public import ReasLib.CategoryTheory.Sites.Topos.Composition
public import ReasLib.AlgebraicGeometry.RingedSite.Module.LowerShriek
public import ReasLib.CategoryTheory.Sites.Family.Localization
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct
public import ReasLib.CategoryTheory.Sites.Family.Simplicial.Comparison
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Terminal
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import Mathlib.Algebra.Homology.BifunctorShift
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.QuasiIso
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.TermwiseFlat.QuasiIso
public import ReasLib.CategoryTheory.MorphismProperty.IsPreservedBy
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Small

/-!
# Derived global-sections comparison for a hypercovering of modules

If `K` is a hypercovering of the terminal presheaf, derived global sections of
`O_C`-modules identify after `Ra_*` with derived global sections on
`(C / K)_total`. The canonical comparison
`RΓ(C, -) ⟶ La^* ⋙ RΓ((C / K)_total, -)` is the derived unit of `La^* ⊣ Ra_*`
followed by that Leray identification.
-/

set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor ComplexShape
open RingedSite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Localization.AtSimplicialSR



/-- Restriction of scalars does not change the underlying abelian group. -/
private def restrictScalarsCompForget₂Iso {R S : Type w} [Ring R] [Ring S] (f : R →+* S) :
    _root_.ModuleCat.restrictScalars.{w} f ⋙
      forget₂ (_root_.ModuleCat.{w} R) AddCommGrpCat.{w} ≅
    forget₂ (_root_.ModuleCat.{w} S) AddCommGrpCat.{w} :=
  Iso.refl _

variable [UnivLE.{max ι u v, w}]
variable [UnivLE.{max u v, w}]
variable [UnivLE.{u, w}]

end RingedSite.Localization.AtSimplicialSR
