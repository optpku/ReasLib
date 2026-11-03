/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.CategoryTheory.Sites.MorphismOfSites.Topology
public import ReasLib.AlgebraicGeometry.GroupoidsOver.StructureSheaf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.LocallyQuasiCoherent
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Flat
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.FlatBaseChange
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Parasitic
import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Locally quasi-coherent modules with flat base change

`LQCoh^{fbc}` is first the full subcategory of étale `𝒪_X`-modules that are
locally quasi-coherent and have the flat base change property. The same class
is transported to `Mod(𝒪_X) = Mod(X_fppf, 𝒪_X)` along the identity-on-objects
restriction from the fppf topology to the étale topology. Parasitic modules on
the fppf site are those whose underlying presheaf vanishes on objects whose
2-Yoneda morphism is a flat morphism of algebraic stacks.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty
open FiberedCategoryOver.Groupoids Functor.Fiber Opposite Limits
open RingedSite.Hom
open scoped Bicategory ZeroObject

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

namespace LQCohFbc

end LQCohFbc

namespace EtaleModules

end EtaleModules

universe uC vC uD vD uA vA

/-- Lift a presheaf morphism before instantiating the concrete ringed sites,
avoiding repeated kernel expansion of their structure sheaves. -/
def sheafMapToContinuousPushforward
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    {A : Type uA} [Category.{vA} A]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K] (R : Sheaf J A) (R' : Sheaf K A)
    (α : R.obj ⟶ F.op ⋙ R'.obj) :
    R ⟶ (F.sheafPushforwardContinuous A J K).obj R' :=
  Sheaf.homEquiv.symm α

namespace FppfModules

end FppfModules

end AlgebraicGeometry.GroupoidsOver
