/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice
public import ReasLib.CategoryTheory.Fibered.InSets.Bicategory
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.YonedaEvaluation.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.SliceSection
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Identity
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Composition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Functor.Equivalence.Choice
public import ReasLib.CategoryTheory.Functor.Equivalence.IsEquivalence.OfFaithful
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Topology
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.CategoryTheory.Fibered.Presheaf.Sheaf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.SmallEtale
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Diagonal
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
public import ReasLib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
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
