/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology.Map
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.ExactSquare
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.CategoryTheory.Sites.Cohomology.Map
public import ReasLib.Topology.Sheaf.Pushforward
public import ReasLib.Topology.Sheaf.Cohomology.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Topology.Category.TopCat.OpenNhds
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Exact
public import ReasLib.Topology.Sheaf.HigherDirectImage.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.FiberNeighbourhood

/-!
# Formal functions on stalks

The cohomology of infinitesimal fibre neighbourhoods forms an inverse system of
modules over the completed local ring. The canonical maps from the
higher-direct-image stalk descend through maximal-ideal powers and extend to a
map from its completion to the inverse limit. For a proper morphism to a locally
Noetherian scheme and a coherent sheaf, this map is an isomorphism.

Stage `n` uses the quotient by the `(n + 1)`st power of the maximal ideal;
stage `0` is the scheme-theoretic fibre.
-/

-- Public maps use private coefficient adapters in their implementations.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.ConcreteCategory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open IsLocalRing
open TopologicalSpace TopologicalSpace.OpenNhds

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom
namespace FiberNeighbourhood

section

variable {X Y : Scheme.{u}}

/-- The completed local ring `𝒪_{Y,y}^∧`. -/
abbrev completedRing (y : Y) : Type u :=
  AdicCompletion (maximalIdeal (Y.presheaf.stalk y)) (Y.presheaf.stalk y)

end

section

section ComparisonData

variable {X Y : Scheme.{u}}

/-- The adjunction unit `ℱ ⟶ i_{n+1,*} i_{n+1}^* ℱ`. -/
private def unitToPushed (f : X ⟶ Y) (F : X.Modules) (y : Y) (n : ℕ) :
    F ⟶ (Scheme.Modules.pushforward (ι f y n)).obj (sheaf f F y n) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (ι f y n)).unit.app F

-- Unfold the scheme module-category aliases to reuse the canonical sheaf-functor instances.

end ComparisonData

end

variable {X Y : Scheme.{u}}
variable [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]

end FiberNeighbourhood
end AlgebraicGeometry.Scheme.Hom
