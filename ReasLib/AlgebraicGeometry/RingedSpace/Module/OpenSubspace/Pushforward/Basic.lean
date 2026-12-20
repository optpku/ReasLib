/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Category
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Restriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.BaseChange.Restriction
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Pushforward from an open subspace

Direct image along the canonical open immersion is a left exact right adjoint.
Its counit inverse is the section restriction for the identity open in the subspace,
transported through the concrete literal-restriction adjunction. Finite colimits
require an additional hypothesis; the unbounded derived functor uses K-injectives.
-/

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open TopologicalSpace
open scoped RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

/-- Direct image of `𝒪_U`-modules along the canonical open immersion `U ⟶ X`. -/
@[stacks 08DP "underived open-pushforward owner"]
abbrev modulePushforwardFromOpen (U : Opens X.carrier) :
    openSubspaceModuleCategory X U ⥤ X.Modules :=
  RingedSpace.Hom.pushforward (X.ofRestrict U.isOpenEmbedding)

namespace OpenSubspace.Pushforward

/-- Restriction to an open subspace is left adjoint to direct image from that subspace. -/
@[stacks 08DP "open restriction-pushforward adjunction"]
noncomputable def adjunction (X : RingedSpace.{u}) (U : Opens X.carrier) :
    moduleRestrictionToOpen X U ⊣ modulePushforwardFromOpen U :=
  RingedSpace.Hom.pullbackPushforwardAdjunction (X.ofRestrict U.isOpenEmbedding)

/-- Restriction to an open subspace is a left adjoint. -/
instance isLeftAdjoint (X : RingedSpace.{u}) (U : Opens X.carrier) :
    Functor.IsLeftAdjoint (moduleRestrictionToOpen X U) := (adjunction X U).isLeftAdjoint

/-- Direct image from an open subspace is a right adjoint. -/
instance isRightAdjoint (X : RingedSpace.{u}) (U : Opens X.carrier) :
    Functor.IsRightAdjoint (modulePushforwardFromOpen U) := (adjunction X U).isRightAdjoint

end OpenSubspace.Pushforward

/-- An explicit exactness certificate implies finite-colimit preservation. -/
theorem OpenSubspace.Pushforward.preservesFiniteColimits (U : Opens X.carrier)
    (h : exactFunctor (openSubspaceModuleCategory X U) X.Modules
      (modulePushforwardFromOpen U)) :
    PreservesFiniteColimits (modulePushforwardFromOpen U) := h.2

end AlgebraicGeometry.RingedSpace
