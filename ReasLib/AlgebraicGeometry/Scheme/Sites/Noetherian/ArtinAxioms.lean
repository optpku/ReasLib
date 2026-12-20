/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.AlgebraicGeometry.Scheme.Size
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Residue
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Noetherian.TangentSpace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints.LocallyNoetherian

/-!
# Artin axioms on the locally Noetherian étale site

Cardinality bounds, finite-dimensional tangent spaces, and effectiveness of
formal objects for Type-valued functors on locally Noetherian schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open CategoryTheory.Functor
open CategoryTheory.ObjectProperty
open AlgebraicGeometry.GroupoidsOver.Predeformation
open AlgebraicGeometry.AlgebraicSpace (ofOver homOnLocallyNoetherian)
open IsLocalRing

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Over

namespace Noetherian

/-- The values of a presheaf on finite-type fields over the base are uniformly
bounded by the universe-raised size of a scheme over the base. -/
def boundedOnFiniteTypeFields {S : Scheme.{u}}
    (F : (locallyNoetherian S).FullSubcategoryᵒᵖ ⥤ Type (u + 1)) : Prop :=
  ∃ U : Over S, ∀ (k : Type u) [Field k] (f : Spec (CommRingCat.of k) ⟶ S)
    [LocallyOfFiniteType f],
      Cardinal.mk (F.obj (op (asLocallyNoetherian (Over.mk f)))) ≤
        Cardinal.lift.{u + 1} U.left.size

end Noetherian

namespace HasFiniteDimensionalTangentSpaces

end HasFiniteDimensionalTangentSpaces

namespace HasEffectiveFormalObjects

end HasEffectiveFormalObjects

end AlgebraicGeometry.Scheme.Over
