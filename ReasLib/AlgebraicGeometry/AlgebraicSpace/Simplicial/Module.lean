/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.Ring.Limits
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.Algebra.Category.Ring.Sheaf.Internal
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.RingedComparison
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.Algebra.Category.CommRing.Sheaf.Internal
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.RingTheory.FreeRing

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false

/-! # Module functors of a spaces-étale augmentation -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty
open Functor
open RingedSite
open scoped Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

/-- Ring elements are represented by the free ring on one generator. -/
private def coefficientRingForgetIso :
    coyoneda.obj (Opposite.op (RingCat.of (FreeRing PUnit.{u + 1}))) ≅
      forget RingCat.{u} :=
  NatIso.ofComponents (fun R ↦ Equiv.toIso
    { toFun := fun f ↦ f.hom (FreeRing.of PUnit.unit)
      invFun := fun r ↦ RingCat.ofHom (FreeRing.lift (fun _ ↦ r))
      left_inv := fun f ↦ by
        apply RingCat.hom_ext
        apply FreeRing.hom_ext
        intro x
        cases x
        exact FreeRing.lift_of _ _
      right_inv := fun r ↦ FreeRing.lift_of _ _ })
    (fun f ↦ by ext g; rfl)

/-- The underlying-ring-set functor preserves all limits used on the étale sites. -/
private instance coefficientRingForgetPreservesLimits :
    Limits.PreservesLimitsOfSize.{u + 1, u + 1} (forget RingCat.{u}) :=
  Limits.preservesLimits_of_natIso coefficientRingForgetIso

/-- A limiting cone of underlying sets already bounds its own ring of sections. -/
private instance coefficientRingForgetReflectsLimits :
    Limits.ReflectsLimitsOfSize.{u + 1, u + 1} (forget RingCat.{u}) where
  reflectsLimitsOfShape := { reflectsLimit := fun {F} ↦
    { reflects := fun {s} hs ↦ by
        -- Local instance justification (proof-local temporary data): the given cone supplies its own set-valued limit, rather than a bound on arbitrary large diagrams.
        letI : Limits.HasLimit (F ⋙ forget RingCat.{u}) := ⟨_, hs⟩
        -- Local instance justification (proof-local temporary data): the limiting section type is small because it is isomorphic to this cone's small carrier.
        letI : Small.{u} (F ⋙ forget RingCat.{u}).sections :=
          (Limits.Types.hasLimit_iff_small_sections _).mp inferInstance
        exact (Limits.reflectsLimit_of_reflectsIsomorphisms F
          (forget RingCat.{u})).reflects hs } }

/-- Forgetting commutativity preserves the limits used on the spaces-étale sites. -/
private instance coefficientCommForgetPreservesLimits :
    Limits.PreservesLimitsOfSize.{u + 1, u + 1} (forget₂ CommRingCat.{u} RingCat.{u}) := by
  -- Local instance justification (defeq pin): the composite underlying-set functor is the commutative-ring forgetful right adjoint, which preserves arbitrary existing limits.
  letI : Limits.PreservesLimitsOfSize.{u + 1, u + 1}
      (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget RingCat.{u}) :=
    inferInstanceAs (Limits.PreservesLimitsOfSize.{u + 1, u + 1} (forget CommRingCat.{u}))
  exact Limits.preservesLimits_of_reflects_of_preserves _ (forget RingCat.{u})

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X)

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end
