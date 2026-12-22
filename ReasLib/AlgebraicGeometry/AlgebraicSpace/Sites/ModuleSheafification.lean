/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.RingTheory.FreeRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Relocalization
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.IdentityKanExtension

/-! # Module sheafification on big algebraic-space sites -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u v w

private theorem moduleSheafification_hasSheafCompose
    {C : Type v} [Category.{w} C] (J : GrothendieckTopology C) :
    J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u}) := by
  -- The underlying-set functor is represented by the free ring on one generator,
  -- so it preserves limits even when the site is larger than the rings.
  let e : coyoneda.obj (op (RingCat.of (FreeRing PUnit.{u + 1}))) ≅
      forget RingCat.{u} :=
    NatIso.ofComponents (fun R ↦ Equiv.toIso
      { toFun := fun α ↦ α.hom (FreeRing.of PUnit.unit)
        invFun := fun r ↦ RingCat.ofHom (FreeRing.lift (fun _ ↦ r))
        left_inv := fun α ↦ by
          apply RingCat.hom_ext
          apply FreeRing.hom_ext
          intro x
          cases x
          exact FreeRing.lift_of _ _
        right_inv := fun r ↦ FreeRing.lift_of _ _ })
      (fun α ↦ by ext g; rfl)
  let : PreservesLimitsOfSize.{w, max v w} (forget RingCat.{u}) :=
    preservesLimits_of_natIso e
  constructor
  intro P hP
  apply Presheaf.isSheaf_of_isSheaf_comp J _ (forget AddCommGrpCat.{u})
  exact Presheaf.isSheaf_comp_of_isSheaf J P (forget RingCat.{u}) hP

-- Use Mathlib's proved continuity of dense subsites, without the additional
-- proof debt in the special-cocontinuity bridge.

namespace AlgebraicGeometry.AlgebraicSpace.Etale

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Etale

namespace AlgebraicGeometry.AlgebraicSpace.Fppf

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Fppf

end

end
