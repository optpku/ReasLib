/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.Algebra.Category.Ring.Sheaf

/-!
# Commutative structure sheaf on the small étale site of an algebraic space

The structure sheaf `𝒪_X` is the global-sections functor `U ↦ Γ(U, 𝒪_U)`, retained as a
sheaf of commutative rings so that tensor products and internal Hom of `𝒪_X`-modules are the
canonical ringed-site operations.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The commutative-ring-valued global-sections presheaf on the small étale site of `X`. -/
abbrev commStructurePresheaf {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (smallEtaleSite X)ᵒᵖ ⥤ CommRingCat.{u} :=
  (smallEtaleToScheme X).op ⋙ Scheme.Γ

/-- Forgetting commutativity of `commStructurePresheaf X` recovers `structurePresheaf X`. -/
theorem structurePresheaf_eq_forget_comm {S : Scheme.{u}} (X : AlgebraicSpace S) :
    structurePresheaf X = commStructurePresheaf X ⋙ forget₂ CommRingCat RingCat :=
  rfl

end AlgebraicGeometry.AlgebraicSpace
