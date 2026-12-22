/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Module

/-!
# Graded bimodule sheaves

Graded bimodule sheaves over algebra sheaves on a ringed site have compatible left and right
actions graded by an additive monoid. Their degree-preserving homomorphisms have explicit
identity and composition operations and an unregistered category datum.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable {ι : Type} [AddMonoid ι]

open scoped SheafOfModules.RingedSite.GradedModuleSheaf

/-- A graded `(A, B)`-bimodule sheaf is a right graded `B`-module
sheaf equipped with a restriction-compatible left graded `A`-action satisfying the left unit,
left associativity, and mixed associativity laws. -/
@[stacks 0FR5]
structure GradedBimodule
    (𝒪 : Sheaf J CommRingCat.{max u v})
    (A B : GradedAlgebraSheaf 𝒪 ι) where
  /-- The underlying right graded `B`-module. -/
  toRightModule : GradedModuleSheaf B
  /-- The left graded `A`-action on local sections. -/
  leftMul :
    ∀ n m (U : Cᵒᵖ),
      letI : CommRing ((Sheaf.ringSheafOfComm 𝒪).obj.obj U) :=
        inferInstanceAs (CommRing (𝒪.obj.obj U))
      (A.obj n).val.obj U →ₗ[(Sheaf.ringSheafOfComm 𝒪).obj.obj U]
        (toRightModule.obj m).val.obj U →ₗ[(Sheaf.ringSheafOfComm 𝒪).obj.obj U]
          (toRightModule.obj (n + m)).val.obj U
  /-- The left action commutes with restriction. -/
  map_leftMul :
    ∀ {n m : ι} {U V : Cᵒᵖ} (f : U ⟶ V)
      (a : A.sections U n) (x : toRightModule.sections U m),
      (((toRightModule.obj (n + m)).val.map f).hom) (leftMul n m U a x) =
        leftMul n m V (((A.obj n).val.map f).hom a) (((toRightModule.obj m).val.map f).hom x)
  /-- The left action is associative with multiplication on `A`. -/
  left_assoc :
    ∀ i j k (U : Cᵒᵖ)
      (a : A.sections U i) (a' : A.sections U j) (x : toRightModule.sections U k),
      HEq (leftMul (i + j) k U (A.mul U i j a a') x)
        (leftMul i (j + k) U a (leftMul j k U a' x))
  /-- The unit of `A` in degree zero acts trivially on the left. -/
  one_left :
    ∀ n (U : Cᵒᵖ) (x : toRightModule.sections U n),
      HEq (leftMul 0 n U (A.one U) x) x
  /-- The left `A`-action commutes with the right `B`-action. -/
  middle_assoc :
    ∀ i j k (U : Cᵒᵖ)
      (a : A.sections U i) (x : toRightModule.sections U j) (b : B.sections U k),
      HEq (toRightModule.smul (i + j) k U (leftMul i j U a x) b)
        (leftMul i (j + k) U a (toRightModule.smul j k U x b))

namespace GradedBimodule

/-- Scoped notation for graded `(A, B)`-bimodule sheaves. -/
scoped[SheafOfModules.RingedSite.GradedBimodule] notation:max "Mod(" A ", " B ")" =>
  _root_.SheafOfModules.RingedSite.GradedBimodule _ A B

end GradedBimodule

open scoped SheafOfModules.RingedSite.GradedBimodule

namespace GradedBimodule

/-- The underlying graded object of a graded bimodule sheaf. -/
def toGradedObject
    {A B : GradedAlgebraSheaf 𝒪 ι}
    (M : Mod(A, B)) :
    GradedObject ι (SheafOfModules.{max u v, v, u, max u v} (Sheaf.ringSheafOfComm 𝒪)) :=
  M.toRightModule.obj

/-- The degree-`n` local sections of a graded bimodule sheaf. -/
abbrev sections
    {A B : GradedAlgebraSheaf 𝒪 ι}
    (M : Mod(A, B))
    (U : Cᵒᵖ) (n : ι) : Type (max u v) :=
  (M.toRightModule.obj n).val.obj U

/-- A homomorphism of graded bimodule sheaves is a homomorphism of the
underlying right graded modules that also commutes with the left action. -/
@[stacks 0FR5]
structure Hom
    {A B : GradedAlgebraSheaf 𝒪 ι}
    (M N : Mod(A, B)) where
  /-- The underlying homomorphism of right graded modules. -/
  toRightHom : GradedModuleSheaf.Hom M.toRightModule N.toRightModule
  /-- Compatibility with the left graded action. -/
  left_comm :
    ∀ n m (U : Cᵒᵖ) (a : A.sections U n) (x : M.sections U m),
      (((toRightHom.hom (n + m)).val.app U).hom) (M.leftMul n m U a x) =
        N.leftMul n m U a ((((toRightHom.hom m).val.app U).hom) x)

namespace Hom

end Hom

end GradedBimodule

end

end SheafOfModules.RingedSite
