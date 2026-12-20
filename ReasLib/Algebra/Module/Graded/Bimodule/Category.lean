/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Module.Graded.Bimodule

/-!
# The category of graded bimodules

Morphisms of graded bimodules are degree-zero morphisms of the underlying right graded modules
which commute with the left action.  This file supplies the category, its preadditive and linear
structures, and the faithful forgetful functor to degree-zero right graded modules.
-/

@[expose] public section

noncomputable section

universe x y w v u

open CategoryTheory

namespace GradedModule.Bimodule

variable {ι : Type x} [DecidableEq ι] [AddCommMonoid ι]
variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]
variable {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]
variable {𝒝 : ι → Submodule R B} [GradedAlgebra 𝒝]

/-- Degree-zero right graded-module morphisms commuting with the left action form a submodule. -/
def homSubmodule (M N : Bimodule.{x, y, w, v, u} 𝒜 𝒝) :
    Submodule R (Right.HomogeneousMap M.toRight N.toRight 0) where
  carrier := {f | ∀ a : A, ∀ x : M,
    f.1 (M.leftAction a x) = N.leftAction a (f.1 x)}
  zero_mem' := by
    intro a x
    change (0 : N) = a • (0 : N)
    exact (smul_zero a).symm
  add_mem' := by
    intro f g hf hg a x
    change f.1 (M.leftAction a x) + g.1 (M.leftAction a x) =
      a • (f.1 x + g.1 x)
    rw [hf a x, hg a x]
    exact (smul_add a (f.1 x) (g.1 x)).symm
  smul_mem' := by
    intro r f hf a x
    change r • f.1 (M.leftAction a x) = a • (r • f.1 x)
    rw [hf a x]
    exact smul_comm r a (f.1 x)

/-- A morphism of graded bimodules is a degree-zero right graded-module morphism which commutes
with the left action. -/
@[stacks 0FQH "morphisms of graded bimodules"]
abbrev Hom (M N : Bimodule.{x, y, w, v, u} 𝒜 𝒝) : Type _ :=
  homSubmodule M N

namespace Hom

/-- The underlying degree-zero morphism of right graded modules. -/
def toRightHom {M N : Bimodule.{x, y, w, v, u} 𝒜 𝒝} (f : Hom M N) :
    Right.HomogeneousMap M.toRight N.toRight 0 :=
  f.1

/-- The underlying right-linear map of a graded bimodule morphism. -/
def toLinearMap {M N : Bimodule.{x, y, w, v, u} 𝒜 𝒝} (f : Hom M N) :
    M →ₗ[Bᵐᵒᵖ] N :=
  (toRightHom f).1

/-- A graded bimodule morphism preserves every homogeneous piece. -/
theorem map_mem {M N : Bimodule.{x, y, w, v, u} 𝒜 𝒝} (f : Hom M N)
    {i : ι} {x : M} (hx : x ∈ M.grading i) : toLinearMap f x ∈ N.grading i := by
  simpa only [add_zero, toLinearMap, grading] using (toRightHom f).2 i x hx

/-- A graded bimodule morphism commutes with the left action. -/
@[simp]
theorem map_leftAction {M N : Bimodule.{x, y, w, v, u} 𝒜 𝒝}
    (f : Hom M N) (a : A) (x : M) :
    toLinearMap f (M.leftAction a x) = N.leftAction a (toLinearMap f x) := by
  exact f.2 a x

/-- A graded bimodule morphism commutes with the right action. -/
@[simp]
theorem map_rightAction {M N : Bimodule.{x, y, w, v, u} 𝒜 𝒝}
    (f : Hom M N) (x : M) (b : B) :
    toLinearMap f (M.rightAction x b) = N.rightAction (toLinearMap f x) b := by
  exact (toLinearMap f).map_smul (MulOpposite.op b) x

/-- Composition of graded bimodule morphisms. -/
def comp {L M N : Bimodule.{x, y, w, v, u} 𝒜 𝒝} (g : Hom M N) (f : Hom L M) :
    Hom L N :=
  ⟨⟨(toLinearMap g).comp (toLinearMap f), by
      intro i x hx
      simpa only [LinearMap.comp_apply, add_zero, grading] using map_mem g (map_mem f hx)⟩, by
    intro a x
    change toLinearMap g (toLinearMap f (L.leftAction a x)) =
      N.leftAction a (toLinearMap g (toLinearMap f x))
    rw [map_leftAction, map_leftAction]⟩

/-- The underlying right-linear map of a composite is the composite of the underlying maps. -/
@[simp]
theorem comp_toLinearMap {L M N : Bimodule.{x, y, w, v, u} 𝒜 𝒝}
    (g : Hom M N) (f : Hom L M) :
    toLinearMap (comp g f) = (toLinearMap g).comp (toLinearMap f) := rfl

/-- The underlying degree-zero map of the zero morphism is zero. -/
@[simp]
theorem zero_toRightHom (M N : Bimodule.{x, y, w, v, u} 𝒜 𝒝) :
    toRightHom (0 : Hom M N) = 0 := rfl

/-- The underlying degree-zero map of a sum is the sum of the underlying maps. -/
@[simp]
theorem add_toRightHom {M N : Bimodule.{x, y, w, v, u} 𝒜 𝒝} (f g : Hom M N) :
    toRightHom (f + g) = toRightHom f + toRightHom g := rfl

/-- The underlying degree-zero map of a negation is the negated underlying map. -/
@[simp]
theorem neg_toRightHom {M N : Bimodule.{x, y, w, v, u} 𝒜 𝒝} (f : Hom M N) :
    toRightHom (-f) = -toRightHom f := rfl

/-- The underlying degree-zero map of a base-ring multiple is the corresponding multiple. -/
@[simp]
theorem smul_toRightHom {M N : Bimodule.{x, y, w, v, u} 𝒜 𝒝} (r : R) (f : Hom M N) :
    toRightHom (r • f) = r • toRightHom f := rfl

end Hom

/-- A graded bimodule morphism acts on the common underlying carrier. -/
instance instCoeFunHom (M N : Bimodule.{x, y, w, v, u} 𝒜 𝒝) :
    CoeFun (Hom M N) (fun _ ↦ M → N) where
  coe f := Hom.toLinearMap f

/-- Evaluation of a graded bimodule morphism is evaluation of its underlying right-linear map. -/
@[simp]
theorem hom_coe_apply {M N : Bimodule.{x, y, w, v, u} 𝒜 𝒝}
    (f : Hom M N) (x : M) : f x = Hom.toLinearMap f x := rfl

/-- Graded bimodule morphisms are determined by their underlying degree-zero right-module maps. -/
@[ext]
theorem hom_ext {M N : Bimodule.{x, y, w, v, u} 𝒜 𝒝} {f g : Hom M N}
    (h : Hom.toRightHom f = Hom.toRightHom g) : f = g := by
  exact Subtype.ext h

/-- Graded bimodule morphisms are determined pointwise. -/
theorem hom_ext_apply {M N : Bimodule.{x, y, w, v, u} 𝒜 𝒝} {f g : Hom M N}
    (h : ∀ x : M, f x = g x) : f = g := by
  apply hom_ext
  apply Subtype.ext
  exact LinearMap.ext h

/-- Composition of graded bimodule morphisms evaluates by ordinary function composition. -/
@[simp]
theorem comp_apply {L M N : Bimodule.{x, y, w, v, u} 𝒜 𝒝}
    (g : Hom M N) (f : Hom L M) (x : L) : Hom.comp g f x = g (f x) := rfl

end GradedModule.Bimodule
