/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.DirectSum.Decomposition.Transport
public import ReasLib.Algebra.Module.Bimodule.InternalHom
public import ReasLib.Algebra.Module.Graded.Bimodule

/-!
# Graded Internal Hom for Bimodules

The graded internal Hom is a dedicated wrapper around the direct sum of homogeneous right-linear
maps.  The wrapper remembers the bimodule supplying the left action, so its canonical
precomposition instance cannot conflict with another left action on the same raw map space.
-/

@[expose] public section

noncomputable section

namespace GradedModule

open scoped DirectSum

universe i u v w x y z

variable {ι : Type i} [DecidableEq ι] [AddCommMonoid ι]
variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]
variable {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]
variable {𝒝 : ι → Submodule R B} [GradedAlgebra 𝒝]

/-- The direct sum of homogeneous right-`B`-linear maps, wrapped with the bimodule that supplies
the canonical right `A`-action by precomposition. -/
@[stacks 09LN "graded relative internal Hom carrier"]
structure InternalHom (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
    (P : Right.{i, z, w, u} 𝒝) where
  /-- The underlying finite sum of homogeneous right-`B`-linear maps. -/
  toHom : Right.Hom N.toRight P

namespace InternalHom

variable {N : Bimodule.{i, y, w, v, u} 𝒜 𝒝}
variable {P : Right.{i, z, w, u} 𝒝}

/-- Wrap a finite sum of homogeneous maps as a graded internal-Hom element. -/
def ofHom (f : Right.Hom N.toRight P) : InternalHom N P :=
  ⟨f⟩

/-- The wrapped graded internal Hom is equivalent to its underlying homogeneous-map direct sum. -/
def equiv : InternalHom N P ≃ Right.Hom N.toRight P where
  toFun := InternalHom.toHom
  invFun := ofHom
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

/-- The additive group structure transported from the homogeneous-map direct sum. -/
instance instAddCommGroup : AddCommGroup (InternalHom N P) :=
  (equiv (N := N) (P := P)).addCommGroup

/-- The base-ring module structure transported from the homogeneous-map direct sum. -/
instance instModuleBase : Module R (InternalHom N P) :=
  (equiv (N := N) (P := P)).addEquiv.module R

/-- The wrapped graded internal Hom is linearly equivalent to its homogeneous-map direct sum. -/
def linearEquiv : InternalHom N P ≃ₗ[R] Right.Hom N.toRight P :=
  (equiv (N := N) (P := P)).addEquiv.linearEquiv R

/-- Forget the finite homogeneous decomposition and observe a graded internal-Hom element as its
underlying right-linear map. -/
def toLinearMap (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
    (P : Right.{i, z, w, u} 𝒝) :
    InternalHom N P →ₗ[R] (N →ₗ[Bᵐᵒᵖ] P) :=
  (Right.Hom.toLinearMap N.toRight P).comp
    (linearEquiv (N := N) (P := P)).toLinearMap

/-- A graded internal-Hom element acts on the source through its underlying right-linear map. -/
instance instCoeFun : CoeFun (InternalHom N P) (fun _ ↦ N → P) where
  coe f := toLinearMap N P f

/-- Evaluation of a graded internal-Hom element is evaluation of its underlying right-linear map. -/
@[simp]
theorem coe_apply (f : InternalHom N P) (n : N) :
    f n = toLinearMap N P f n := rfl

/-- The observation map agrees with the underlying total homogeneous-map sum. -/
@[simp]
theorem toLinearMap_apply (f : InternalHom N P) (n : N) :
    toLinearMap N P f n = Right.Hom.toLinearMap N.toRight P f.toHom n := rfl

/-- Graded internal-Hom elements are determined by their underlying homogeneous-map sum. -/
@[ext]
theorem ext {f g : InternalHom N P} (h : f.toHom = g.toHom) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Unwrapping a wrapped homogeneous-map sum returns the original sum. -/
@[simp]
theorem toHom_ofHom (f : Right.Hom N.toRight P) : (ofHom f).toHom = f := rfl

/-- Rewrapping the underlying homogeneous-map sum returns the original element. -/
@[simp]
theorem ofHom_toHom (f : InternalHom N P) : ofHom f.toHom = f := rfl

/-- Include a single homogeneous right-linear map into the graded internal Hom. -/
def ofHomogeneous (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
    (P : Right.{i, z, w, u} 𝒝) (k : ι) :
    Right.HomogeneousMap N.toRight P k →ₗ[R] InternalHom N P :=
  (linearEquiv (N := N) (P := P)).symm.toLinearMap.comp
    (Right.Hom.of N.toRight P k)

/-- Unwrapping the inclusion of one homogeneous map gives its canonical direct-sum inclusion. -/
@[simp]
theorem toHom_ofHomogeneous (k : ι) (f : Right.HomogeneousMap N.toRight P k) :
    (ofHomogeneous N P k f).toHom = Right.Hom.of N.toRight P k f := rfl

/-- Forgetting the decomposition after including one homogeneous map returns that map. -/
@[simp]
theorem toLinearMap_ofHomogeneous (k : ι)
    (f : Right.HomogeneousMap N.toRight P k) :
    toLinearMap N P (ofHomogeneous N P k f) = f.1 := by
  change Right.Hom.toLinearMap N.toRight P (Right.Hom.of N.toRight P k f) = f.1
  exact DirectSum.toModule_lof R (φ := fun k ↦ (Right.HomogeneousMap N.toRight P k).subtype) k f

/-- Evaluation after including one homogeneous map is ordinary evaluation. -/
@[simp]
theorem ofHomogeneous_apply (k : ι) (f : Right.HomogeneousMap N.toRight P k) (n : N) :
    ofHomogeneous N P k f n = f.1 n := by
  exact congrArg (fun g : N →ₗ[Bᵐᵒᵖ] P ↦ g n) (toLinearMap_ofHomogeneous k f)

/-- The degree-`k` submodule of the wrapped graded internal Hom. -/
def grading (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝) (P : Right.{i, z, w, u} 𝒝) (k : ι) :
    Submodule R (InternalHom N P) :=
  (Right.homDegree N.toRight P k).map (linearEquiv (N := N) (P := P)).symm.toLinearMap

/-- Membership in the degree-`k` piece is membership of the underlying sum in the corresponding
homogeneous-map summand. -/
@[simp]
theorem mem_grading_iff (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
    (P : Right.{i, z, w, u} 𝒝) (k : ι) (f : InternalHom N P) :
    f ∈ grading N P k ↔ f.toHom ∈ Right.homDegree N.toRight P k := by
  constructor
  · rintro ⟨g, hg, hgf⟩
    have h : g = f.toHom := congrArg InternalHom.toHom hgf
    exact h ▸ hg
  · intro hf
    exact ⟨f.toHom, hf, rfl⟩

/-- Decompose an element of `Aᵐᵒᵖ` into the homogeneous pieces of `A`. -/
def oppositeDecompose : Aᵐᵒᵖ →ₗ[R] DirectSum ι (fun j ↦ 𝒜 j) :=
  (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap.comp
    (MulOpposite.opLinearEquiv R).symm.toLinearMap

private theorem hom_of_eq {k l : ι} (h : k = l)
    (f : Right.HomogeneousMap N.toRight P k) (g : Right.HomogeneousMap N.toRight P l)
    (hfg : f.1 = g.1) : Right.Hom.of N.toRight P k f = Right.Hom.of N.toRight P l g := by
  subst l
  exact congrArg (Right.Hom.of N.toRight P k) (Subtype.ext hfg)

end InternalHom

end GradedModule
