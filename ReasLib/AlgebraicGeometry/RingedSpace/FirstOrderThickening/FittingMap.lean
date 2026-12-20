/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.RelativeDiagram
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.KernelComparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials

/-!
# Compatible fillings of relative first-order diagrams

A filling is a ringed-space map with the prescribed two faces and kernel map. Relative
derivations act by addition in the square-zero kernel, and differences of fillings descend
to homomorphisms from the sheaf of differentials.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.RingedSpace AlgebraicGeometry.RingedSpace.Hom
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Thickening

variable {X2 X'2 S2 S'2 X1 X'1 S1 S'1 : RingedSpace.{u}}
variable {i2 : X2 ⟶ X'2} {f2 : X2 ⟶ S2} {f'2 : X'2 ⟶ S'2} {t2 : S2 ⟶ S'2}
variable {i1 : X1 ⟶ X'1} {f1 : X1 ⟶ S1} {f'1 : X'1 ⟶ S'1} {t1 : S1 ⟶ S'1}
variable {g : X2 ⟶ X1} {s : S2 ⟶ S1} {s' : S'2 ⟶ S'1}
variable [IsFirstOrderThickening i2] [IsFirstOrderThickening t2]
variable [IsFirstOrderThickening i1] [IsFirstOrderThickening t1]

/-- A filling of a relative first-order cube inducing its prescribed kernel map. -/
structure FittingMap (D : RelativeDiagram i2 f2 f'2 t2 i1 f1 f'1 t1 g s s') where
  /-- The filling morphism of ringed spaces `X'₂ ⟶ X'₁`. -/
  hom : X'2 ⟶ X'1
  /-- The top square with `i₂`, `g`, and `i₁` commutes. -/
  comm_top : i2 ≫ hom = g ≫ i1
  /-- The right square with `f'₁`, `f'₂`, and `s'` commutes. -/
  comm_right : hom ≫ f'1 = f'2 ≫ s'
  /-- The filling morphism induces the given `g`-map on kernel ideals. -/
  induces : kernelMapOf i1 g i2 inferInstance hom comm_top = D.ν

namespace FittingMap

variable {D : RelativeDiagram i2 f2 f'2 t2 i1 f1 f'1 t1 g s s'}

/-- Assemble a fitting map from a morphism `X'₂ ⟶ X'₁` and the three compatibility conditions. -/
def of (hom : X'2 ⟶ X'1) (comm_top : i2 ≫ hom = g ≫ i1)
    (comm_right : hom ≫ f'1 = f'2 ≫ s')
    (induces : kernelMapOf i1 g i2 inferInstance hom comm_top = D.ν) :
    FittingMap D where
  hom := hom
  comm_top := comm_top
  comm_right := comm_right
  induces := induces

/-- A fitting map makes the top and right faces commute and induces `ν` on kernels. -/
theorem spec (φ : FittingMap D) :
    i2 ≫ φ.hom = g ≫ i1 ∧ φ.hom ≫ f'1 = f'2 ≫ s' ∧
      kernelMapOf i1 g i2 inferInstance φ.hom φ.comm_top = D.ν := ⟨φ.comm_top, φ.comm_right, φ.induces⟩

/-- A morphism `X'₂ ⟶ X'₁` underlies a fitting map if and only if the two present faces
through it commute and it induces `ν` on kernel ideals. -/
theorem fits_iff (hom : X'2 ⟶ X'1) :
    (∃ φ : FittingMap D, φ.hom = hom) ↔
      ∃ (comm_top : i2 ≫ hom = g ≫ i1),
        hom ≫ f'1 = f'2 ≫ s' ∧
          kernelMapOf i1 g i2 inferInstance hom comm_top = D.ν := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.comm_top, φ.comm_right, φ.induces⟩
  · rintro ⟨htop, hright, hν⟩
    exact ⟨of hom htop hright hν, rfl⟩

/-- Fillings with the same underlying morphism coincide. -/
@[ext] theorem ext {φ φ' : FittingMap D} (h : φ.hom = φ'.hom) : φ = φ' := by
  cases φ
  cases φ'
  cases h
  rfl

end FittingMap

namespace FittingMap

variable {D : RelativeDiagram i2 f2 f'2 t2 i1 f1 f'1 t1 g s s'}

/-- The derivation `α ∘ d[f₁]` with values in `g_* 𝒢₂`. -/
def perturbDerivation (α : Ω[f1] ⟶ (g _*).obj (idealModule i2)) :
    derivations f1 ((g _*).obj (idealModule i2)) :=
  (d[f1]).postcomp α.val

/-- Underlying continuous maps of `i₂ ≫ φ` and `g ≫ i₁` agree. -/
def comm_top_base_eq (φ : FittingMap D) :
    i2.hom.base ≫ φ.hom.hom.base = g.hom.base ≫ i1.hom.base :=
  congrArg (fun h : X2 ⟶ X'1 ↦ h.hom.base) φ.comm_top

/-- Open-set identification induced by `i₂ ≫ φ = g ≫ i₁`. -/
def comm_top_preimage (φ : FittingMap D) (U : Opens X'1) :
    (Opens.map g.hom.base).obj ((Opens.map i1.hom.base).obj U) =
      (Opens.map i2.hom.base).obj ((Opens.map φ.hom.hom.base).obj U) :=
  (congrArg (fun f : X2.carrier ⟶ X'1.carrier ↦ (Opens.map f).obj U)
    (comm_top_base_eq φ)).symm

/-- Identification `i₁_* g_* 𝒢₂ ≅ φ_* i₂_* 𝒢₂` along the top face of the cube. -/
def perturbTargetIso (φ : FittingMap D) :
    (i1 _*).obj ((g _*).obj (idealModule i2)) ≅
      (φ.hom _*).obj ((i2 _*).obj (idealModule i2)) :=
  (pushforwardCompIso g i1).symm.app (idealModule i2) ≪≫
    (eqToIso (congrArg (fun h : X2 ⟶ X'1 ↦ (h _*).obj (idealModule i2))
      φ.comm_top)).symm ≪≫
    (pushforwardCompIso i2 φ.hom).app (idealModule i2)

/-- Two fitting maps have the same underlying continuous map, because both fill the top face
of the cube and `i₂` is a homeomorphism. -/
def hom_base_eq (φ φ' : FittingMap D) :
    φ.hom.hom.base = φ'.hom.hom.base :=
  Iff.mp (cancel_epi i2.hom.base)
    ((comm_top_base_eq φ).trans (comm_top_base_eq φ').symm)

/-- The open of `X'₁` corresponding to an open of `X₁` along the thickening homeomorphism `i₁`. -/
def correspondingOpen (h : X1 ⟶ X'1) [IsFirstOrderThickening h] (V : Opens X1.carrier) :
    Opens X'1.carrier :=
  (Opens.map (thickeningBaseIso h).inv).obj V

/-- Identification `i₁⁻¹` of the corresponding open with the original open of `X₁`. -/
def correspondingOpenIso (h : X1 ⟶ X'1) [IsFirstOrderThickening h] (V : Opens X1.carrier) :=
  (Opens.mapMapIso (thickeningBaseIso h)).counitIso.app V

/-- `φ'^♯` as a structure-sheaf map on the same pushforward as `φ^♯`. -/
def transportedStructureSheaf (φ φ' : FittingMap D) :
    X'1.presheaf ⟶ φ.hom.hom.base _* X'2.presheaf :=
  φ'.hom.hom.c ≫ (TopCat.Presheaf.pushforwardEq (hom_base_eq φ φ').symm X'2.presheaf).hom

/-- Transport a section of `𝒪_{X₁}` to the corresponding open of `X'₁` along `i₁`. -/
def correspondingOpenSection (h : X1 ⟶ X'1) [IsFirstOrderThickening h]
    (V : Opens X1.carrier) (b : X1.presheaf.obj (op V)) :=
  X1.presheaf.map (correspondingOpenIso h V).hom.op b

end FittingMap

end AlgebraicGeometry.RingedSpace.Thickening
