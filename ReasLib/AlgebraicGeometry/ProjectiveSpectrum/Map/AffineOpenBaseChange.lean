/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Commutative
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Quasicoherent
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.ClosedImmersion
import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.TensorProductBaseChange

/-!
# Affine-open base change for projective spectra

This file relates projective spectra of graded rings modelling the sections of a
quasi-coherent graded algebra sheaf on nested affine opens.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

section TwistTransport

variable {A sigma : Type u} [CommRing A] [SetLike sigma A] [AddSubgroupClass sigma A]
variable {calA : Nat -> sigma} [GradedRing calA]

namespace ProjTwistPresentation

/-- Multiplication on the actual twists over a projective spectrum, transported through the
canonical identification of pullback along the identity. -/
noncomputable def mulOnSelf
    (P : ProjTwistPresentation calA)
    (W : ((Proj calA).Opens)ᵒᵖ) (a b : ℤ) :
    (P.actualTwist a).val.obj W →
      (P.actualTwist b).val.obj W →
        (P.actualTwist (a + b)).val.obj W :=
  fun x y ↦
    ((((Scheme.Modules.pullbackId (Proj calA)).hom.app
        (P.actualTwist (a + b))).val.app W).hom)
      (P.actualMul (𝟙 (Proj calA)) W a b
        ((((Scheme.Modules.pullbackId (Proj calA)).inv.app
            (P.actualTwist a)).val.app W).hom x)
        ((((Scheme.Modules.pullbackId (Proj calA)).inv.app
            (P.actualTwist b)).val.app W).hom y))

end ProjTwistPresentation

end TwistTransport

section MapTransport

variable {A B sigma tau : Type u}
variable [CommRing A] [SetLike sigma A] [AddSubgroupClass sigma A]
variable [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
variable {calA : Nat -> sigma} {calB : Nat -> tau} [GradedRing calA] [GradedRing calB]
variable {PcalA : ProjTwistPresentation calA} {PcalB : ProjTwistPresentation calB}
variable {psi : calA →+*ᵍ calB}

namespace ProjMap

/-- A comparison family on a full projective-spectrum map is compatible with multiplication
when it carries multiplication on pulled-back source twists to multiplication on target twists. -/
abbrev ThetaOnTargetMulCompatible
    (PcalA : ProjTwistPresentation calA)
    (PcalB : ProjTwistPresentation calB)
    (r : Proj calB ⟶ Proj calA)
    (theta : ∀ n : ℤ,
      (Scheme.Modules.pullback r).obj (PcalA.actualTwist n) ⟶ PcalB.actualTwist n) : Prop :=
  ∀ (W : ((Proj calB).Opens)ᵒᵖ) (a b : ℤ)
    (x : ((Scheme.Modules.pullback r).obj (PcalA.actualTwist a)).val.obj W)
    (y : ((Scheme.Modules.pullback r).obj (PcalA.actualTwist b)).val.obj W),
    (((theta (a + b)).val.app W).hom) (PcalA.actualMul r W a b x y) =
      PcalB.mulOnSelf W a b
        ((((theta a).val.app W).hom) x)
        ((((theta b).val.app W).hom) y)

end ProjMap

end MapTransport

namespace AffineOpenSectionProj

section

variable {S : Scheme.{u}}
variable {U U' : S.affineOpens}
variable {A A' sigma tau : Type u}
variable [CommRing A] [SetLike sigma A] [AddSubgroupClass sigma A]
variable [CommRing A'] [SetLike tau A'] [AddSubgroupClass tau A']
variable (calA : ℕ → sigma) [GradedRing calA]
variable (calA' : ℕ → tau) [GradedRing calA']

/-- Degreewise additive identifications between affine-open sections of a graded algebra sheaf
and a graded ring model preserve the degree-zero unit and all homogeneous products. -/
abbrev IsAffineOpenSectionModel
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    (U : S.affineOpens)
    (model : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ calA d) : Prop :=
  model 0 (𝒜.one (Opposite.op (U : S.Opens))) =
      (1 : calA 0) ∧
    ∀ (d e : ℕ)
      (x : (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)))
      (y : (𝒜.obj (Int.ofNat e)).val.obj (Opposite.op (U : S.Opens))),
      HEq
        (𝒜.mul (Opposite.op (U : S.Opens)) (Int.ofNat d) (Int.ofNat e) x y)
        ((model (d + e)).symm
          ((SetLike.gMul calA).mul (model d x) (model e y)))

/-- A compatible affine-open section model carries the sheaf unit to the graded unit. -/
theorem IsAffineOpenSectionModel.one_eq
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    (U : S.affineOpens)
    (model : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ calA d)
    (hModel : IsAffineOpenSectionModel calA 𝒜 U model) :
    model 0 (𝒜.one (Opposite.op (U : S.Opens))) =
      (1 : calA 0) :=
  hModel.1

/-- A compatible affine-open section model carries homogeneous sheaf multiplication to the
graded multiplication of its model. -/
theorem IsAffineOpenSectionModel.mul_eq
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    (U : S.affineOpens)
    (model : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ calA d)
    (hModel : IsAffineOpenSectionModel calA 𝒜 U model)
    (d e : ℕ)
    (x : (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)))
    (y : (𝒜.obj (Int.ofNat e)).val.obj (Opposite.op (U : S.Opens))) :
    HEq
      (𝒜.mul (Opposite.op (U : S.Opens)) (Int.ofNat d) (Int.ofNat e) x y)
      ((model (d + e)).symm
        ((SetLike.gMul calA).mul (model d x) (model e y))) :=
  hModel.2 d e x y

end

end AffineOpenSectionProj

end AlgebraicGeometry
