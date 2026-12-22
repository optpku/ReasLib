/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Hom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Extension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal

/-!
# Compatible maps of mixed-scalar module extensions

Along a first-order thickening, a morphism of mixed-scalar extensions over prescribed
endpoint maps is an `𝒪_{X'}`-linear middle map making the kernel and cokernel squares commute.
The `𝒪_X`-linear Hom-action on that fiber is by adding `π ≫ i_* α ≫ ι`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Preadditive
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace (Modules)
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Hom.ModulePushforward.ClosedImmersion
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom

namespace ModuleExtension

variable {X X' : RingedSpace.{u}} {i : X ⟶ X'} [IsFirstOrderThickening i]

/-- The kernel inclusion of a mixed-scalar extension is a monomorphism. -/
instance instMono_ι (E : ModuleExtension i) : Mono E.ι :=
  E.shortExact.mono_f

/-- The cokernel projection of a mixed-scalar extension is an epimorphism. -/
instance instEpi_π (E : ModuleExtension i) : Epi E.π :=
  E.shortExact.epi_g

/-- An `𝒪_{X'}`-linear map of middle terms of mixed-scalar extensions along a first-order
thickening, compatible with given endpoint maps `ψ : 𝒦 ⟶ ℒ` and `φ : ℱ ⟶ 𝒢`. -/
@[ext]
structure CompatibleMap (E E' : ModuleExtension i)
    (ψ : E.kernel ⟶ E'.kernel) (φ : E.cokernel ⟶ E'.cokernel) where
  /-- The underlying morphism of middle `𝒪_{X'}`-modules. -/
  hom : E.middle ⟶ E'.middle
  /-- Compatibility with the inclusions of `i_* 𝒦` and `i_* ℒ`. -/
  comm_ι : E.ι ≫ hom = (pushforward i).map ψ ≫ E'.ι
  /-- Compatibility with the projections onto `i_* ℱ` and `i_* 𝒢`. -/
  comm_π : hom ≫ E'.π = E.π ≫ (pushforward i).map φ

namespace CompatibleMap

variable {E E' : ModuleExtension i}
variable {ψ : E.kernel ⟶ E'.kernel} {φ : E.cokernel ⟶ E'.cokernel}

/-- Assemble a compatible middle map from an `𝒪_{X'}`-linear morphism and the two commuting
squares with `ψ` and `φ`. -/
def of (hom : E.middle ⟶ E'.middle)
    (comm_ι : E.ι ≫ hom = (pushforward i).map ψ ≫ E'.ι)
    (comm_π : hom ≫ E'.π = E.π ≫ (pushforward i).map φ) :
    CompatibleMap E E' ψ φ where
  hom := hom
  comm_ι := comm_ι
  comm_π := comm_π

/-- The morphism of underlying short complexes of `𝒪_{X'}`-modules attached to a compatible
middle map. -/
def toShortComplexHom (φ' : CompatibleMap E E' ψ φ) :
    E.toShortComplex ⟶ E'.toShortComplex where
  τ₁ := (pushforward i).map ψ
  τ₂ := φ'.hom
  τ₃ := (pushforward i).map φ
  comm₁₂ := φ'.comm_ι.symm
  comm₂₃ := φ'.comm_π

end CompatibleMap

open CompatibleMap

end ModuleExtension
end AlgebraicGeometry.RingedSpace.Hom
