/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Extension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient
public import ReasLib.CategoryTheory.Sites.LocalIsoDescent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationBaseChange
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.CategoryTheory.Sites.LocallySurjective

/-!
# First-order thickenings of a ringed topos

After identifying underlying topoi, a first-order thickening of a ringed topos `(Sh(C), O)`
is a locally surjective square-zero morphism `π : O' ⟶ O` of commutative ring sheaves on `C`.
Morphisms of such thickenings of a fixed `O` induce `O`-module maps of kernel ideals. Complexes and short exact sequences are defined
by these induced maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- A same-site first-order thickening of a commutative ring sheaf `O` is a locally surjective
square-zero morphism `π : O' ⟶ O`. -/
class IsFirstOrderThickening {O' O : Sheaf J CommRingCat.{w}} (π : O' ⟶ O) : Prop where
  [isLocallySurjective : Sheaf.IsLocallySurjective π]
  /-- The kernel ideal of `π` is square zero. -/
  isSquareZero : KernelIdeal.IsSquareZero π

attribute [instance] IsFirstOrderThickening.isLocallySurjective

namespace FirstOrderThickening

variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasWeakSheafify J CommRingCat.{w}] [J.WEqualsLocallyBijective CommRingCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A morphism of first-order thickenings of a fixed ring sheaf `O` is a morphism of the
thickened ring sheaves over `O`. -/
structure Hom {O'₁ O'₂ O : Sheaf J CommRingCat.{w}} (π₁ : O'₁ ⟶ O) (π₂ : O'₂ ⟶ O)
    [IsFirstOrderThickening π₁] [IsFirstOrderThickening π₂] where
  /-- The morphism of thickened ring sheaves `O'₂ ⟶ O'₁`. -/
  hom : O'₂ ⟶ O'₁
  /-- The morphism lies over `O`. -/
  comm : hom ≫ π₁ = π₂

/-- The identity morphism of a first-order thickening. -/
def Hom.id {O' O : Sheaf J CommRingCat.{w}} (π : O' ⟶ O) [IsFirstOrderThickening π] :
    Hom π π where
  hom := 𝟙 O'
  comm := Category.id_comp π

/-- Composition of morphisms of first-order thickenings of a fixed ring sheaf. -/
def Hom.comp {O'₁ O'₂ O'₃ O : Sheaf J CommRingCat.{w}} {π₁ : O'₁ ⟶ O} {π₂ : O'₂ ⟶ O}
    {π₃ : O'₃ ⟶ O} [IsFirstOrderThickening π₁] [IsFirstOrderThickening π₂]
    [IsFirstOrderThickening π₃] (f : Hom π₁ π₂) (g : Hom π₂ π₃) : Hom π₁ π₃ where
  hom := g.hom ≫ f.hom
  comm := by rw [Category.assoc, f.comm, g.comm]

/-- A trivialization of a first-order thickening `π : O' ⟶ O` is a section of `π`. -/
def IsTrivialization {O' O : Sheaf J CommRingCat.{w}} (σ : O ⟶ O') (π : O' ⟶ O) : Prop :=
  σ ≫ π = 𝟙 O

end FirstOrderThickening

end SheafOfModules.RingedSite
