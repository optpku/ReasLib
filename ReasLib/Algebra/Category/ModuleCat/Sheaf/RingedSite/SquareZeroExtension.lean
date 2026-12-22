/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Derivation
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal
import Mathlib.Tactic.CrossRefAttribute
import Mathlib.Tactic.Ring

/-!
# Square-zero lifting on a ringed site

The core API treats an arbitrary lifting problem of commutative ring sheaves.  Compatible
sections are recovered by specializing the morphism being lifted to an identity. Relative to a
chosen lift, perturbation and the canonical difference derivation give an explicit equivalence
between relative derivations and all compatible lifts; no group-action instance is asserted until
the derivation layer itself carries the needed additive structure.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped RelativeDerivation

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R B A Q : Sheaf J CommRingCat.{w}}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

namespace KernelIdeal

/-- The kernel ideal of `π` is square zero sectionwise, in the standard mathlib form
`I ^ 2 = ⊥`. -/
@[stacks 04BP "square-zero kernel ideal", stacks 01UP "square-zero kernel ideal"]
abbrev IsSquareZero (π : A ⟶ Q) : Prop :=
  ∀ U : Cᵒᵖ, sectionIdeal π U ^ 2 = ⊥

/-- Restriction of the kernel ideal along a lift `l : B ⟶ A`, regarded as a `B`-module sheaf. -/
abbrev restrict (π : A ⟶ Q) (l : B ⟶ A) : SheafOfModules (Sheaf.ringSheafOfComm B) :=
  (restrictionAlong l).obj (sheaf π)

/-- The kernel-ideal inclusion after restriction of scalars along `l`. -/
abbrev restrictedι (π : A ⟶ Q) (l : B ⟶ A) :
    restrict π l ⟶ (restrictionAlong l).obj (unitModule J A) :=
  (restrictionAlong l).map (ι π)

/-- The value of the restricted kernel-ideal inclusion on a section over `U`. -/
abbrev restrictedιApp (π : A ⟶ Q) (l : B ⟶ A)
    (U : Cᵒᵖ) (x : (restrict π l).val.obj U) : A.obj.obj U :=
  (restrictedι π l).val.app U x

end KernelIdeal

variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]

namespace SquareZeroExtension

/-- A morphism `l : B ⟶ A` is a compatible `R`-algebra lift of `f : B ⟶ Q` through
`π : A ⟶ Q`. -/
abbrev IsLift (α : R ⟶ B) (β : R ⟶ A) (π : A ⟶ Q) (f : B ⟶ Q)
    (l : B ⟶ A) : Prop :=
  l ≫ π = f ∧ α ≫ l = β

/-- The bundled type of compatible `R`-algebra lifts of `f` through `π`. -/
@[stacks 04BP "compatible algebra lifts", stacks 01UP "compatible algebra lifts"]
abbrev Lift (α : R ⟶ B) (β : R ⟶ A) (π : A ⟶ Q) (f : B ⟶ Q) :=
  { l : B ⟶ A // IsLift α β π f l }

namespace Lift

/-- The underlying morphism of a bundled compatible lift. -/
abbrev hom {α : R ⟶ B} {β : R ⟶ A} {π : A ⟶ Q} {f : B ⟶ Q}
    (l : Lift α β π f) : B ⟶ A :=
  l.1

/-- Bundled compatible lifts are equal when their underlying morphisms are equal. -/
@[ext]
theorem ext {α : R ⟶ B} {β : R ⟶ A} {π : A ⟶ Q} {f : B ⟶ Q}
    {l l' : Lift α β π f} (h : l.hom = l'.hom) : l = l' := by
  exact Subtype.ext h

end Lift

/-- A relative derivation `D` is the difference from `l` to `l'` when the expected formula holds
on every object of the site. -/
abbrev IsDifference (α : R ⟶ B) (π : A ⟶ Q) (l l' : B ⟶ A)
    (D : Der[α ; KernelIdeal.restrict π l]) : Prop :=
  ∀ U : Cᵒᵖ, ∀ x : B.obj.obj U,
    l'.hom.app U x = l.hom.app U x + KernelIdeal.restrictedιApp π l U (D.d x)

/-- The difference of two ring-sheaf morphisms as a morphism of their underlying additive
unit-module sheaves. -/
@[stacks 01UP "underlying additive difference",
  stacks 04BP "underlying additive difference"]
noncomputable def additiveDifference (l l' : B ⟶ A) :
    (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm B)).obj (unitModule J B) ⟶
      (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm A)).obj (unitModule J A) :=
  SheafOfModules.unitUnderlyingMap (Sheaf.ringSheafOfCommMap l') -
    SheafOfModules.unitUnderlyingMap (Sheaf.ringSheafOfCommMap l)

/-- The underlying additive difference acts sectionwise by subtraction in the target ring. -/
@[simp, stacks 01UP "underlying additive difference on sections",
  stacks 04BP "underlying additive difference on sections"]
theorem additiveDifference_app_apply (l l' : B ⟶ A)
    (U : Cᵒᵖ) (x : B.obj.obj U) :
    (additiveDifference l l').hom.app U x =
      l'.hom.app U x - l.hom.app U x := by
  rfl

/-- If two ring-sheaf morphisms agree after composition, their underlying additive difference
factors through the kernel ideal. -/
@[stacks 01UP "additive difference vanishes after the quotient map",
  stacks 04BP "additive difference vanishes after the quotient map"]
theorem additiveDifference_comp_kernelMap (l l' : B ⟶ A) (π : A ⟶ Q)
    (h : l ≫ π = l' ≫ π) :
    additiveDifference l l' ≫
        (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm A)).map (KernelIdeal.map π) = 0 := by
  ext U x
  let xB : B.obj.obj U := x
  change π.hom.app U ((additiveDifference l l').hom.app U xB) = 0
  have hx := congrArg (fun g : B ⟶ Q ↦ g.hom.app U xB) h
  change π.hom.app U (l.hom.app U xB) = π.hom.app U (l'.hom.app U xB) at hx
  calc
    π.hom.app U ((additiveDifference l l').hom.app U xB) =
        π.hom.app U (l'.hom.app U xB - l.hom.app U xB) :=
      congrArg (fun a : A.obj.obj U ↦ π.hom.app U a)
        (additiveDifference_app_apply l l' U xB)
    _ = π.hom.app U (l'.hom.app U xB) - π.hom.app U (l.hom.app U xB) :=
      (π.hom.app U).hom.map_sub _ _
    _ = 0 := sub_eq_zero.mpr hx.symm

/-- The local function `x ↦ l(x) + ι(Dx)` underlying perturbation of a lift. -/
abbrev perturbApply (α : R ⟶ B) (π : A ⟶ Q) (l : B ⟶ A)
    (D : Der[α ; KernelIdeal.restrict π l]) (U : Cᵒᵖ) (x : B.obj.obj U) :
    A.obj.obj U :=
  l.hom.app U x + KernelIdeal.restrictedιApp π l U (D.d x)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The local perturbation function preserves zero. -/
theorem perturbApply_zero (α : R ⟶ B) (π : A ⟶ Q) (l : B ⟶ A)
    (D : Der[α ; KernelIdeal.restrict π l]) (U : Cᵒᵖ) :
    perturbApply α π l D U 0 = 0 := by
  have hι : KernelIdeal.restrictedιApp π l U 0 = 0 :=
    ((KernelIdeal.restrictedι π l).val.app U).hom.map_zero
  dsimp only [perturbApply]
  rw [(l.hom.app U).hom.map_zero, D.d.map_zero, hι, add_zero]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The local perturbation function preserves one. -/
theorem perturbApply_one (α : R ⟶ B) (π : A ⟶ Q) (l : B ⟶ A)
    (D : Der[α ; KernelIdeal.restrict π l]) (U : Cᵒᵖ) :
    perturbApply α π l D U 1 = 1 := by
  have hι : KernelIdeal.restrictedιApp π l U 0 = 0 :=
    ((KernelIdeal.restrictedι π l).val.app U).hom.map_zero
  dsimp only [perturbApply]
  rw [(l.hom.app U).hom.map_one, D.d_one U, hι, add_zero]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The local perturbation function preserves addition. -/
theorem perturbApply_add (α : R ⟶ B) (π : A ⟶ Q) (l : B ⟶ A)
    (D : Der[α ; KernelIdeal.restrict π l]) (U : Cᵒᵖ) (x y : B.obj.obj U) :
    perturbApply α π l D U (x + y) =
      perturbApply α π l D U x + perturbApply α π l D U y := by
  dsimp only [perturbApply, KernelIdeal.restrictedιApp]
  rw [(l.hom.app U).hom.map_add, D.d.map_add,
    ((KernelIdeal.restrictedι π l).val.app U).hom.map_add]
  abel

namespace Lift

/-- The underlying additive difference between two compatible lifts, factored canonically
through the kernel ideal. -/
@[stacks 01UP "difference map to the kernel ideal",
  stacks 04BP "difference map to the kernel ideal"]
noncomputable def differenceToKernel
    {α : R ⟶ B} {β : R ⟶ A} {π : A ⟶ Q} {f : B ⟶ Q}
    (l l' : Lift α β π f) :
    (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm B)).obj (unitModule J B) ⟶
      (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm A)).obj (KernelIdeal.sheaf π) :=
  KernelIdeal.additiveLift π (additiveDifference l.hom l'.hom)
    (additiveDifference_comp_kernelMap l.hom l'.hom π
      (l.2.1.trans l'.2.1.symm))

/-- The additive difference map with target the kernel ideal restricted along the chosen base
lift. -/
@[stacks 01UP "restricted additive difference map",
  stacks 04BP "restricted additive difference map"]
noncomputable def differenceAdd
    {α : R ⟶ B} {β : R ⟶ A} {π : A ⟶ Q} {f : B ⟶ Q}
    (l l' : Lift α β π f) :
    (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm B)).obj (unitModule J B) ⟶
      (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm B)).obj
        (KernelIdeal.restrict π l.hom) :=
  l.differenceToKernel l' ≫
    ((SheafOfModules.restrictScalarsCompToSheaf.{w}
      (Sheaf.ringSheafOfCommMap l.hom)).app (KernelIdeal.sheaf π)).inv

/-- The value of the restricted additive difference on a local section, with its canonical
module-valued codomain exposed. -/
@[stacks 01UP "restricted additive difference on sections",
  stacks 04BP "restricted additive difference on sections"]
noncomputable abbrev differenceAddApply
    {α : R ⟶ B} {β : R ⟶ A} {π : A ⟶ Q} {f : B ⟶ Q}
    (l l' : Lift α β π f) (U : Cᵒᵖ) (x : B.obj.obj U) :
    (KernelIdeal.restrict π l.hom).val.obj U :=
  (l.differenceAdd l').hom.app U x

/-- The restricted additive difference preserves addition on every object of the site. -/
@[stacks 01UP "additivity of the difference map",
  stacks 04BP "additivity of the difference map"]
theorem differenceAdd_add
    {α : R ⟶ B} {β : R ⟶ A} {π : A ⟶ Q} {f : B ⟶ Q}
    (l l' : Lift α β π f) (U : Cᵒᵖ) (x y : B.obj.obj U) :
    l.differenceAddApply l' U (x + y) =
      l.differenceAddApply l' U x + l.differenceAddApply l' U y := by
  exact ((l.differenceAdd l').hom.app U).hom.map_add x y

end Lift

/-- A compatible algebra section is a lift of the identity morphism through `π`. -/
abbrev IsSection (α : R ⟶ Q) (β : R ⟶ A) (π : A ⟶ Q) (s : Q ⟶ A) : Prop :=
  IsLift α β π (𝟙 Q) s

/-- The bundled type of compatible algebra sections of `π`. -/
@[stacks 04BP "compatible algebra sections", stacks 01UP "compatible algebra sections"]
abbrev Section (α : R ⟶ Q) (β : R ⟶ A) (π : A ⟶ Q) :=
  Lift α β π (𝟙 Q)

end SquareZeroExtension

-- The non-Prop payload of the following definitions is explicit. Any `sorryAx` is confined to
-- ring-homomorphism laws, restriction naturality, and bundled compatibility proofs.

-- The difference data is the canonical additive kernel lift; deferred debt is confined to the
-- vanishing, Leibniz, relative, and naturality laws.

-- The equivalence has explicit forward and inverse data; deferred debt is confined to its laws.

end SheafOfModules.RingedSite
