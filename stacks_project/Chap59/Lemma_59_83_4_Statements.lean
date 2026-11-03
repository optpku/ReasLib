/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Curve.Torsion

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open CategoryTheory.Sheaf

noncomputable section

universe u v w t

namespace AlgebraicGeometry.Etale.TorsionOnCurve

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}

/-- Compatibility name for the coverwise `p`-power torsion condition. -/
public abbrev IsPPowerTorsion (p : ℕ) (F : Sheaf J AddCommGrpCat.{u}) : Prop :=
  IsLocallyPPowerTorsion p F

/-- Local `p`-power torsion means annihilation after passing to a cover. -/
public theorem isPPowerTorsion_iff (p : ℕ) (F : Sheaf J AddCommGrpCat.{u}) :
    IsPPowerTorsion p F ↔
      ∀ (U : C) (s : F.obj.obj (op U)),
        ∃ cover : J.Cover U, ∀ arrow : cover.Arrow,
          ∃ n : ℕ, (p ^ n) • F.obj.map arrow.f.op s = 0 := Iff.rfl

/-- Compatibility name for local torsion of order invertible in the coefficient field.
In characteristic zero every nonzero natural order is allowed. -/
public abbrev IsPrimeToCharTorsion (k : Type t) [Field k]
    (F : Sheaf J AddCommGrpCat.{u}) : Prop :=
  IsLocallyPrimeToCharTorsion k F

/-- Prime-to-characteristic torsion uses local annihilators that are units in `k`. -/
public theorem isPrimeToCharTorsion_iff (k : Type t) [Field k]
    (F : Sheaf J AddCommGrpCat.{u}) :
    IsPrimeToCharTorsion k F ↔
      ∀ (U : C) (s : F.obj.obj (op U)),
        ∃ cover : J.Cover U, ∀ arrow : cover.Arrow,
          ∃ n : ℕ, n ≠ 0 ∧ IsUnit (n : k) ∧ n • F.obj.map arrow.f.op s = 0 := Iff.rfl

/-- The morphism `Spec k' ⟶ Spec k` induced by a field extension `k → k'`. -/
public def specMapOfAlgebra {k : Type u} [Field k] (k' : Type u) [Field k'] [Algebra k k'] :
    Spec (CommRingCat.of k') ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k k'))

/-- Evaluation of `specMapOfAlgebra` is `Spec.map` of the ring map of the field extension. -/
public theorem specMapOfAlgebra_eq {k : Type u} [Field k] (k' : Type u) [Field k'] [Algebra k k'] :
    specMapOfAlgebra k' = Spec.map (CommRingCat.ofHom (algebraMap k k')) := rfl

variable {k : Type u} [Field k]
variable [∀ Y : Scheme.{u}, HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ Y : Scheme.{u}, HasExt.{u} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ (Y : Scheme.{u}) (U : Y.Etale),
  HasWeakSheafify (Y.smallEtaleTopology.over U) AddCommGrpCat.{u}]
variable [∀ {S T : Scheme.{u}} (f : T ⟶ S),
  ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallEtaleTopology T.smallEtaleTopology).IsRightAdjoint]

variable [IsAlgClosed k]
variable (X : SchemeOverField k) [Scheme.Hom.FiniteType X.hom] [IsSeparated X.hom]
variable (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})

end AlgebraicGeometry.Etale.TorsionOnCurve
