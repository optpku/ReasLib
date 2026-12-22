/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Nilpotent.Defs
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.Ring.Limits
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.Algebra.Category.Ring.Sheaf.Internal
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.CommRing.Sheaf.Internal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Extension.ExistenceObstruction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening.KernelMap
public import ReasLib.AlgebraicGeometry.RingedSite.FirstOrderThickening.MapObstruction
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import Mathlib.Algebra.Homology.BifunctorShift
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.QuasiIso
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.TermwiseFlat.QuasiIso
public import ReasLib.CategoryTheory.MorphismProperty.IsPreservedBy
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat.TermwiseFlat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.Functorial
public import ReasLib.CategoryTheory.Functor.Derived.Deformation
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.NaiveCotangent.InverseImage
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Homology.Embedding.TruncGE
public import ReasLib.CategoryTheory.DerivedCategory.Functor.CellModel
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Category.Ring.Colimits

/-!
# Constructions for map obstructions on ringed topoi

For the obstruction construction associated with maps of thickenings, this file sets up
good truncation from below in the derived category. Given a map of complexes `f : A ⟶ U`
that becomes a quasi-isomorphism after truncation in degrees at least `n`, the descent
construction transports a derived morphism `A ⟶ L` to one from `U` to `L` when `L`
is concentrated in degrees at least `n`.

The file also supplies a binary-colimit instance for sheaves of commutative rings under
weak sheafification and introduces the degree-zero complex functor for sheaves of modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open SheafOfModules.RingedSite
open scoped DerivedExt SheafOfModules.RingedSite

noncomputable section

set_option backward.privateInPublic true

universe w

namespace RingedSite.ToposHom.Thickening

namespace MapObstructionConstruction

section Truncation

variable {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 100000 in
private abbrev lowerComplex (n : ℤ) : CochainComplex E ℤ ⥤ CochainComplex E ℤ :=
  ComplexShape.Embedding.truncGEFunctor (embeddingUpIntGE n) E

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem lowerInverts (n : ℤ) :
    (HomologicalComplex.quasiIso E (up ℤ)).IsInvertedBy
      (lowerComplex n ⋙ DerivedCategory.Q) := by
  intro X Y f hf
  have h : QuasiIso f := hf
  have ht : QuasiIso (CochainComplex.truncGEMap f n) := by
    rw [CochainComplex.quasiIso_truncGEMap_iff]
    intro i _
    exact h.quasiIsoAt i
  exact Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso E (up ℤ)) _ ht

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 100000 in
private def lowerDerived (n : ℤ) : DerivedCategory E ⥤ DerivedCategory E :=
  Localization.lift (lowerComplex n ⋙ DerivedCategory.Q) (lowerInverts n) DerivedCategory.Q

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 100000 in
private def lowerFac (n : ℤ) : DerivedCategory.Q ⋙ lowerDerived (E := E) n ≅ lowerComplex n ⋙ DerivedCategory.Q :=
  Localization.fac (lowerComplex n ⋙ DerivedCategory.Q) (lowerInverts n) DerivedCategory.Q

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 100000 in
private def lowerHom (n : ℤ) {K L : CochainComplex E ℤ}
    (f : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) :
    DerivedCategory.Q.obj (K.truncGE n) ⟶ DerivedCategory.Q.obj (L.truncGE n) :=
  (lowerFac n).inv.app K ≫ (lowerDerived n).map f ≫ (lowerFac n).hom.app L

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 100000 in
private def descendLow {A U L : CochainComplex E ℤ} (n : ℤ) (f : A ⟶ U)
    (hf : QuasiIso (CochainComplex.truncGEMap f n)) (hL : L.IsGE n)
    (m : DerivedCategory.Q.obj A ⟶ DerivedCategory.Q.obj L) :
    DerivedCategory.Q.obj U ⟶ DerivedCategory.Q.obj L :=
  DerivedCategory.Q.map (U.πTruncGE n) ≫
    (Localization.isoOfHom DerivedCategory.Q (HomologicalComplex.quasiIso E (up ℤ))
      (CochainComplex.truncGEMap f n) hf).inv ≫ lowerHom n m ≫
    (Localization.isoOfHom DerivedCategory.Q (HomologicalComplex.quasiIso E (up ℤ))
      (L.πTruncGE n) ((CochainComplex.quasiIso_πTruncGE_iff L n).mpr hL)).inv

end Truncation

private theorem binarySheafColimits {E : Type*} [Category* E]
    (J : GrothendieckTopology E) [HasWeakSheafify J CommRingCat.{w}] :
    HasColimitsOfShape (Discrete WalkingPair) (Sheaf J CommRingCat.{w}) :=
  @CategoryTheory.Sheaf.instHasColimitsOfShape _ _ J CommRingCat.{w} _
    (Discrete WalkingPair) _ inferInstance
    (by infer_instance)

end MapObstructionConstruction

universe uC2 vC2 uC2p vC2p uB2 vB2 uB2p vB2p uC1 vC1 uC1p vC1p uB1 vB1 uB1p vB1p

variable {C2 : Type uC2} [Category.{vC2} C2] {JC2 : GrothendieckTopology C2}
variable [JC2.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JC2.HasSheafCompose (forget RingCat.{w})]
variable [JC2.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasSheafify JC2 AddCommGrpCat.{w}] [JC2.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JC2 CommRingCat.{w}] [JC2.WEqualsLocallyBijective CommRingCat.{w}]
variable {OC2 : Sheaf JC2 CommRingCat.{w}}

variable {C2p : Type uC2p} [Category.{vC2p} C2p] {JC2p : GrothendieckTopology C2p}
variable [JC2p.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JC2p.HasSheafCompose (forget RingCat.{w})]
variable [JC2p.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasSheafify JC2p AddCommGrpCat.{w}] [JC2p.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JC2p CommRingCat.{w}] [JC2p.WEqualsLocallyBijective CommRingCat.{w}]
variable {OC2p : Sheaf JC2p CommRingCat.{w}}

variable {B2 : Type uB2} [Category.{vB2} B2] {JB2 : GrothendieckTopology B2}
variable [JB2.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JB2.HasSheafCompose (forget RingCat.{w})]
variable [JB2.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasSheafify JB2 AddCommGrpCat.{w}] [JB2.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JB2 CommRingCat.{w}] [JB2.WEqualsLocallyBijective CommRingCat.{w}]
variable {OB2 : Sheaf JB2 CommRingCat.{w}}

variable {B2p : Type uB2p} [Category.{vB2p} B2p] {JB2p : GrothendieckTopology B2p}
variable [JB2p.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JB2p.HasSheafCompose (forget RingCat.{w})]
variable [JB2p.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasSheafify JB2p AddCommGrpCat.{w}] [JB2p.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JB2p CommRingCat.{w}] [JB2p.WEqualsLocallyBijective CommRingCat.{w}]
variable {OB2p : Sheaf JB2p CommRingCat.{w}}

variable {C1 : Type uC1} [Category.{vC1} C1] {JC1 : GrothendieckTopology C1}
variable [JC1.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JC1.HasSheafCompose (forget RingCat.{w})]
variable [JC1.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasSheafify JC1 AddCommGrpCat.{w}] [JC1.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JC1 CommRingCat.{w}] [JC1.WEqualsLocallyBijective CommRingCat.{w}]
variable {OC1 : Sheaf JC1 CommRingCat.{w}}

variable {C1p : Type uC1p} [Category.{vC1p} C1p] {JC1p : GrothendieckTopology C1p}
variable [JC1p.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JC1p.HasSheafCompose (forget RingCat.{w})]
variable [JC1p.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasSheafify JC1p AddCommGrpCat.{w}] [JC1p.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JC1p CommRingCat.{w}] [JC1p.WEqualsLocallyBijective CommRingCat.{w}]
variable {OC1p : Sheaf JC1p CommRingCat.{w}}

variable {B1 : Type uB1} [Category.{vB1} B1] {JB1 : GrothendieckTopology B1}
variable [JB1.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JB1.HasSheafCompose (forget RingCat.{w})]
variable [JB1.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasSheafify JB1 AddCommGrpCat.{w}] [JB1.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JB1 CommRingCat.{w}] [JB1.WEqualsLocallyBijective CommRingCat.{w}]
variable {OB1 : Sheaf JB1 CommRingCat.{w}}

variable {B1p : Type uB1p} [Category.{vB1p} B1p] {JB1p : GrothendieckTopology B1p}
variable [JB1p.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JB1p.HasSheafCompose (forget RingCat.{w})]
variable [JB1p.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasSheafify JB1p AddCommGrpCat.{w}] [JB1p.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JB1p CommRingCat.{w}] [JB1p.WEqualsLocallyBijective CommRingCat.{w}]
variable {OB1p : Sheaf JB1p CommRingCat.{w}}

namespace MapObstructionConstruction

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 100000 in
private abbrev omegaSingle :=
  HomologicalComplex.single (SheafOfModules (ringSheaf JC1 OC1)) (up ℤ) 0

end MapObstructionConstruction

namespace MapObstructionConstruction

variable [UnivLE.{max uC2 vC2, w}]

end MapObstructionConstruction

variable [UnivLE.{max uC2 vC2, w}]

end RingedSite.ToposHom.Thickening
