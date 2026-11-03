/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.CategoryTheory.Functor.KanExtension.UniverseCertificates
public import stacks_project.Chap103.Lemma_103_8_3_LiftedCFG
public import stacks_project.Chap66.Lemma_66_29_2_Pullback
public import stacks_project.Chap66.«66_26_0_1_Pushforward»

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace
variable {S : Scheme.{u}}

instance smallTypeSheafifyLift (X : AlgebraicSpace S) :
    HasSheafify X.smallEtaleTopology (Type (u + 1)) :=
  Functor.UniverseKan.sheafifyTypes X.smallEtaleTopology

instance smallForgetRingLift (X : AlgebraicSpace S) :
    X.smallEtaleTopology.HasSheafCompose (forget RingCat.{u + 1}) := by infer_instance

end AlgebraicGeometry.AlgebraicSpace
