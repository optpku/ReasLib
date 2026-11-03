/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Torsor
public import ReasLib.CategoryTheory.Monoidal.Cartesian.PseudoTorsor
public import stacks_project.Chap74.Lemma_74_11_6_Precoverage
public import stacks_project.Chap78.Definition_78_8_1_Action
public import stacks_project.Chap78.Definition_78_9_3_Covering

/-!
# Algebraic-space torsor API

Typed checks retain this import path for the shared mathematical API.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)
  (X : Action G)

#check (isTrivialOn_iff G X :
  ∀ {K : Precoverage (AlgebraicSpace S)} (U : B.Cover K),
    IsTrivialOn G X U ↔
      ∀ i : U.I₀, Nonempty ((Over.mk (U.f i) : Over B) ⟶ X.X))

#check (isTorsorFor_iff G X :
  ∀ (K : Precoverage (AlgebraicSpace S)),
    IsTorsorFor G X K ↔
      Mod.IsPseudoTorsor X ∧
        ∃ U : B.Cover K,
          ∀ i : U.I₀, Nonempty ((Over.mk (U.f i) : Over B) ⟶ X.X))

#check (IsTorsorFor.mono G X :
  ∀ {K L : Precoverage (AlgebraicSpace S)} (hKL : K ≤ L)
    (hX : IsTorsorFor G X K),
    IsTorsorFor G X L)

#check (isTorsor_iff G X :
  IsTorsor G X ↔
      Mod.IsPseudoTorsor X ∧
        ∃ U : B.Cover (AlgebraicSpace.fpqcPrecoverage S),
          ∀ i : U.I₀, Nonempty ((Over.mk (U.f i) : Over B) ⟶ X.X))

end AlgebraicGeometry.GroupAlgebraicSpace
