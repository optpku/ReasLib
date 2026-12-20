/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Monoidal.Cartesian.PseudoTorsor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sites.FpqcPrecoverage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Covering

/-!
# Torsors under group algebraic spaces

This module defines cover-local triviality for a pseudo action of a group
algebraic space and specializes it to the fpqc and five standard algebraic-space
precoverages.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)
  (X : Action G)

/-- A pseudo `G`-torsor is trivial on a chosen cover when it has a section over
every member of the cover. -/
def IsTrivialOn {K : Precoverage (AlgebraicSpace S)} (U : B.Cover K) : Prop :=
  ∀ i : U.I₀, Nonempty ((Over.mk (U.f i) : Over B) ⟶ X.X)

/-- Triviality on a chosen cover is memberwise existence of sections. -/
theorem isTrivialOn_iff {K : Precoverage (AlgebraicSpace S)} (U : B.Cover K) :
    IsTrivialOn G X U ↔
      ∀ i : U.I₀, Nonempty ((Over.mk (U.f i) : Over B) ⟶ X.X) := Iff.rfl

/-- A `G`-action is a torsor for `K` when it is a pseudo-torsor and is trivial
on some `K`-cover. -/
structure IsTorsorFor (K : Precoverage (AlgebraicSpace S)) : Prop where
  isPseudoTorsor : Mod.IsPseudoTorsor X
  exists_trivializingCover : ∃ U : B.Cover K, IsTrivialOn G X U

/-- Constructs a torsor for `K` from a pseudo-torsor and a chosen trivializing
cover. -/
def IsTorsorFor.ofTrivializingCover {K : Precoverage (AlgebraicSpace S)}
    (hX : Mod.IsPseudoTorsor X) (U : B.Cover K) (hU : IsTrivialOn G X U) :
    IsTorsorFor G X K where
  isPseudoTorsor := hX
  exists_trivializingCover := ⟨U, hU⟩

/-- The cover-and-sections characterization of a torsor for a precoverage. -/
theorem isTorsorFor_iff (K : Precoverage (AlgebraicSpace S)) :
    IsTorsorFor G X K ↔
      Mod.IsPseudoTorsor X ∧
        ∃ U : B.Cover K,
          ∀ i : U.I₀, Nonempty ((Over.mk (U.f i) : Over B) ⟶ X.X) :=
  ⟨fun hX ↦ ⟨hX.isPseudoTorsor, hX.exists_trivializingCover⟩,
    fun hX ↦ ⟨hX.1, hX.2⟩⟩

/-- A torsor for a precoverage remains a torsor after enlarging the
precoverage. -/
theorem IsTorsorFor.mono {K L : Precoverage (AlgebraicSpace S)} (hKL : K ≤ L)
    (hX : IsTorsorFor G X K) : IsTorsorFor G X L := by
  obtain ⟨U, hU⟩ := hX.exists_trivializingCover
  let V : B.Cover L :=
    { toPreZeroHypercover := U.toPreZeroHypercover
      mem₀ := hKL _ U.mem₀ }
  exact ⟨hX.isPseudoTorsor, ⟨V, hU⟩⟩

/-- A pseudo `G`-torsor that acquires sections on an fpqc covering. -/
abbrev IsTorsor : Prop :=
  IsTorsorFor G X (AlgebraicSpace.fpqcPrecoverage S)

/-- The fpqc cover-and-sections characterization of a principal homogeneous
`G`-space. -/
theorem isTorsor_iff :
    IsTorsor G X ↔
      Mod.IsPseudoTorsor X ∧
        ∃ U : B.Cover (AlgebraicSpace.fpqcPrecoverage S),
          ∀ i : U.I₀, Nonempty ((Over.mk (U.f i) : Over B) ⟶ X.X) :=
  isTorsorFor_iff G X _

end AlgebraicGeometry.GroupAlgebraicSpace
