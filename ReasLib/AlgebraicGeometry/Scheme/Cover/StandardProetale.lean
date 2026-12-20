/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import ReasLib.AlgebraicGeometry.Scheme.Cover.AffineFamily

/-!
# Standard pro-étale covering families

Finite affine weakly étale chart families are concrete data for refinements
and local computations, with direct bridges to the weakly étale and pro-étale
precoverages.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A finite family of affine weakly étale maps whose images cover an affine
target scheme. -/
@[stacks 098E]
structure StandardProetaleCover (T : Scheme.{u}) [IsAffine T] where
  /-- The number of charts. -/
  n : ℕ
  /-- The affine source schemes. -/
  U : Fin n → Scheme.{u}
  /-- The chart maps to the target. -/
  map : (j : Fin n) → U j ⟶ T
  /-- Each source chart is affine. -/
  isAffine : ∀ j, IsAffine (U j)
  /-- Each chart map is weakly étale. -/
  weaklyEtale : ∀ j, WeaklyEtale (map j)
  /-- The chart images jointly cover the target. -/
  cover : ∀ t : T, ∃ j, t ∈ Set.range (map j)

/-- Construct a standard pro-étale cover from a finite affine family whose
charts are weakly étale and whose images cover the target. -/
def StandardProetaleCover.ofAffineFamily {T : Scheme.{u}} [IsAffine T]
    (family : AffineFamilyOver T) (weaklyEtale : ∀ j, WeaklyEtale (family.map j))
    (cover : ∀ t : T, ∃ j, t ∈ Set.range (family.map j)) :
    StandardProetaleCover T where
  n := family.n
  U := family.U
  map := family.map
  isAffine := family.isAffine
  weaklyEtale := weaklyEtale
  cover := cover

/-- The finite affine family underlying a standard pro-étale cover. -/
def StandardProetaleCover.toAffineFamily {T : Scheme.{u}} [IsAffine T]
    (𝒰 : StandardProetaleCover T) : AffineFamilyOver T where
  n := 𝒰.n
  U := 𝒰.U
  map := 𝒰.map
  isAffine := 𝒰.isAffine

/-- The finite chart family of a standard pro-étale cover as a canonical weakly
étale cover of the target. -/
def StandardProetaleCover.toWeaklyEtaleCover {T : Scheme.{u}} [IsAffine T]
    (𝒰 : StandardProetaleCover T) :
    Scheme.Cover (Scheme.precoverage (@WeaklyEtale)) T :=
  Scheme.Cover.mkOfCovers (Fin 𝒰.n) 𝒰.U 𝒰.map 𝒰.cover 𝒰.weaklyEtale

end AlgebraicGeometry
