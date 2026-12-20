/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Syntomic.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Standard

/-!
# Finite standard syntomic covers

This module provides finite affine standard syntomic covers and their
conversion to canonical syntomic covers.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A finite family of affine standard syntomic charts whose images cover an
affine target scheme. -/
@[stacks 0229]
structure StandardSyntomicCovering (T : Scheme.{u}) [IsAffine T] where
  /-- The number of charts. -/
  n : ℕ
  /-- The affine source schemes of the charts. -/
  U : Fin n → Scheme.{u}
  /-- The chart maps to the target. -/
  map : ∀ j, U j ⟶ T
  /-- Each source chart is affine. -/
  isAffine : ∀ j, IsAffine (U j)
  /-- Each global-sections map is a relative global complete intersection. -/
  isRelativeGlobalCompleteIntersection : ∀ j,
    let R := Scheme.Γ.obj (Opposite.op T)
    let A := Scheme.Γ.obj (Opposite.op (U j))
    let φ : R →+* A := CommRingCat.Hom.hom (Scheme.Hom.appTop (map j))
    let _ : Algebra R A := φ.toAlgebra
    Algebra.IsRelativeGlobalCompleteIntersection R A
  /-- The set-theoretic images of all charts cover the target. -/
  cover : ∀ t : T, ∃ j, t ∈ Set.range (map j)

/-- Construct a finite standard syntomic covering from explicit affine charts,
their coordinate-ring conditions, and their covering property. -/
def StandardSyntomicCovering.ofCharts
    {T : Scheme.{u}} [IsAffine T]
    (n : ℕ) (U : Fin n → Scheme.{u}) (map : ∀ j, U j ⟶ T)
    (isAffine : ∀ j, IsAffine (U j))
    (isRelativeGlobalCompleteIntersection : ∀ j,
      let R := Scheme.Γ.obj (Opposite.op T)
      let A := Scheme.Γ.obj (Opposite.op (U j))
      let φ : R →+* A := CommRingCat.Hom.hom (Scheme.Hom.appTop (map j))
      let _ : Algebra R A := φ.toAlgebra
      Algebra.IsRelativeGlobalCompleteIntersection R A)
    (cover : ∀ t : T, ∃ j, t ∈ Set.range (map j)) :
    StandardSyntomicCovering T where
  n := n
  U := U
  map := map
  isAffine := isAffine
  isRelativeGlobalCompleteIntersection := isRelativeGlobalCompleteIntersection
  cover := cover

/-- The property that a chart in a standard syntomic covering is standard
syntomic. -/
def StandardSyntomicCovering.IsStandardSyntomic
    {T : Scheme.{u}} [IsAffine T] (𝒰 : StandardSyntomicCovering T) (j : Fin 𝒰.n) : Prop :=
  -- Local instance justification (defeq pin): Standard syntomicity uses the chart's stored affineness.
  letI : IsAffine (𝒰.U j) := 𝒰.isAffine j
  StandardSyntomic (𝒰.map j)

end AlgebraicGeometry
