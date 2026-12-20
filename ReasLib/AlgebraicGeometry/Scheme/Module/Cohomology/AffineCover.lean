/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Order.Lattice.Nat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Diagonal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Acyclicity
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology.MayerVietoris
import Mathlib.Tactic.CrossRefAttribute

/-!
# Affine open covers and cohomological bounds

`Scheme.AffineOpenCover.HasCard` expresses the existence of a cover by
`t` affine opens and is equivalent to the existence of a bundled affine
open cover indexed up to equivalence by `Fin t`. On a quasi-compact
scheme, finite affine open covers exist and `Scheme.AffineOpenCover.number`
is their least cardinality.

For a finite family of opens, `Scheme.AffineOpenCover.cohomologyBound` takes
the maximum of the affine-cover number of each subfamily intersection
plus the size of that subfamily, minus one in natural-number arithmetic.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AffineOpenCover

variable {X : Scheme.{u}}

/-- `HasCard X t` means that `X` has an affine open cover indexed by `Fin t`. -/
def HasCard (X : Scheme.{u}) (t : ℕ) : Prop :=
  ∃ 𝒰 : Fin t → X.Opens, IsOpenCover 𝒰 ∧ ∀ i, IsAffineOpen (𝒰 i)

/-- `HasCard X t` is equivalently an affine-open-cover bundle whose index type is equivalent to
`Fin t`. -/
theorem hasCard_iff_nonempty (X : Scheme.{u}) (t : ℕ) :
    HasCard X t ↔ ∃ 𝒰 : X.AffineOpenCover, Nonempty (𝒰.I₀ ≃ Fin t) := by
  constructor
  · rintro ⟨𝒰, h𝒰, hAffine⟩
    refine ⟨ofIsOpenCover (fun i : ULift (Fin t) ↦ 𝒰 i.down) ?_
      (fun i ↦ hAffine i.down), ⟨Equiv.ulift⟩⟩
    change (⨆ i : ULift (Fin t), 𝒰 i.down) = ⊤
    simpa only [iSup_ulift] using h𝒰.iSup_eq_top
  · rintro ⟨𝒰, ⟨e⟩⟩
    refine ⟨fun i ↦ (𝒰.f (e.symm i)).opensRange, ?_,
      fun i ↦ isAffineOpen_opensRange (𝒰.f (e.symm i))⟩
    change (⨆ i, (𝒰.f (e.symm i)).opensRange) = ⊤
    exact (e.symm.iSup_comp (g := fun i ↦ (𝒰.f i).opensRange)).trans
      𝒰.openCover.iSup_opensRange

/-- A quasi-compact scheme has an affine open cover indexed by some finite type. -/
theorem exists_hasCard (X : Scheme.{u}) [CompactSpace X] : ∃ t, HasCard X t := by
  classical
  obtain ⟨s, hs⟩ := X.isBasis_affineOpens.isOpenCover.exists_finite_of_compactSpace
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s, (fun i ↦ (e.symm i).1.1), ?_,
    fun i ↦ (e.symm i).1.2⟩
  change (⨆ i, (e.symm i).1.1) = ⊤
  exact (e.symm.iSup_comp (g := fun i : s ↦ i.1.1)).trans hs

/-- Stacks 01XI: the minimal number of affine opens in a cover of `X`. -/
@[stacks 01XI] def number (X : Scheme.{u}) : ℕ := sInf {t | HasCard X t}

/-- On a quasi-compact scheme, the minimal affine-cover number is attained. -/
theorem number_hasCard (X : Scheme.{u}) [CompactSpace X] : HasCard X (number X) := by
  exact Nat.sInf_mem (exists_hasCard X)

/-- Every affine-open-cover cardinality bounds the minimal affine-cover number. -/
theorem number_le {X : Scheme.{u}} {t : ℕ} (ht : HasCard X t) : number X ≤ t := by
  exact Nat.sInf_le ht

/-- The affine-cover number is the least cardinality of an affine open cover. -/
theorem number_isLeast (X : Scheme.{u}) [CompactSpace X] :
    IsLeast {t | HasCard X t} (number X) := by
  exact ⟨number_hasCard X, fun _ ht ↦ number_le ht⟩

/-- Stacks 071L: the maximal intersection-wise affine-cover bound for a finite open cover. -/
@[stacks 071L] def cohomologyBound {m : ℕ} (U : Fin m → X.Opens) : ℕ :=
  Finset.univ.sup (fun I : Finset (Fin m) ↦
    I.card + number ((I.inf U : X.Opens) : Scheme) - 1)

end AlgebraicGeometry.Scheme.AffineOpenCover
