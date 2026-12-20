/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Symmetric
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Monoid
public import ReasLib.Algebra.Homology.Embedding.Monoidal
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import ReasLib.RingTheory.Sequence.Koszul.Family
public import ReasLib.CategoryTheory.Monoidal.Bimod.ChangeOfScalars
public import ReasLib.RingTheory.Sequence.Koszul.Map
public import ReasLib.CategoryTheory.GradedObject.Monoid
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.Multiplication
import Mathlib.Tactic.CrossRefAttribute

/-!
# Powers of finite-family Koszul complexes

This file separates the Koszul complex on the exact powers `f i ^ n` from the zero-based indexing
of the usual inverse system, whose stage `n` uses `f i ^ (n + 1)`. For `n ≤ m`, the transition
from exponent `m` to exponent `n` is induced by the explicit diagonal map multiplying coordinate
`i` by `f i ^ (m - n)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite

universe u v

variable {R : Type u} [CommRing R]

namespace KoszulComplex

/-- The linear form determined by the exact `n`th powers of a finite family. -/
@[stacks 0GZJ "exact-power Koszul linear forms"]
abbrev powLinearForm {ι : Type v} [Finite ι] (f : ι → R) (n : ℕ) :
    (ι → R) →ₗ[R] R :=
  koszulLinearForm (fun i ↦ f i ^ n)

/-- The diagonal linear map from exponent `m` toward exponent `n`, multiplying coordinate `i`
by `f i ^ (m - n)`. The order condition belongs to its compatibility theorem, not to this
underlying linear datum. -/
@[stacks 0GZJ "linear map underlying exact-power Koszul transitions"]
def powMapLinear {ι : Type v} (f : ι → R) (n m : ℕ) :
    (ι → R) →ₗ[R] (ι → R) :=
  LinearMap.pi fun i ↦ (f i ^ (m - n)) • LinearMap.proj i

/-- The exact-power diagonal map acts coordinatewise by `f i ^ (m - n)`. -/
@[simp]
theorem powMapLinear_apply {ι : Type v} (f : ι → R) (n m : ℕ)
    (x : ι → R) (i : ι) :
    powMapLinear f n m x i = f i ^ (m - n) * x i := by
  rfl

/-- The exact-power diagonal map intertwines the linear forms at exponents `m` and `n`. -/
@[stacks 0GZJ "compatibility of exact-power Koszul transitions"]
theorem powMapLinear_compatible {ι : Type v} [Finite ι] (f : ι → R) {n m : ℕ} (h : n ≤ m) :
    (powLinearForm f n).comp (powMapLinear f n m) = powLinearForm f m := by
  classical
  letI := Fintype.ofFinite ι
  apply LinearMap.ext
  intro x
  change Module.piEquiv ι R R (fun i ↦ f i ^ n) (powMapLinear f n m x) =
    Module.piEquiv ι R R (fun i ↦ f i ^ m) x
  simp only [Module.piEquiv_apply_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [powMapLinear_apply]
  calc
    (f i ^ (m - n) * x i) * f i ^ n = x i * (f i ^ (m - n) * f i ^ n) := by
      ac_rfl
    _ = x i * f i ^ m := by rw [← pow_add, Nat.sub_add_cancel h]

/-- The diagonal map at a reflexive exponent inequality is the identity. -/
@[simp]
theorem powMapLinear_refl {ι : Type v} (f : ι → R) (n : ℕ) :
    powMapLinear f n n = LinearMap.id := by
  ext x i
  simp

/-- Exact-power diagonal maps compose according to transitivity of exponent inequalities. -/
theorem powMapLinear_comp {ι : Type v} (f : ι → R) {n m l : ℕ}
    (h_nm : n ≤ m) (h_ml : m ≤ l) :
    (powMapLinear f n m).comp (powMapLinear f m l) = powMapLinear f n l := by
  ext x i
  simp only [LinearMap.comp_apply, powMapLinear_apply]
  rw [← mul_assoc, ← pow_add, show m - n + (l - m) = l - n by omega]

/-- The degree-`k` exterior-power component of the exact-power diagonal map.  It is independent of
the proof that the source exponent is no larger than the target exponent. -/
@[stacks 0GZJ "degreewise exact-power Koszul transition"]
noncomputable def powMapComponent {ι : Type v} (f : ι → R) (n m k : ℕ) :
    (ModuleCat.of R (ι → R)).exteriorPower k ⟶
      (ModuleCat.of R (ι → R)).exteriorPower k :=
  mapComponent (powMapLinear f n m) k

namespace Reindex

/-- Reindexing a finite family transports its exact-power Koszul linear form along
`LinearEquiv.piCongrLeft'`. -/
@[stacks 0GZJ "reindexed exact-power linear-form compatibility"]
theorem powLinearForm_reindex {ι κ : Type v} [Finite ι] [Finite κ]
    (f : ι → R) (e : ι ≃ κ) (n : ℕ) :
    (powLinearForm (fun j ↦ f (e.symm j)) n).comp
        (LinearEquiv.piCongrLeft' R (fun _ : ι ↦ R) e).toLinearMap =
      powLinearForm f n := by
  classical
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite κ
  apply LinearMap.ext
  intro x
  change Module.piEquiv κ R R (fun j ↦ f (e.symm j) ^ n)
      ((LinearEquiv.piCongrLeft' R (fun _ : ι ↦ R) e) x) =
    Module.piEquiv ι R R (fun i ↦ f i ^ n) x
  simp only [Module.piEquiv_apply_apply]
  exact e.symm.sum_comp (fun i ↦ x i • f i ^ n)

/-- The inverse coordinate reindexing transports the target exact-power linear form back. -/
@[stacks 0GZJ "inverse reindexed exact-power linear-form compatibility"]
theorem powLinearForm_reindex_symm {ι κ : Type v} [Finite ι] [Finite κ]
    (f : ι → R) (e : ι ≃ κ) (n : ℕ) :
    (powLinearForm f n).comp
        (LinearEquiv.piCongrLeft' R (fun _ : ι ↦ R) e).symm.toLinearMap =
      powLinearForm (fun j ↦ f (e.symm j)) n := by
  classical
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite κ
  apply LinearMap.ext
  intro x
  change Module.piEquiv ι R R (fun i ↦ f i ^ n)
      ((LinearEquiv.piCongrLeft' R (fun _ : ι ↦ R) e).symm x) =
    Module.piEquiv κ R R (fun j ↦ f (e.symm j) ^ n) x
  simp only [Module.piEquiv_apply_apply]
  apply Fintype.sum_equiv e
  intro i
  simp [LinearEquiv.piCongrLeft']

end Reindex

namespace Reindex

end Reindex

/-- The linear form determined by the `(n + 1)`st powers of a finite family. -/
@[stacks 0GZJ "powered Koszul linear forms",
  stacks 0H1E "powered Koszul linear forms"]
abbrev powerLinearForm {ι : Type v} [Finite ι] (f : ι → R) (n : ℕ) :
    (ι → R) →ₗ[R] R :=
  powLinearForm f (n + 1)

/-- Zero-based powered stage `n` is the exact-power linear form at exponent `n + 1`. -/
theorem powerLinearForm_eq_powLinearForm {ι : Type v} [Finite ι] (f : ι → R) (n : ℕ) :
    powerLinearForm f n = powLinearForm f (n + 1) := by
  rfl

/-- The diagonal linear map multiplying coordinate `i` by `f i`; for a finite family it underlies
the adjacent map from the `(n + 2)`nd-power Koszul stage to the `(n + 1)`st-power stage. -/
@[stacks 0GZJ "linear map underlying powered Koszul transitions"]
def powerStepLinearMap {ι : Type v} (f : ι → R) :
    (ι → R) →ₗ[R] (ι → R) :=
  LinearMap.pi fun i ↦ (f i) • LinearMap.proj i

/-- The zero-based adjacent diagonal map is the exact-power transition from exponent `n + 2`
to exponent `n + 1`. -/
theorem powerStepLinearMap_eq_powMapLinear {ι : Type v} (f : ι → R) (n : ℕ) :
    powerStepLinearMap f = powMapLinear f (n + 1) (n + 2) := by
  ext x i
  simp [powerStepLinearMap, powMapLinear]

/-- The diagonal step map intertwines consecutive powered linear forms. -/
@[stacks 0GZJ "compatibility of powered Koszul transitions"]
theorem powerStep_compatible {ι : Type v} [Finite ι] (f : ι → R) (n : ℕ) :
    (powerLinearForm f n).comp (powerStepLinearMap f) =
      powerLinearForm f (n + 1) := by
  rw [powerStepLinearMap_eq_powMapLinear f n]
  exact powMapLinear_compatible f (Nat.le_succ (n + 1))

/-- The degree-`k` exterior-power map induced by the adjacent diagonal datum; for a finite family
it underlies the transition from powered stage `n + 1` to powered stage `n`. -/
@[stacks 0GZJ "degreewise powered Koszul transition"]
noncomputable def powerStepComponent {ι : Type v} (f : ι → R) (k : ℕ) :
    (ModuleCat.of R (ι → R)).exteriorPower k ⟶
      (ModuleCat.of R (ι → R)).exteriorPower k :=
  mapComponent (powerStepLinearMap f) k

/-- The component of a zero-based adjacent transition agrees with the corresponding exact-power
component at every zero-based stage. -/
theorem powerStepComponent_eq_powMapComponent {ι : Type v} (f : ι → R)
    (n k : ℕ) :
    powerStepComponent f k = powMapComponent f (n + 1) (n + 2) k := by
  unfold powerStepComponent powMapComponent
  rw [powerStepLinearMap_eq_powMapLinear f n]

end KoszulComplex
