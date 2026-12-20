/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.CategoryTheory.Subobject.Limits
public import ReasLib.CategoryTheory.Filtration.Single
public import ReasLib.CategoryTheory.Filtration.Complex.Finite
public import ReasLib.CategoryTheory.Filtration.Complex.Definition
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Functors

@[expose] public section

open CategoryTheory.HomologicalComplex.Filtered
open Opposite

/-!
# The Stupid (Brutal Truncation) Filtration on a Cochain Complex

For a cochain complex `K` in an abelian category, the *stupid filtration* is the decreasing
filtration whose `p`-th stage is the "brutal" (stupid) truncation `σ≥p(K^•)`: the subcomplex
agreeing with `K` in degrees `≥ p` and vanishing in degrees `< p`.

## Main definitions

* `CochainComplex.stupidFiltration K` uses the single-step filtration at `n` on `K.X n`.
* `CochainComplex.stupidFiltration_hasFiniteFiltrations` proves termwise finiteness.

## Implementation notes

Stage evaluation, its natural inclusions, and termwise finite filtrations belong to the neutral
`CategoryTheory.Filtration.Complex` layer.  This file only owns the brutal-truncation-specific
construction and its comparison with Mathlib's `stupidTrunc`.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open CochainComplex

noncomputable section

universe v u

namespace CategoryTheory

namespace CochainComplex

section Filtrations

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

/-- The differential respects the single-step filtrations in each degree. -/
theorem stupidFiltration_d_preserves (K : CochainComplex 𝒜 ℤ) (p i j : ℤ) :
    Filtration.singleSubobject i (K.X i) p ≤
      (Subobject.pullback (K.d i j)).obj (Filtration.singleSubobject j (K.X j) p) := by
  rcases le_or_gt p i with hpi | hpi
  · by_cases hij : j = i + 1
    · rw [Filtration.singleSubobject_eq_top_of_le _ (show p ≤ j by omega),
        Subobject.pullback_top]
      exact le_top
    · apply Subobject.le_of_factors
      rw [pullback_factors_iff, K.shape i j (by simpa [ComplexShape.up, eq_comm] using hij),
        comp_zero]
      exact Subobject.factors_zero
  · rw [Filtration.singleSubobject_eq_bot_of_lt _ hpi]
    exact bot_le

/-- The stupid filtration of a cochain complex is concentrated at degree `n` on `K.X n`. -/
def stupidFiltration (K : CochainComplex 𝒜 ℤ) : FilteredComplex 𝒜 where
  X n := FilteredObject.single n (K.X n)
  d i j := FilteredObject.homOfLE (K.d i j) fun ⟨p⟩ => by
    change (Filtration.single i (K.X i)).subobject (op p) ≤
      (Subobject.pullback (K.d i j)).obj ((Filtration.single j (K.X j)).subobject (op p))
    rw [Filtration.subobject_single, Filtration.subobject_single]
    exact stupidFiltration_d_preserves K p i j
  shape i j h := FilteredObject.hom_ext (K.shape i j h)
  d_comp_d' i j k hij hjk := FilteredObject.hom_ext (K.d_comp_d' i j k hij hjk)

/-- The stupid filtration is finite in every degree. -/
theorem stupidFiltration_hasFiniteFiltrations (K : CochainComplex 𝒜 ℤ) :
    (stupidFiltration K).HasFiniteFiltrations :=
  fun n => Filtration.isFinite_single n (K.X n)

namespace StupidFiltration

/-- At an active degree, the corresponding stage of the stupid filtration is canonically
identified with the original term. -/
noncomputable def stageActiveIso
    (K : CochainComplex 𝒜 ℤ) (p n : ℤ) (hpn : p ≤ n) :
    (Stage.complex K.stupidFiltration p).X n ≅ K.X n := by
  exact @asIso 𝒜 _ _ _ ((Filtration.single n (K.X n)).ι.app (op p))
    (Filtration.isIso_single_ι_app_of_le (K.X n) hpn)

/-- A stupid-filtration stage vanishes below its cutoff. -/
theorem termIsZero_of_lt
    (K : CochainComplex 𝒜 ℤ) (p n : ℤ) (hnp : n < p) :
    IsZero ((Stage.complex K.stupidFiltration p).X n) := by
  exact Filtration.isZero_single_obj_of_lt (K.X n) hnp

end StupidFiltration

namespace StupidTrunc

/-- The natural-number index selected by `embeddingUpIntGE` represents a retained degree. -/
theorem toNatSub_eq
    (p n : ℤ) (hpn : p ≤ n) :
    (embeddingUpIntGE p).f (Int.toNat (n - p)) = n := by
  rw [ComplexShape.embeddingUpIntGE_f]
  omega

/-- At a retained degree, Mathlib's brutal truncation is canonically identified with the
original term. -/
noncomputable def activeIso
    (K : CochainComplex 𝒜 ℤ) (p n : ℤ) (hpn : p ≤ n) :
    (K.stupidTrunc (embeddingUpIntGE p)).X n ≅ K.X n :=
  K.stupidTruncXIso (embeddingUpIntGE p) (toNatSub_eq p n hpn)

/-- A brutal truncation vanishes below its cutoff. -/
theorem termIsZero_of_lt
    (K : CochainComplex 𝒜 ℤ) (p n : ℤ) (hnp : n < p) :
    IsZero ((K.stupidTrunc (embeddingUpIntGE p)).X n) := by
  refine K.isZero_stupidTrunc_X (embeddingUpIntGE p) n ?_
  simpa only [ComplexShape.notMem_range_embeddingUpIntGE_iff] using hnp

/-- On retained degrees, the differential of a brutal truncation is the original
differential under `activeIso`. -/
theorem d_viaActiveIso
    (K : CochainComplex 𝒜 ℤ) (p : ℤ) {i j : ℤ}
    (hpi : p ≤ i) (hpj : p ≤ j) :
    (StupidTrunc.activeIso K p i hpi).inv ≫
      (K.stupidTrunc (embeddingUpIntGE p)).d i j ≫
      (StupidTrunc.activeIso K p j hpj).hom =
        K.d i j := by
  let e : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℤ) := embeddingUpIntGE p
  let i₀ : ℕ := Int.toNat (i - p)
  let j₀ : ℕ := Int.toNat (j - p)
  have hi₀ : e.f i₀ = i := toNatSub_eq p i hpi
  have hj₀ : e.f j₀ = j := toNatSub_eq p j hpj
  change (StupidTrunc.activeIso K p i hpi).inv ≫
      ((K.restriction e).extend e).d i j ≫
      (StupidTrunc.activeIso K p j hpj).hom =
        K.d i j
  rw [HomologicalComplex.extend_d_eq (K := K.restriction e) (e := e) hi₀ hj₀]
  rw [HomologicalComplex.restriction_d_eq (K := K) (e := e) hi₀ hj₀]
  simp [StupidTrunc.activeIso, HomologicalComplex.stupidTrunc,
    HomologicalComplex.stupidTruncXIso, HomologicalComplex.restrictionXIso, e, i₀, j₀]

end StupidTrunc

namespace StupidFiltration

/-- The differential on a filtration stage commutes with its inclusion into the original
complex. -/
theorem d_comp_inclusion
    (K : CochainComplex 𝒜 ℤ) (p i j : ℤ) :
    (Stage.complex K.stupidFiltration p).d i j ≫
      (Stage.inclusion K.stupidFiltration p).f j =
        (Stage.inclusion K.stupidFiltration p).f i ≫ K.d i j := by
  exact ((K.stupidFiltration).d i j).comm (op p)

end StupidFiltration

end Filtrations

end CochainComplex

end CategoryTheory
