/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yunfei Zhang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.EReal.Basic
public import ReasLib.Analysis.Convex.EffectiveDomain

public import ReasLib.Analysis.Convex.Conjugate.Coordinate
public import ReasLib.Analysis.Convex.ExtendedIndicator
import ReasLib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Order.Compact
/-!
# Fenchel conjugates restricted to a set

The restricted conjugate takes the supremum of the pairing minus the function
over a specified primal set. On an inner product space, the conjugate set
is its effective domain. In real coordinate space, restricting a real-valued
function gives the same conjugate as adding the extended indicator of the
set before conjugating. A continuous function on a nonempty compact set
has a finite restricted conjugate at every dual point.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 17.
* Charles R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 8.
-/

public section

noncomputable section

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The conjugate of a real-valued function `φ` restricted to `C` takes `y` to the
extended-real supremum over `x ∈ C` of the real differences `inner ℝ x y - φ x`. -/
@[expose]
def conjugateFunctional (C : Set E) (φ : E → ℝ) : E → EReal :=
  fun y ↦ sSup ((fun x : E ↦ ((inner ℝ x y - φ x : ℝ) : EReal)) '' C)

/-- At `y`, the restricted conjugate is the supremum of the image of `C` under
the extended-real coercion of `x ↦ inner ℝ x y - φ x`. -/
theorem conjugateFunctional_def (C : Set E) (φ : E → ℝ) (y : E) :
    conjugateFunctional C φ y =
      sSup ((fun x : E ↦ ((inner ℝ x y - φ x : ℝ) : EReal)) '' C) :=
  rfl

/-- On the whole space, the conjugate takes the supremum over the range of
`x ↦ ((inner ℝ x y - φ x : ℝ) : EReal)`. -/
theorem conjugateFunctional_univ_eq_sSup_range (φ : E → ℝ) (y : E) :
    conjugateFunctional Set.univ φ y =
      sSup (Set.range fun x : E ↦ ((inner ℝ x y - φ x : ℝ) : EReal)) := by
  rw [conjugateFunctional_def, Set.image_univ]

/-- The conjugate set is the effective domain of the restricted conjugate, consisting of
the points where its value is strictly below positive infinity. -/
@[expose]
def conjugateSet (C : Set E) (φ : E → ℝ) : Set E :=
  effective_domain (conjugateFunctional C φ)

/-- A point belongs to the conjugate set exactly when the restricted conjugate at that
point is strictly below positive infinity. -/
theorem mem_conjugateSet_iff (C : Set E) (φ : E → ℝ) (y : E) :
    y ∈ conjugateSet C φ ↔ conjugateFunctional C φ y < ⊤ :=
  Iff.rfl

end ConvexAnalysis

open scoped BigOperators Matrix

namespace ERealConvex

/-- The restricted Fenchel conjugate of an EReal-valued function on `S` is the
supremum of the coordinate pairing with points of `S` minus the function values. -/
@[expose] noncomputable def restrictedFenchelConjugate {n : Nat}
    (S : Set (Fin n → ℝ)) (f : S → EReal) (z : Fin n → ℝ) : EReal :=
  sSup (Set.range fun x : S => ((∑ i, z i * x.1 i : ℝ) : EReal) - f x)

/-- Evaluation of the restricted Fenchel conjugate uses the supremum over the subtype `S`. -/
theorem restrictedFenchelConjugate_apply {n : Nat}
    (S : Set (Fin n → ℝ)) (f : S → EReal) (z : Fin n → ℝ) :
    restrictedFenchelConjugate S f z =
      sSup (Set.range fun x : S => ((∑ i, z i * x.1 i : ℝ) : EReal) - f x) :=
  rfl

/-- The restricted supremum `ERealConvex.restrictedFenchelConjugate` matches the Fenchel
conjugate of the `+∞` extension. -/
lemma restrictedFenchelConjugate_eq_conjugate_add_indicator {n : Nat} {S : Set (Fin n → Real)}
    {f : (Fin n → Real) → Real} :
    (let fExt : (Fin n → Real) → EReal := fun x => (f x : EReal) + extendedIndicator S x
    ∀ z,
      ERealConvex.restrictedFenchelConjugate S (fun x => (f x.1 : EReal)) z =
        fenchelConjugate fExt z) := by
  classical
  intro fExt z
  rw [ERealConvex.restrictedFenchelConjugate_apply]
  show _ = sSup (Set.range fun x : Fin n → ℝ => ((x ⬝ᵥ z : ℝ) : EReal) - fExt x)
  apply le_antisymm
  · refine sSup_le ?_
    rintro y ⟨x, rfl⟩
    have hx : x.1 ∈ S := x.2
    refine le_sSup ?_
    refine ⟨x.1, ?_⟩
    simp [fExt, hx, dotProduct, mul_comm]
  · refine sSup_le ?_
    rintro y ⟨x, rfl⟩
    by_cases hx : x ∈ S
    · refine le_sSup ?_
      refine ⟨⟨x, hx⟩, ?_⟩
      simp [fExt, hx, dotProduct, mul_comm]
    ·
      have hx' : fExt x = (⊤ : EReal) := by
        simp [fExt, hx]
      have hbot :
          ((x ⬝ᵥ z : Real) : EReal) - fExt x = (⊥ : EReal) := by
        simp [hx', EReal.sub_top]
      simp [hbot]

/-- The restricted Fenchel conjugate of a real function continuous on a nonempty compact
coordinate set is finite in every direction. -/
theorem restrictedFenchelConjugate_finite_of_compact
    {n : Nat} {S : Set (Fin n → ℝ)} (hS_ne : S.Nonempty) (hS_compact : IsCompact S)
    {f : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f S) :
    ∀ z, restrictedFenchelConjugate S (fun x => (f x.1 : EReal)) z ≠ ⊤ ∧
      restrictedFenchelConjugate S (fun x => (f x.1 : EReal)) z ≠ ⊥ := by
  intro z
  rw [restrictedFenchelConjugate_apply]
  let g : (Fin n → ℝ) → ℝ := fun x => z ⬝ᵥ x - f x
  have hg : ContinuousOn g S := (continuous_dotProduct_const z).continuousOn.sub hf
  obtain ⟨M, hM⟩ := hS_compact.bddAbove_image hg
  have h_upper :
      sSup (Set.range fun x : S => ((∑ i, z i * x.1 i : ℝ) : EReal) - f x) ≤
        (M : EReal) := by
    refine sSup_le ?_
    rintro _ ⟨x, rfl⟩
    have hxM : g x ≤ M := hM (Set.mem_image_of_mem g x.2)
    simpa only [g, dotProduct, EReal.coe_sub] using EReal.coe_le_coe_iff.2 hxM
  obtain ⟨x, hx⟩ := hS_ne
  have h_lower :
      (g x : EReal) ≤
        sSup (Set.range fun x : S => ((∑ i, z i * x.1 i : ℝ) : EReal) - f x) := by
    apply le_sSup
    exact ⟨⟨x, hx⟩, by simp only [g, dotProduct, EReal.coe_sub]⟩
  exact ⟨ne_of_lt (h_upper.trans_lt (EReal.coe_lt_top M)),
    ne_of_gt ((EReal.bot_lt_coe (g x)).trans_le h_lower)⟩

end ERealConvex
