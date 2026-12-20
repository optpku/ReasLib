/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Envelope
public import ReasLib.Analysis.Convex.FiberInfimum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import ReasLib.Analysis.Convex.LinearImage

/-!
# Fenchel conjugates of linear images and pullbacks

Taking the Fenchel conjugate of a fiber infimum along a Euclidean linear
map amounts to precomposing the original conjugate with the adjoint. This
formula allows arbitrary extended-real functions and assigns positive
infinity to empty fibers. For a convex function, the conjugate of its
closure pulled back along the linear map is the closure of the fiber
infimum of its conjugate along the adjoint.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16.
-/

public section

namespace ERealConvex

/-- If `(a : EReal) - x = ⊥` with `a` real, then `x = ⊤`. -/
private lemma eq_top_of_coe_sub_eq_bot {a : ℝ} {x : EReal} :
    (a : EReal) - x = (⊥ : EReal) → x = ⊤ := by
  intro hEq
  cases hx : x with
  | bot =>
      have : False := by
        simp [hx] at hEq
      exact this.elim
  | coe r =>
      have : False := by
        simp [hx] at hEq
        exact (EReal.coe_ne_bot _ hEq)
      exact this.elim
  | top =>
      simp

/-- Subtracting an infimum equals the supremum of the translated values. -/
private lemma coeReal_sub_sInf_image_eq_sSup_image {α : Type*}
    (S : Set α) (φ : α → EReal) (a : ℝ) :
    ((a : EReal) - sInf (φ '' S)) =
      sSup ((fun x => (a : EReal) - φ x) '' S) := by
  classical
  by_cases hS : S = ∅
  · subst hS
    simp
  apply le_antisymm
  · refine (le_sSup_iff).2 ?_
    intro b hb
    by_cases hbtop : b = ⊤
    · subst hbtop
      exact le_top
    by_cases hbbot : b = ⊥
    · subst hbbot
      have htop : sInf (φ '' S) = (⊤ : EReal) := by
        refine (sInf_eq_top).2 ?_
        intro z hz
        rcases hz with ⟨x, hxS, rfl⟩
        have hle_bot : (a : EReal) - φ x ≤ (⊥ : EReal) := hb ⟨x, hxS, rfl⟩
        have hEq : (a : EReal) - φ x = (⊥ : EReal) := le_antisymm hle_bot bot_le
        exact eq_top_of_coe_sub_eq_bot hEq
      simp [htop]
    have hbtop' : b ≠ ⊤ := hbtop
    have hbbot' : b ≠ ⊥ := hbbot
    have hle_inf : (a : EReal) - b ≤ sInf (φ '' S) := by
      refine le_sInf ?_
      rintro z ⟨x, hxS, rfl⟩
      have hle : (a : EReal) - φ x ≤ b := hb ⟨x, hxS, rfl⟩
      have hle_add : (a : EReal) ≤ b + φ x := by
        have h1 : φ x ≠ (⊥ : EReal) ∨ b ≠ ⊤ := Or.inr hbtop'
        have h2 : φ x ≠ (⊤ : EReal) ∨ b ≠ ⊥ := Or.inr hbbot'
        exact (EReal.sub_le_iff_le_add h1 h2).1 hle
      exact EReal.sub_le_of_le_add' (by simpa [add_comm] using hle_add)
    have hA_le : (a : EReal) ≤ sInf (φ '' S) + b := by
      have h1 : b ≠ (⊥ : EReal) ∨ sInf (φ '' S) ≠ ⊤ := Or.inl hbbot'
      have h2 : b ≠ (⊤ : EReal) ∨ sInf (φ '' S) ≠ ⊥ := Or.inl hbtop'
      exact (EReal.sub_le_iff_le_add h1 h2).1 hle_inf
    have h1 : sInf (φ '' S) ≠ (⊥ : EReal) ∨ b ≠ ⊤ := Or.inr hbtop'
    have h2 : sInf (φ '' S) ≠ (⊤ : EReal) ∨ b ≠ ⊥ := Or.inr hbbot'
    exact (EReal.sub_le_iff_le_add h1 h2).2 (by simpa [add_comm] using hA_le)
  · refine sSup_le ?_
    rintro z ⟨x, hxS, rfl⟩
    have hle_inf : sInf (φ '' S) ≤ φ x := sInf_le ⟨x, hxS, rfl⟩
    have hsub_le : sInf (φ '' S) - φ x ≤ (0 : EReal) := by
      have h1 : φ x ≠ (⊥ : EReal) ∨ (0 : EReal) ≠ ⊤ := Or.inr (by simp)
      have h2 : φ x ≠ (⊤ : EReal) ∨ (0 : EReal) ≠ ⊥ := Or.inr (by simp)
      exact (EReal.sub_le_iff_le_add h1 h2).2 (by simp [hle_inf])
    have hle_add : (a : EReal) + (sInf (φ '' S) - φ x) ≤ (a : EReal) := by
      have hle_add' := add_le_add_left hsub_le (a : EReal)
      simpa [add_comm] using hle_add'
    have hle_add' : (a : EReal) - φ x + sInf (φ '' S) ≤ (a : EReal) := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hle_add
    have h1 : sInf (φ '' S) ≠ (⊥ : EReal) ∨ (a : EReal) ≠ ⊥ := Or.inr (by simp)
    have h2 : sInf (φ '' S) ≠ (⊤ : EReal) ∨ (a : EReal) ≠ ⊤ := Or.inr (by simp)
    exact (EReal.le_sub_iff_add_le h1 h2).2 hle_add'

/-- Collapsing the sup over fibers to a sup over the total space. -/
private lemma sSup_fibers_eq_sSup_range
    {α β : Type*} (A : α → β) (g : α → EReal) :
    sSup (Set.range fun y : β => sSup (g '' {x | A x = y})) = sSup (Set.range g) := by
  classical
  apply le_antisymm
  · refine sSup_le ?_
    rintro z ⟨y, rfl⟩
    refine sSup_le ?_
    rintro z' ⟨x, hx, rfl⟩
    exact le_sSup ⟨x, rfl⟩
  · refine sSup_le ?_
    rintro z ⟨x, rfl⟩
    have hxmem : g x ∈ g '' {x' | A x' = A x} := by
      exact ⟨x, by simp, rfl⟩
    have hle1 : g x ≤ sSup (g '' {x' | A x' = A x}) := le_sSup hxmem
    have hle2 :
        sSup (g '' {x' | A x' = A x}) ≤
          sSup (Set.range fun y : β => sSup (g '' {x | A x = y})) :=
      le_sSup ⟨A x, rfl⟩
    exact le_trans hle1 hle2

/-- Dot product with a linear map equals dot product with the adjoint. -/
private lemma dotProduct_map_eq_dotProduct_adjoint {n m : Nat}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : Fin n → ℝ) (yStar : Fin m → ℝ) :
    dotProduct (A (WithLp.toLp 2 x) : Fin m → ℝ) yStar =
      dotProduct x
        ((LinearMap.adjoint A) (WithLp.toLp 2 yStar) : Fin n → ℝ) := by
  have hinner :=
    LinearMap.adjoint_inner_right (A := A) (x := WithLp.toLp 2 x) (y := WithLp.toLp 2 yStar)
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hinner.symm

/-- Reindexing a `Set.range` along `WithLp.toLp` does not change the range. -/
private lemma range_toLp_eq_range {n : Nat}
    (g : EuclideanSpace ℝ (Fin n) → EReal) :
    Set.range g = Set.range (fun x : Fin n → ℝ => g (WithLp.toLp 2 x)) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(x : Fin n → ℝ), ?_⟩
    simp
  · rintro ⟨x, rfl⟩
    exact ⟨WithLp.toLp 2 x, rfl⟩

/-- The Fenchel conjugate of the infimum of `f` along the fibers of `A` is the
conjugate of `f` precomposed with the adjoint of `A`. This holds for arbitrary
extended-real-valued `f`, with empty fibers assigned `⊤`. -/
theorem fenchelConjugate_fiberInfimum {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (f : (Fin n → ℝ) → EReal) :
    fenchelConjugate
        (fun y => fiberInfimum A (fun x => f (x : Fin n → ℝ)) (WithLp.toLp 2 y)) =
      fun p => fenchelConjugate f (A.adjoint (WithLp.toLp 2 p) : Fin n → ℝ) := by
  classical
  funext p
  let g : EuclideanSpace ℝ (Fin n) → EReal :=
    fun x => ((dotProduct (A x : Fin m → ℝ) p : ℝ) : EReal) - f (x : Fin n → ℝ)
  let u : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) := fun x => (A x : Fin m → ℝ)
  have hfiber (y : Fin m → ℝ) :
      A ⁻¹' {WithLp.toLp 2 y} = {x | u x = y} := by
    ext x
    change A x = WithLp.toLp 2 y ↔ u x = y
    constructor
    · intro hx
      exact congrArg WithLp.ofLp hx
    · intro hx
      simpa [u] using congrArg (WithLp.toLp 2) hx
  have hrewrite (y : Fin m → ℝ) :
      ((dotProduct y p : ℝ) : EReal) -
          fiberInfimum A (fun x => f (x : Fin n → ℝ)) (WithLp.toLp 2 y) =
        sSup (g '' {x | u x = y}) := by
    rw [fiberInfimum, hfiber, coeReal_sub_sInf_image_eq_sSup_image]
    congr 1
    apply Set.image_congr
    intro x hx
    change u x = y at hx
    simp [g, ← hx, u]
  have hdot (x : Fin n → ℝ) :
      g (WithLp.toLp 2 x) =
        ((dotProduct x (A.adjoint (WithLp.toLp 2 p) : Fin n → ℝ) : ℝ) : EReal) - f x := by
    change ((dotProduct (A (WithLp.toLp 2 x) : Fin m → ℝ) p : ℝ) : EReal) - f x = _
    rw [dotProduct_map_eq_dotProduct_adjoint]
  simp only [fenchelConjugate_apply, hrewrite]
  calc
    _ = sSup (Set.range fun y : Fin m → ℝ => sSup (g '' {x | u x = y})) := by
      congr 1
      ext z
      constructor <;> rintro ⟨y, hy⟩ <;> exact ⟨y, hy.symm⟩
    _ = sSup (Set.range g) := sSup_fibers_eq_sSup_range u g
    _ = _ := by
      rw [range_toLp_eq_range]
      simp only [hdot]
      congr 1
      ext z
      constructor <;> rintro ⟨x, hx⟩ <;> exact ⟨x, hx.symm⟩

private theorem convexFunction_fiberInfimum {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) :
    ConvexFunction (fun y => fiberInfimum A (fun x => f (x : Fin n → ℝ)) (WithLp.toLp 2 y)) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let e' := EuclideanSpace.equiv (Fin m) ℝ
  have hf' := (convexFunctionOn_univ_iff_is_convex_function f).mp hf
  have hp := is_convex_function_precompose_affineMap hf' e.toLinearMap.toAffineMap
  have hi := is_convex_function_fiberInfimum_linearMap A hp
  exact (convexFunctionOn_univ_iff_is_convex_function _).mpr
    (is_convex_function_precompose_affineMap hi e'.symm.toLinearMap.toAffineMap)

/-- The conjugate of the adjoint fiber infimum of the conjugate of `g` is the
biconjugate of `g` pulled back along `A`. -/
private theorem conjugate_adjointImage_eq_biconjugate_comp {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (g : (Fin m → ℝ) → EReal) :
    fenchelConjugate (fun p => fiberInfimum A.adjoint
        (fun y => fenchelConjugate g (y : Fin m → ℝ)) (WithLp.toLp 2 p)) =
      fun x => fenchelConjugate (fenchelConjugate g) (A (WithLp.toLp 2 x) : Fin m → ℝ) := by
  simpa only [LinearMap.adjoint_adjoint] using
    fenchelConjugate_fiberInfimum A.adjoint (fenchelConjugate g)

/-- For convex `g`, the conjugate of the adjoint fiber infimum of its conjugate
is the convex-function closure of `g` pulled back along `A`. -/
private theorem conjugate_adjointImage_eq_closure_comp {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (g : (Fin m → ℝ) → EReal) (hg : ConvexFunction g) :
    fenchelConjugate (fun p => fiberInfimum A.adjoint
        (fun y => fenchelConjugate g (y : Fin m → ℝ)) (WithLp.toLp 2 p)) =
      fun x => convexFunctionClosure g (A (WithLp.toLp 2 x) : Fin m → ℝ) := by
  rw [conjugate_adjointImage_eq_biconjugate_comp, biconjugate_eq_convexFunctionClosure hg]

/-- For a convex function `g`, the conjugate of its closure pulled back along `A`
is the convex-function closure of the infimum of `g^*` along the fibers of the
adjoint of `A`. -/
theorem conjugate_closure_comp_eq_adjointImage_closure {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (g : (Fin m → ℝ) → EReal) (hg : ConvexFunction g) :
    fenchelConjugate (fun x => convexFunctionClosure g (A (WithLp.toLp 2 x) : Fin m → ℝ)) =
      convexFunctionClosure (fun p => fiberInfimum A.adjoint
        (fun y => fenchelConjugate g (y : Fin m → ℝ)) (WithLp.toLp 2 p)) := by
  rw [← conjugate_adjointImage_eq_closure_comp A g hg]
  exact biconjugate_eq_convexFunctionClosure
    (convexFunction_fiberInfimum A.adjoint (fenchelConjugate g)
      (fenchelConjugate_closedConvex (n := m) (f := g)).2)

end ERealConvex
