/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, Wanli Ma, Yijie Wang, Yunxi Duan
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Products with the ℓ² norm

The `L2Prod` constructions transport the norm, real inner product, and
completeness of `WithLp 2 (E × F)` to the ordinary product type. With
the transported norm the coordinate map is a linear isometry.

For `HilbertProd2 H`, the product of `H` with the real line, the squared
norm is `‖v‖ ^ 2 + r ^ 2` and the inner product is
`⟪v, w⟫_ℝ + r * s`. Negation of the first coordinate can be moved between
the arguments of the product inner product, and applying it twice
recovers the original point.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 9.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 15.
-/

public section

noncomputable section

namespace L2Prod

/-- The seminormed additive group on a raw product transported from its `L²` model. -/
@[expose, reducible] noncomputable def seminormedAddCommGroupToProd (E F : Type*)
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] :
    SeminormedAddCommGroup (E × F) :=
  WithLp.seminormedAddCommGroupToProd 2 E F

/-- The normed additive group on a raw product transported from its `L²` model. -/
@[expose, reducible] noncomputable def normedAddCommGroupToProd (E F : Type*)
    [NormedAddCommGroup E] [NormedAddCommGroup F] :
    NormedAddCommGroup (E × F) :=
  WithLp.normedAddCommGroupToProd 2 E F

/-- The normed-space structure on a raw product transported from its `L²` model. -/
@[expose, reducible] noncomputable def normedSpaceToProd (E F R : Type*)
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [NormedField R] [NormedSpace R E] [NormedSpace R F] :
    let _ := seminormedAddCommGroupToProd E F
    NormedSpace R (E × F) := by
  -- Local instance justification (defeq pin): the transported product norm must match the structure returned.
  -- Local instance justification (defeq pin): the inner product is defined for the transported product norm.
  letI := seminormedAddCommGroupToProd E F
  exact WithLp.normedSpaceSeminormedAddCommGroupToProd 2 E F (R := R)

/-- The real inner-product structure on a raw product transported from its `L²` model. -/
@[expose, reducible] noncomputable def innerProductSpaceToProd (E F : Type*)
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] :
    let _ := seminormedAddCommGroupToProd E F
    InnerProductSpace ℝ (E × F) := by
  -- Local instance justification (defeq pin): the inner product structure uses
  letI := seminormedAddCommGroupToProd E F
  -- Local instance justification (defeq pin): the inner product structure uses the transported normed-space structure.
  letI : NormedSpace ℝ (E × F) :=
    WithLp.normedSpaceSeminormedAddCommGroupToProd 2 E F
  exact {
    inner := fun x y => inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    norm_sq_eq_re_inner := by
      intro x
      change ‖WithLp.toLp 2 x‖ ^ 2 =
        RCLike.re (inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 x))
      exact InnerProductSpace.norm_sq_eq_re_inner (WithLp.toLp 2 x)
    conj_inner_symm := by
      intro x y
      change inner ℝ (WithLp.toLp 2 y) (WithLp.toLp 2 x) =
        inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y)
      simpa using real_inner_comm (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    add_left := by
      intro x y z
      change inner ℝ (WithLp.toLp 2 x + WithLp.toLp 2 y) (WithLp.toLp 2 z) =
        inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 z) +
          inner ℝ (WithLp.toLp 2 y) (WithLp.toLp 2 z)
      exact inner_add_left (WithLp.toLp 2 x) (WithLp.toLp 2 y) (WithLp.toLp 2 z)
    smul_left := by
      intro x y r
      change inner ℝ (r • WithLp.toLp 2 x) (WithLp.toLp 2 y) =
        r * inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y)
      simpa using real_inner_smul_left (WithLp.toLp 2 x) (WithLp.toLp 2 y) r }

/-- Completeness of a raw product equipped with its transported `L²` structure. -/
@[reducible] noncomputable def completeSpaceToProd (E F : Type*)
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [CompleteSpace E] [CompleteSpace F] :
    CompleteSpace (E × F) := by
  -- Local instance justification (defeq pin): completeness is for the transported product topology.
  letI := seminormedAddCommGroupToProd E F
  infer_instance

/-- The coordinate map to `WithLp 2 (E × F)` is a real linear isometry when the raw
product carries the transported `L²` norm. -/
@[expose] noncomputable def toLpLinearIsometryEquiv (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    @LinearIsometryEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _ (E × F) (WithLp 2 (E × F))
      (seminormedAddCommGroupToProd E F) _ Prod.instModule _ :=
  @LinearIsometryEquiv.mk ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _ (E × F) (WithLp 2 (E × F))
    (seminormedAddCommGroupToProd E F) _ Prod.instModule _
    (WithLp.linearEquiv 2 ℝ (E × F)).symm
    (fun x ↦ (WithLp.norm_seminormedAddCommGroupToProd 2 E F x).symm)

end L2Prod

end

end

@[expose] public section

open scoped InnerProductSpace

universe u

/-- The `ℓ²` product of a type `H` with the real line. -/
abbrev HilbertProd2 (H : Type u) : Type u := WithLp 2 (H × ℝ)

namespace HilbertProd2

/-- Construct a point of `HilbertProd2 H` from its two coordinates. -/
def mk {H : Type u} (v : H) (r : ℝ) : HilbertProd2 H :=
  WithLp.toLp 2 (v, r)

/-- The `H`-coordinate of a point of `HilbertProd2 H`. -/
def fst {H : Type u} (x : HilbertProd2 H) : H :=
  (WithLp.ofLp x).1

/-- The real coordinate of a point of `HilbertProd2 H`. -/
def snd {H : Type u} (x : HilbertProd2 H) : ℝ :=
  (WithLp.ofLp x).2

/-- The first projection recovers the first coordinate supplied to `mk`. -/
@[simp]
theorem fst_mk {H : Type u} (v : H) (r : ℝ) : fst (mk v r) = v := by
  -- Unwrapping the `WithLp` constructor exposes the first component of the pair.
  rfl

/-- The second projection recovers the real coordinate supplied to `mk`. -/
@[simp]
theorem snd_mk {H : Type u} (v : H) (r : ℝ) : snd (mk v r) = r := by
  -- Unwrapping the `WithLp` constructor exposes the second component of the pair.
  rfl

/-- A point of `HilbertProd2 H` is reconstructed from its two projections. -/
@[simp]
theorem mk_fst_snd {H : Type u} (x : HilbertProd2 H) : mk (fst x) (snd x) = x := by
  -- The coordinate pair is `ofLp x`, so `toLp_ofLp` reconstructs `x`.
  simp only [mk, fst, snd]

/-- Two points of `HilbertProd2 H` are equal when both coordinates agree. -/
@[ext]
theorem ext {H : Type u} {x y : HilbertProd2 H}
    (hfst : fst x = fst y) (hsnd : snd x = snd y) : x = y := by
  -- Equality of both coordinates gives equality after applying the injective `ofLp` map.
  apply WithLp.ofLp_injective 2
  exact Prod.ext hfst hsnd

/-- The squared norm in `HilbertProd2 H` is the sum of the squared coordinate norms. -/
theorem norm_mk_sq {H : Type u} [NormedAddCommGroup H] (v : H) (r : ℝ) :
    ‖mk v r‖ ^ 2 = ‖v‖ ^ 2 + r ^ 2 := by
  -- Specialize the canonical `L²` product norm formula, then remove the real absolute value.
  simpa only [mk, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs] using
    WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (v, r))

/-- The norm of a Hilbert product point with zero scalar component is the norm
of its Hilbert component. -/
theorem norm_mk_zero {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : H) : ‖mk v 0‖ = ‖v‖ := by
  simpa only [mk] using WithLp.norm_toLp_fst 2 H ℝ v

/-- The real inner product in `HilbertProd2 H` is the sum of the coordinate inner products. -/
theorem inner_mk {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v w : H) (r s : ℝ) :
    ⟪mk v r, mk w s⟫_ℝ = ⟪v, w⟫_ℝ + r * s := by
  -- Expand the canonical product inner product and evaluate both `toLp` coordinate pairs.
  simp only [mk, WithLp.prod_inner_apply, Real.inner_apply]

end HilbertProd2

/-- Reflecting the first factor of an L² product in either argument gives the
same real inner product. -/
theorem WithLp.inner_neg_fst {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] (p q : WithLp 2 (E × F)) :
    ⟪WithLp.toLp 2 (-(WithLp.ofLp p).1, (WithLp.ofLp p).2), q⟫_ℝ =
      ⟪p, WithLp.toLp 2 (-(WithLp.ofLp q).1, (WithLp.ofLp q).2)⟫_ℝ := by
  simp [WithLp.prod_inner_apply, inner_neg_left, inner_neg_right]

/-- Negating the Euclidean coordinate of the L² product with the real line is an involution. -/
lemma signflip_H2_involutive {n : ℕ} :
    let E₂ := EuclideanSpace ℝ (Fin n)
    let H₂ := WithLp 2 (E₂ × ℝ)
    let σ₂ : H₂ → H₂ := fun p => WithLp.toLp 2 (- (WithLp.ofLp p).1, (WithLp.ofLp p).2)
    ∀ p : H₂, σ₂ (σ₂ p) = p := by
  dsimp
  intro p
  cases p with
  | toLp p =>
      cases p with
      | mk x μ =>
          simp
