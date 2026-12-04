/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Polyhedral.Function
public import ReasLib.Analysis.Convex.ProperFunctionOn
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Blocks
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import ReasLib.Analysis.AffineSpace.Hyperplane
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import ReasLib.Analysis.Convex.AffineFunction
import ReasLib.Analysis.Convex.Polyhedral.Epigraph
import ReasLib.Analysis.Convex.Polyhedral.Function.Add
import ReasLib.Analysis.Convex.Polyhedral.Function.Indicator
import ReasLib.Analysis.Convex.Polyhedral.Function.LinearMap
import ReasLib.Optimization.Duality.FenchelSeparation
import ReasLib.Analysis.Convex.Polyhedral.LinearMap
import ReasLib.Analysis.Convex.Polyhedral.Separation
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Blocks.DotProduct
import Mathlib.Tactic.ApplyFun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lifted epigraph separation for convex duality

The construction places the epigraph of `f` in the slice with last
coordinate `1` and the reflected epigraph of `α + g` in the slice with last
coordinate `-1`. When `g` is polyhedral, the reflected lift is polyhedral and
a bounded lower-boundary objective with negative height coefficient attains
its minimum. Separator bounds with negative height coefficient yield affine
minorants, while bounds with zero height coefficient give support inequalities
on the effective domains.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970). The source notice credits
  the ReasBook formalization of this book at project level.
-/

public section

open scoped Pointwise

namespace ERealConvex

/-- The epigraph of `α + g`, reflected in both its argument and height and packed into
the slice with last coordinate `-1`. -/
@[expose] noncomputable def shiftedLowerLiftedEpigraph {n : ℕ}
    (α : ℝ) (g : (Fin n → ℝ) → EReal) :
    Set (Fin (n + 2) → ℝ) :=
  {z | ∃ x : Fin n → ℝ, ∃ μ : ℝ,
      (α : EReal) + g x ≤ (μ : EReal) ∧
        z =
          prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (-x, -μ), (-1 : ℝ))}

/-- The real epigraph of `f` packed into the slice with last coordinate `1`. -/
@[expose] noncomputable def upperLiftedEpigraph {n : ℕ}
    (f : (Fin n → ℝ) → EReal) :
    Set (Fin (n + 2) → ℝ) :=
  {z | ∃ x : Fin n → ℝ, ∃ μ : ℝ,
      f x ≤ (μ : EReal) ∧
        z =
          prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (x, μ), (1 : ℝ))}

/-- At a finite point of a proper convex `g`, the shifted value `α + g x` yields a boundary
point of the reflected lifted epigraph. -/
lemma mem_shiftedLowerLiftedEpigraph_of_mem_domain {n : ℕ}
    {g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    {x : Fin n → ℝ}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g) :
    prodLinearEquiv_append_coord (n := n + 1)
        (prodLinearEquiv_append_coord (n := n) (-x, -(α + (g x).toReal)), (-1 : ℝ)) ∈
      shiftedLowerLiftedEpigraph α g := by
  let μ : ℝ := α + (g x).toReal
  have hgx_ne_top : g x ≠ (⊤ : EReal) :=
    mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := g) hx
  have hgx_ne_bot : g x ≠ (⊥ : EReal) := hg.2.2 x (by simp)
  have hgx_eq : g x = (((g x).toReal : ℝ) : EReal) := by
    simpa using (EReal.coe_toReal (x := g x) hgx_ne_top hgx_ne_bot).symm
  have hμ_eq : ((μ : ℝ) : EReal) = (α : EReal) + g x := by
    have hsum : (α : EReal) + g x = ((α + (g x).toReal : ℝ) : EReal) := by
      rw [hgx_eq]
      simp [EReal.coe_add, add_comm, add_left_comm, add_assoc]
    simpa [μ] using hsum.symm
  -- Use the exact finite `μ = α + g x` slice to place the lower generator in the corrected set.
  refine ⟨x, μ, ?_, rfl⟩
  simpa [hμ_eq] using (le_rfl : (α : EReal) + g x ≤ (α : EReal) + g x)

/-- A nonempty effective domain of a proper convex `g` gives a point in the reflected
shifted epigraph. -/
lemma shiftedLowerLiftedEpigraph_nonempty {n : ℕ}
    {g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hdom : Set.Nonempty (effectiveDomain (Set.univ : Set (Fin n → ℝ)) g)) :
    (shiftedLowerLiftedEpigraph α g).Nonempty := by
  rcases hdom with ⟨x, hx⟩
  -- Reuse the exact lower generator at the chosen finite point.
  refine ⟨prodLinearEquiv_append_coord (n := n + 1)
      (prodLinearEquiv_append_coord (n := n) (-x, -(α + (g x).toReal)), (-1 : ℝ)), ?_⟩
  exact
    mem_shiftedLowerLiftedEpigraph_of_mem_domain
      (n := n) (g := g) α hg hx

/-- Translating height `μ - α` by `α`, reflecting, and appending the last coordinate
gives the lower lifted point at height `μ`. -/
private lemma pack_shiftedLowerPoint {n : ℕ}
    (α μ : ℝ) (x : Fin n → ℝ) :
    let vLast : Fin (n + 2) → ℝ := prodLinearEquiv_append_coord (n := n + 1) (0, (-1 : ℝ))
    let vα : Fin (n + 1) → ℝ := prodLinearEquiv_append_coord (n := n) (0, α)
    let Aneg : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) := (-1 : ℝ) • LinearMap.id
    let Aembed : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) :=
      (prodLinearEquiv_append_coord (n := n + 1)).toLinearMap.comp
        (LinearMap.inl ℝ (Fin (n + 1) → ℝ) ℝ)
    vLast + Aembed (Aneg (vα + prodLinearEquiv_append_coord (n := n) (x, μ - α))) =
      prodLinearEquiv_append_coord (n := n + 1)
        (prodLinearEquiv_append_coord (n := n) (-x, -μ), (-1 : ℝ)) := by
  dsimp
  -- Unpack the outer `λ`-coordinate and then the inner `(x, μ)` coordinates.
  apply_fun (prodLinearEquiv_append_coord (n := n + 1)).symm using
    (prodLinearEquiv_append_coord (n := n + 1)).symm.injective
  ext x'
  · simpa [sub_eq_add_neg, add_comm] using
      congrArg (fun z : Fin (n + 1) → ℝ => z x')
        (by
          apply_fun (prodLinearEquiv_append_coord (n := n)).symm using
            (prodLinearEquiv_append_coord (n := n)).symm.injective
          simp [sub_eq_add_neg, add_comm] : -(prodLinearEquiv_append_coord (n := n) (x, μ - α)) -
              prodLinearEquiv_append_coord (n := n) (0, α) =
            prodLinearEquiv_append_coord (n := n) (-x, -μ))
  · simp

/-- Translating an original height `ν` by `α` before reflecting gives the lower lifted
point at height `α + ν`. -/
private lemma pack_shiftedLowerPoint_of_height
    {n : ℕ} (α ν : ℝ) (x : Fin n → ℝ) :
    let vLast : Fin (n + 2) → ℝ := prodLinearEquiv_append_coord (n := n + 1) (0, (-1 : ℝ))
    let vα : Fin (n + 1) → ℝ := prodLinearEquiv_append_coord (n := n) (0, α)
    let Aneg : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) := (-1 : ℝ) • LinearMap.id
    let Aembed : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) :=
      (prodLinearEquiv_append_coord (n := n + 1)).toLinearMap.comp
        (LinearMap.inl ℝ (Fin (n + 1) → ℝ) ℝ)
    vLast + Aembed (Aneg (vα + prodLinearEquiv_append_coord (n := n) (x, ν))) =
      prodLinearEquiv_append_coord (n := n + 1)
        (prodLinearEquiv_append_coord (n := n) (-x, -(α + ν)), (-1 : ℝ)) := by
  simpa only [add_sub_cancel_left] using pack_shiftedLowerPoint (α := α) (μ := α + ν) x

/-- The reflected shifted epigraph of a polyhedral convex function is polyhedral. It is
obtained by a vertical translation, a sign change, and an affine embedding. -/
lemma shiftedLowerLiftedEpigraph_polyhedral {n : ℕ}
    (α : ℝ) {g : (Fin n → ℝ) → EReal}
    (hg_poly : IsPolyhedralConvexFunction n g) :
    IsPolyhedralConvexSet (n + 2) (shiftedLowerLiftedEpigraph α g) := by
  let M0 : Set (Fin (n + 1) → ℝ) :=
    ((fun p => prodLinearEquiv_append_coord (n := n) p) '' epigraph (Set.univ : Set (Fin n → ℝ)) g)
  have hM0poly : IsPolyhedralConvexSet (n + 1) M0 := by
    -- Start from the packed epigraph characterization already included in `hg_poly`.
    exact hg_poly.2
  let vα : Fin (n + 1) → ℝ := prodLinearEquiv_append_coord (n := n) (0, α)
  have hMαpoly : IsPolyhedralConvexSet (n + 1) ((fun z => vα + z) '' M0) :=
    hM0poly.translate vα
  let Aneg : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) := (-1 : ℝ) • LinearMap.id
  have hMnegPoly : IsPolyhedralConvexSet (n + 1) (Aneg '' ((fun z => vα + z) '' M0)) := by
    -- After the vertical shift, flip all coordinates to match the lower-slice sign convention.
    exact hMαpoly.linear_image Aneg
  let Aembed : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) :=
    (prodLinearEquiv_append_coord (n := n + 1)).toLinearMap.comp
      (LinearMap.inl ℝ (Fin (n + 1) → ℝ) ℝ)
  have hMembedPoly :
      IsPolyhedralConvexSet (n + 2) (Aembed '' (Aneg '' ((fun z => vα + z) '' M0))) := by
    -- Embed the signed `(x, μ)` data into the ambient `(x, μ, λ)` coordinate space.
    exact hMnegPoly.linear_image Aembed
  let vLast : Fin (n + 2) → ℝ :=
    prodLinearEquiv_append_coord (n := n + 1) (0, (-1 : ℝ))
  have hLowerPoly :
      IsPolyhedralConvexSet (n + 2)
        ((fun z : Fin (n + 2) → ℝ => vLast + z) ''
          (Aembed '' (Aneg '' ((fun z => vα + z) '' M0)))) :=
    hMembedPoly.translate vLast
  have hEq :
      shiftedLowerLiftedEpigraph α g =
        ((fun z : Fin (n + 2) → ℝ => vLast + z) ''
          (Aembed '' (Aneg '' ((fun z => vα + z) '' M0)))) := by
    ext z
    constructor
    · rintro ⟨x, μ, hμ, rfl⟩
      -- Convert the shifted inequality into an ordinary epigraph point of `g`.
      have hμ' : g x + (α : EReal) ≤ (μ : EReal) := by
        simpa [add_comm] using hμ
      have hEpig : g x ≤ ((μ - α : ℝ) : EReal) :=
        (EReal.le_sub_iff_add_le (Or.inl (by simp)) (Or.inl (by simp))).2 hμ'
      have hPackedEq :
          vLast + Aembed (Aneg (vα + prodLinearEquiv_append_coord (n := n) (x, μ - α))) =
            prodLinearEquiv_append_coord (n := n + 1)
              (prodLinearEquiv_append_coord (n := n) (-x, -μ), (-1 : ℝ)) :=
        pack_shiftedLowerPoint
          (n := n) α μ x
      refine ⟨Aembed (Aneg (vα + prodLinearEquiv_append_coord (n := n) (x, μ - α))), ?_, hPackedEq⟩
      refine ⟨Aneg (vα + prodLinearEquiv_append_coord (n := n) (x, μ - α)), ?_, rfl⟩
      refine ⟨vα + prodLinearEquiv_append_coord (n := n) (x, μ - α), ?_, rfl⟩
      refine ⟨prodLinearEquiv_append_coord (n := n) (x, μ - α), ?_, rfl⟩
      exact ⟨(x, μ - α), (mem_epigraph_univ_iff (f := g)).2 hEpig, rfl⟩
    · intro hz
      rcases hz with ⟨w, hw, rfl⟩
      rcases hw with ⟨u, hu, rfl⟩
      rcases hu with ⟨y, hy, rfl⟩
      rcases hy with ⟨q, hq, rfl⟩
      rcases hq with ⟨p, hp, rfl⟩
      rcases p with ⟨x, ν⟩
      have hν : g x ≤ (ν : EReal) := (mem_epigraph_univ_iff (f := g)).1 hp
      have hPackedEq :
          vLast + Aembed (Aneg (vα + prodLinearEquiv_append_coord (n := n) (x, ν))) =
            prodLinearEquiv_append_coord (n := n + 1)
              (prodLinearEquiv_append_coord (n := n) (-x, -(α + ν)), (-1 : ℝ)) :=
        pack_shiftedLowerPoint_of_height
          (n := n) α ν x
      refine ⟨x, α + ν, ?_, hPackedEq⟩
      -- Recover the shifted lower inequality by adding `α` back to the original epigraph height.
      simpa [EReal.coe_add, add_assoc, add_left_comm, add_comm] using
        add_le_add_left hν (α : EReal)
  simpa [hEq] using hLowerPoly

/-- A real height above `f x` gives a point of the upper lifted epigraph at last coordinate `1`. -/
lemma mem_upperLiftedEpigraph {n : ℕ}
    {f : (Fin n → ℝ) → EReal} {x : Fin n → ℝ} {μ : ℝ}
    (hμ : f x ≤ (μ : EReal)) :
    prodLinearEquiv_append_coord (n := n + 1)
        (prodLinearEquiv_append_coord (n := n) (x, μ), (1 : ℝ)) ∈
      upperLiftedEpigraph f := by
  -- This is just the packed form of an ordinary epigraph witness.
  exact ⟨x, μ, hμ, rfl⟩

/-- Properness supplies a finite point and hence a point in the upper lifted epigraph. -/
lemma upperLiftedEpigraph_nonempty {n : ℕ}
    {f : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    (upperLiftedEpigraph f).Nonempty := by
  rcases properConvexFunctionOn_exists_finite_point (n := n) (f := f) hf with ⟨x0, μ0, hx0μ0⟩
  -- Pack the finite epigraph witness produced by properness.
  refine ⟨prodLinearEquiv_append_coord (n := n + 1)
      (prodLinearEquiv_append_coord (n := n) (x0, μ0), (1 : ℝ)), ?_⟩
  exact
    mem_upperLiftedEpigraph
      (f := f) (x := x0) (μ := μ0) (by simpa [hx0μ0])

/-- The upper lifted epigraph of a proper convex function is convex, as packing preserves
convex combinations within its last-coordinate slice. -/
lemma upperLiftedEpigraph_convex {n : ℕ}
    {f : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    Convex ℝ (upperLiftedEpigraph f) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rcases hz₁ with ⟨x₁, μ₁, hμ₁, rfl⟩
  rcases hz₂ with ⟨x₂, μ₂, hμ₂, rfl⟩
  have hEpiConv :
      Convex ℝ (epigraph (Set.univ : Set (Fin n → ℝ)) f) := by
    simpa using convex_epigraph_of_convexFunctionOn (f := f) (hf := hf.1)
  have hComboEpi :
      a • ((x₁, μ₁) : (Fin n → ℝ) × ℝ) + b • ((x₂, μ₂) : (Fin n → ℝ) × ℝ) ∈
        epigraph (Set.univ : Set (Fin n → ℝ)) f :=
    hEpiConv
      ((mem_epigraph_univ_iff (f := f)).2 hμ₁)
      ((mem_epigraph_univ_iff (f := f)).2 hμ₂)
      ha hb hab
  have hComboμ : f (a • x₁ + b • x₂) ≤ ((a * μ₁ + b * μ₂ : ℝ) : EReal) :=
    (mem_epigraph_univ_iff (f := f)).1 (by simpa using hComboEpi)
  have hInnerPair :
      a • (x₁, μ₁) + b • (x₂, μ₂) = (a • x₁ + b • x₂, a * μ₁ + b * μ₂) := by
    ext <;> simp
  have hInnerPacked :
      a • prodLinearEquiv_append_coord (n := n) (x₁, μ₁) +
          b • prodLinearEquiv_append_coord (n := n) (x₂, μ₂) =
        prodLinearEquiv_append_coord (n := n) (a • x₁ + b • x₂, a * μ₁ + b * μ₂) := by
    calc
      a • prodLinearEquiv_append_coord (n := n) (x₁, μ₁) +
          b • prodLinearEquiv_append_coord (n := n) (x₂, μ₂)
          =
        prodLinearEquiv_append_coord (n := n) (a • (x₁, μ₁) + b • (x₂, μ₂)) := by
          rw [← LinearEquiv.map_smul, ← LinearEquiv.map_smul, ← LinearEquiv.map_add]
      _ =
        prodLinearEquiv_append_coord (n := n) (a • x₁ + b • x₂, a * μ₁ + b * μ₂) := by
          rw [hInnerPair]
  have hOuterPair :
      a • (prodLinearEquiv_append_coord (n := n) (x₁, μ₁), (1 : ℝ)) +
          b • (prodLinearEquiv_append_coord (n := n) (x₂, μ₂), (1 : ℝ)) =
        (a • prodLinearEquiv_append_coord (n := n) (x₁, μ₁) +
            b • prodLinearEquiv_append_coord (n := n) (x₂, μ₂),
          (1 : ℝ)) := by
    ext <;> simp [hab]
  -- The packing map is linear on the epigraph coordinates, and `a + b = 1` keeps us in `λ = 1`.
  refine ⟨a • x₁ + b • x₂, a * μ₁ + b * μ₂, hComboμ, ?_⟩
  calc
    a •
        prodLinearEquiv_append_coord (n := n + 1)
          (prodLinearEquiv_append_coord (n := n) (x₁, μ₁), (1 : ℝ)) +
      b •
        prodLinearEquiv_append_coord (n := n + 1)
          (prodLinearEquiv_append_coord (n := n) (x₂, μ₂), (1 : ℝ))
        =
      prodLinearEquiv_append_coord (n := n + 1)
        (a • (prodLinearEquiv_append_coord (n := n) (x₁, μ₁), (1 : ℝ)) +
          b • (prodLinearEquiv_append_coord (n := n) (x₂, μ₂), (1 : ℝ))) := by
            rw [← LinearEquiv.map_smul, ← LinearEquiv.map_smul, ← LinearEquiv.map_add]
    _ =
      prodLinearEquiv_append_coord (n := n + 1)
        (a • prodLinearEquiv_append_coord (n := n) (x₁, μ₁) +
            b • prodLinearEquiv_append_coord (n := n) (x₂, μ₂),
          (1 : ℝ)) := by
            rw [hOuterPair]
    _ =
      prodLinearEquiv_append_coord (n := n + 1)
        (prodLinearEquiv_append_coord (n := n) (a • x₁ + b • x₂, a * μ₁ + b * μ₂),
          (1 : ℝ)) := by
            rw [hInnerPacked]

/-- The reflected lower epigraph misses the intrinsic interior of the upper epigraph
because their last coordinates are distinct. -/
private lemma lower_inter_intrinsicInterior_upper_eq_empty {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ) :
    shiftedLowerLiftedEpigraph α g ∩
        intrinsicInterior ℝ (upperLiftedEpigraph f) =
      (∅ : Set (Fin (n + 2) → ℝ)) := by
  ext z
  constructor
  · rintro ⟨hzLower, hzUpper⟩
    rcases hzLower with ⟨x, μ, _hμ, rfl⟩
    -- Any intrinsic-interior point of the upper packed set is still an upper packed point.
    have hzUpperMem :
        prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (-x, -μ), (-1 : ℝ)) ∈
          upperLiftedEpigraph f :=
      intrinsicInterior_subset (𝕜 := ℝ) (s := upperLiftedEpigraph f) hzUpper
    rcases hzUpperMem with ⟨x', μ', _hμ', hEq⟩
    -- Unpacking the last coordinate forces the impossible identity `-1 = 1`.
    apply_fun (prodLinearEquiv_append_coord (n := n + 1)).symm at hEq
    have hLast : (-1 : ℝ) = (1 : ℝ) := by
      simpa using congrArg (fun p : (Fin (n + 1) → ℝ) × ℝ => p.2) hEq
    linarith
  · intro hz
    exact hz.elim

/-- An oriented proper separator of the nonempty polyhedral lower lifted epigraph and the
upper lifted epigraph of a proper convex function can miss a point of the upper epigraph. -/
private lemma exists_oriented_liftedEpigraph_separator {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg_poly : IsPolyhedralConvexFunction n g)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hdomG : Set.Nonempty (effectiveDomain (Set.univ : Set (Fin n → ℝ)) g)) :
    ∃ β c : ℝ, ∃ b : Fin n → ℝ, ∃ t : ℝ,
      (∀ {x : Fin n → ℝ} {μ : ℝ}, f x ≤ (μ : EReal) →
        x ⬝ᵥ b + t * μ + c ≤ β) ∧
      (∀ {x : Fin n → ℝ}, x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g →
        β ≤ -x ⬝ᵥ b + t * (-(α + (g x).toReal)) - c) ∧
      ¬ upperLiftedEpigraph f ⊆
          {z : Fin (n + 2) → ℝ |
            z ⬝ᵥ
                prodLinearEquiv_append_coord (n := n + 1)
                  (prodLinearEquiv_append_coord (n := n) (b, t), c) =
              β} := by
  have hLowerPoly :
      IsPolyhedralConvexSet (n + 2) (shiftedLowerLiftedEpigraph α g) :=
    shiftedLowerLiftedEpigraph_polyhedral
      (n := n) (g := g) α hg_poly
  have hLowerNonempty :
      (shiftedLowerLiftedEpigraph α g).Nonempty :=
    shiftedLowerLiftedEpigraph_nonempty
      (n := n) (g := g) α hg hdomG
  have hUpperNonempty :
      (upperLiftedEpigraph f).Nonempty :=
    upperLiftedEpigraph_nonempty (n := n) (f := f) hf
  have hUpperConvex :
      Convex ℝ (upperLiftedEpigraph f) :=
    upperLiftedEpigraph_convex (n := n) (f := f) hf
  have hEmpty :
      shiftedLowerLiftedEpigraph α g ∩
          intrinsicInterior ℝ (upperLiftedEpigraph f) =
        (∅ : Set (Fin (n + 2) → ℝ)) :=
    lower_inter_intrinsicInterior_upper_eq_empty
      (n := n) (f := f) (g := g) α
  rcases
      (exists_properSeparation_not_subset_right_iff
        (n + 2)
        (shiftedLowerLiftedEpigraph α g)
        (upperLiftedEpigraph f)
        hLowerNonempty hUpperNonempty hUpperConvex hLowerPoly).2 hEmpty with
    ⟨H, hHproper, hUpperNotSubsetH⟩
  rcases hyperplaneSeparatesProperly_oriented (n + 2) H
      (shiftedLowerLiftedEpigraph α g)
      (upperLiftedEpigraph f) hHproper with
    ⟨w, β, _hw0, hHdef, hLowerGe, hUpperLe, _hnotBoth⟩
  let q : (Fin (n + 1) → ℝ) × ℝ := (prodLinearEquiv_append_coord (n := n + 1)).symm w
  let p : (Fin n → ℝ) × ℝ := (prodLinearEquiv_append_coord (n := n)).symm q.1
  have hdotPacked :
      ∀ (lam : ℝ) (x : Fin n → ℝ) (μ : ℝ),
        dotProduct
            (prodLinearEquiv_append_coord (n := n + 1)
              (prodLinearEquiv_append_coord (n := n) (x, μ), lam))
            w =
          x ⬝ᵥ p.1 + μ * p.2 + lam * q.2 := by
    intro lam x μ
    calc
      dotProduct
          (prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (x, μ), lam))
          w
          =
        dotProduct
            (prodLinearEquiv_append_coord (n := n + 1)
              (prodLinearEquiv_append_coord (n := n) (x, μ), lam))
            (prodLinearEquiv_append_coord (n := n + 1) q) := by
              simp [q]
      _ =
        dotProduct (prodLinearEquiv_append_coord (n := n) (x, μ)) q.1 + lam * q.2 := by
          simpa [q] using
            dotProduct_prodLinearEquiv_append_coord
              (n := n + 1)
              (p := (prodLinearEquiv_append_coord (n := n) (x, μ), lam))
              (q := q)
      _ = x ⬝ᵥ p.1 + μ * p.2 + lam * q.2 := by
          have hInner :
              dotProduct (prodLinearEquiv_append_coord (n := n) (x, μ)) q.1 =
                x ⬝ᵥ p.1 + μ * p.2 := by
            calc
              dotProduct (prodLinearEquiv_append_coord (n := n) (x, μ)) q.1 =
                  dotProduct (prodLinearEquiv_append_coord (n := n) (x, μ))
                    (prodLinearEquiv_append_coord (n := n) p) := by
                      simp [p]
              _ = x ⬝ᵥ p.1 + μ * p.2 := by
                    simpa [p] using
                      dotProduct_prodLinearEquiv_append_coord
                        (x, μ) p
          rw [hInner]
  refine ⟨β, q.2, p.1, p.2, ?_, ?_, ?_⟩
  · intro x μ hμ
    -- Evaluating the upper packed generator gives the raw upper affine inequality.
    have hz :
        prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (x, μ), (1 : ℝ)) ∈
          upperLiftedEpigraph f :=
      mem_upperLiftedEpigraph (f := f) (x := x) (μ := μ) hμ
    have hzLe : dotProduct
          (prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (x, μ), (1 : ℝ)))
          w ≤ β :=
      hUpperLe _ hz
    rw [hdotPacked (1 : ℝ) x μ, one_mul, mul_comm μ p.2] at hzLe
    nlinarith [hzLe]
  · intro x hxG
    -- Evaluating the exact lower packed generator gives the raw lower affine inequality.
    have hz :
        prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (-x, -(α + (g x).toReal)), (-1 : ℝ)) ∈
          shiftedLowerLiftedEpigraph α g :=
      mem_shiftedLowerLiftedEpigraph_of_mem_domain
        (n := n) (g := g) α hg hxG
    have hzGe : β ≤
        dotProduct
          (prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (-x, -(α + (g x).toReal)), (-1 : ℝ)))
          w :=
      hLowerGe _ hz
    rw [hdotPacked (-1 : ℝ) (-x) (-(α + (g x).toReal))] at hzGe
    rw [neg_dotProduct, neg_one_mul, mul_comm (-(α + (g x).toReal)) p.2] at hzGe
    simpa [sub_eq_add_neg] using hzGe
  · intro hSubset
    apply hUpperNotSubsetH
    intro z hzUpper
    have hzEq :
        z ⬝ᵥ
            prodLinearEquiv_append_coord (n := n + 1)
              (prodLinearEquiv_append_coord (n := n) (p.1, p.2), q.2) =
          β :=
      hSubset hzUpper
    have hzH : z ∈ H := by
      simpa [hHdef, q, p] using hzEq
    exact hzH

/-- Oriented lifted epigraph bounds with strictly negative height coefficient and nonpositive
level yield a common affine minorant of `α + g` on `dom g` and of `f` everywhere. -/
lemma exists_affineMinorant_of_liftedEpigraph_separator {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    {β c : ℝ} {b : Fin n → ℝ} {t : ℝ}
    (ht : t < 0) (hβ : β ≤ 0)
    (hUpper :
      ∀ {x : Fin n → ℝ} {μ : ℝ}, f x ≤ (μ : EReal) →
        x ⬝ᵥ b + t * μ + c ≤ β)
    (hLower :
      ∀ {x : Fin n → ℝ}, x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g →
        β ≤ -x ⬝ᵥ b + t * (-(α + (g x).toReal)) - c) :
    ∃ h : AffineMap ℝ (Fin n → ℝ) ℝ,
      (∀ x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g,
        (h x : EReal) ≤ (α : EReal) + g x) ∧
        (∀ x : Fin n → ℝ, (h x : EReal) ≤ f x) := by
  let hAff : AffineMap ℝ (Fin n → ℝ) ℝ :=
    (((-1 / t : ℝ) • dotProductLinear n b).toAffineMap) -
      AffineMap.const ℝ (Fin n → ℝ) ((β + c) / t)
  have hAff_repr :
      ∀ x : Fin n → ℝ, hAff x = (-β - c - x ⬝ᵥ b) / t := by
    intro x
    simp [hAff, dotProductLinear, div_eq_mul_inv, sub_eq_add_neg]
    ring
  refine ⟨hAff, ?_, ?_⟩
  · intro x hxG
    have hgx_ne_top : g x ≠ (⊤ : EReal) :=
      mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := g) hxG
    have hgx_ne_bot : g x ≠ (⊥ : EReal) := hg.2.2 x (by simp)
    let gx : ℝ := (g x).toReal
    let s : ℝ := α + gx
    have hgx_eq : g x = (gx : EReal) := by
      simpa [gx] using (EReal.coe_toReal (x := g x) hgx_ne_top hgx_ne_bot).symm
    have hs_eq : (α : EReal) + g x = (s : EReal) := by
      simp [s, hgx_eq, EReal.coe_add]
    have hLowerSlice : β ≤ -x ⬝ᵥ b + t * (-s) - c := by
      simpa [s, gx] using hLower (x := x) hxG
    have hLowerSlice' : β ≤ -x ⬝ᵥ b - t * s - c := by
      simpa [mul_comm, add_assoc, add_left_comm, add_comm, sub_eq_add_neg] using hLowerSlice
    have hNumerator : t * s ≤ -β - c - x ⬝ᵥ b := by
      have hStep0 :
          x ⬝ᵥ b + c + β ≤ x ⬝ᵥ b + c + (-x ⬝ᵥ b - t * s - c) :=
        add_le_add_right hLowerSlice' (x ⬝ᵥ b + c)
      have hStep' : β + x ⬝ᵥ b + c ≤ -(t * s) := by
        calc
          β + x ⬝ᵥ b + c = x ⬝ᵥ b + c + β := by ring
          _ ≤ x ⬝ᵥ b + c + (-x ⬝ᵥ b - t * s - c) := hStep0
          _ = x ⬝ᵥ b + (-x ⬝ᵥ b) - t * s := by ring
          _ = 0 - t * s := by simp
          _ = -(t * s) := by ring
      have hNeg : t * s ≤ -(β + x ⬝ᵥ b + c) := by
        simpa [neg_mul, mul_comm] using neg_le_neg hStep'
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hNeg
    have hReal : hAff x ≤ s := by
      rw [hAff_repr x]
      exact (div_le_iff_of_neg ht).2 (by simpa [mul_comm] using hNumerator)
    have hCoe : (hAff x : EReal) ≤ ((s : ℝ) : EReal) := by
      exact_mod_cast hReal
    calc
      (hAff x : EReal) ≤ (s : EReal) := hCoe
      _ = (α : EReal) + g x := hs_eq.symm
  · intro x
    -- The upper normalization compares the level-`β` numerator with the old zero-level one using
    -- the sign fact `β ≤ 0`.
    by_cases hfx_top : f x = (⊤ : EReal)
    · simpa [hfx_top]
    · have hfx_ne_bot : f x ≠ (⊥ : EReal) := hf.2.2 x (by simp)
      let μ : ℝ := (f x).toReal
      have hμ_eq : f x = (μ : EReal) := by
        simpa [μ] using (EReal.coe_toReal (x := f x) hfx_top hfx_ne_bot).symm
      have hUpperSlice : x ⬝ᵥ b + t * μ + c ≤ β := by
        exact hUpper (x := x) (μ := μ) (by simpa [hμ_eq])
      have hUpperSlice' : x ⬝ᵥ b + μ * t + c ≤ β := by
        simpa [mul_comm, add_assoc, add_left_comm, add_comm] using hUpperSlice
      have hUpperNumerator : μ * t ≤ β - c - x ⬝ᵥ b := by
        nlinarith [hUpperSlice']
      have hUpperReal : (β - c - x ⬝ᵥ b) / t ≤ μ := by
        exact (div_le_iff_of_neg ht).2 hUpperNumerator
      have hCompareReal : hAff x ≤ (β - c - x ⬝ᵥ b) / t := by
        rw [hAff_repr x]
        exact (div_le_div_right_of_neg ht).2 (by linarith)
      have hReal : hAff x ≤ μ := le_trans hCompareReal hUpperReal
      have hCoe : (hAff x : EReal) ≤ (μ : EReal) := by
        exact_mod_cast hReal
      calc
        (hAff x : EReal) ≤ (μ : EReal) := hCoe
        _ = f x := hμ_eq.symm

/-- An upper bound on the lifted epigraph of a proper convex function forces the height
coefficient to be nonpositive, since the epigraph contains arbitrarily large heights. -/
private lemma liftedEpigraph_separator_slope_nonpos {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (_hri :
      Set.Nonempty
        (euclideanRelativeInterior_fin n (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) ∩
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) g))
    {β c : ℝ} {b : Fin n → ℝ} {t : ℝ}
    (hUpper :
      ∀ {x : Fin n → ℝ} {μ : ℝ}, f x ≤ (μ : EReal) →
        x ⬝ᵥ b + t * μ + c ≤ β)
    (_hLower :
      ∀ {x : Fin n → ℝ}, x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g →
        β ≤ -x ⬝ᵥ b + t * (-(α + (g x).toReal)) - c)
    (_hUpperNotSubset :
      ¬ upperLiftedEpigraph f ⊆
          {z : Fin (n + 2) → ℝ |
            z ⬝ᵥ
                prodLinearEquiv_append_coord (n := n + 1)
                  (prodLinearEquiv_append_coord (n := n) (b, t), c) =
              β}) :
    t ≤ 0 := by
  -- First rule out a positive slope by pushing one finite upper epigraph point to arbitrarily
  -- large heights.
  have htle : t ≤ 0 := by
    rcases properConvexFunctionOn_exists_finite_point (n := n) (f := f) hf with ⟨x0, μ0, hx0μ0⟩
    have hμ0 : f x0 ≤ (μ0 : EReal) := by
      simpa [hx0μ0]
    by_contra htPos
    have htPos : 0 < t := lt_of_not_ge htPos
    let A : ℝ := |β - (x0 ⬝ᵥ b + t * μ0 + c)|
    let R : ℝ := A / t + 1
    have hRnonneg : 0 ≤ R := by
      have hDivNonneg : 0 ≤ A / t := by
        exact div_nonneg (by
          dsimp [A]
          exact abs_nonneg _) (le_of_lt htPos)
      dsimp [R]
      nlinarith
    have hμ0R : f x0 ≤ ((μ0 + R) : EReal) := by
      have hμle : (μ0 : ℝ) ≤ μ0 + R := by
        linarith
      exact le_trans hμ0 (by exact_mod_cast hμle)
    have hUpperR : x0 ⬝ᵥ b + t * (μ0 + R) + c ≤ β :=
      hUpper (x := x0) (μ := μ0 + R) hμ0R
    have hRle : t * R ≤ β - (x0 ⬝ᵥ b + t * μ0 + c) := by
      nlinarith [hUpperR]
    have hAbsBound : β - (x0 ⬝ᵥ b + t * μ0 + c) ≤ A := by
      simpa [A] using le_abs_self (β - (x0 ⬝ᵥ b + t * μ0 + c))
    have hAbsLt : A < t * R := by
      have hAbsNonneg : 0 ≤ A := by
        dsimp [A]
        exact abs_nonneg _
      have hEq : t * R = A + t := by
        dsimp [R]
        field_simp [htPos.ne']
      rw [hEq]
      nlinarith
    exact (not_le_of_gt hAbsLt) (le_trans hRle hAbsBound)
  exact htle

/-- For proper polyhedral convex `g` and a negative height coefficient, the packed
lower-boundary objective attains its minimum if bounded below on the effective domain. -/
lemma exists_lowerBoundary_minimizer
    {n : ℕ} (α : ℝ) {g : (Fin n → ℝ) → EReal}
    (hg_poly : IsPolyhedralConvexFunction n g)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    {β c : ℝ} {b : Fin n → ℝ} {t : ℝ}
    (ht : t < 0)
    (hLower :
      ∀ {x : Fin n → ℝ}, x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g →
        β ≤ -x ⬝ᵥ b + t * (-(α + (g x).toReal)) - c) :
    ∃ x0 : Fin n → ℝ,
      x0 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g ∧
        ∀ {x : Fin n → ℝ}, x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g →
          -x0 ⬝ᵥ b + t * (-(α + (g x0).toReal)) - c ≤
            -x ⬝ᵥ b + t * (-(α + (g x).toReal)) - c := by
  classical
  let L := ERealConvex.shiftedLowerLiftedEpigraph α g
  let wPacked : Fin (n + 2) → ℝ :=
    prodLinearEquiv_append_coord (n := n + 1)
      (prodLinearEquiv_append_coord (n := n) (b, t), c)
  let φ : (Fin (n + 2) → ℝ) → EReal :=
    fun z => ((z ⬝ᵥ wPacked : ℝ) : EReal)
  let F : (Fin (n + 2) → ℝ) → EReal :=
    fun z => extendedIndicator L z + φ z
  have hdotPacked :
      ∀ (lam : ℝ) (x : Fin n → ℝ) (μ : ℝ),
        dotProduct
            (prodLinearEquiv_append_coord (n := n + 1)
              (prodLinearEquiv_append_coord (n := n) (x, μ), lam))
            wPacked =
          x ⬝ᵥ b + μ * t + lam * c := by
    intro lam x μ
    calc
      dotProduct
          (prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (x, μ), lam))
          wPacked
          =
        dotProduct
            (prodLinearEquiv_append_coord (n := n + 1)
              (prodLinearEquiv_append_coord (n := n) (x, μ), lam))
            (prodLinearEquiv_append_coord (n := n + 1)
              (prodLinearEquiv_append_coord (n := n) (b, t), c)) := by
              simp [wPacked]
      _ =
        dotProduct (prodLinearEquiv_append_coord (n := n) (x, μ))
            (prodLinearEquiv_append_coord (n := n) (b, t)) + lam * c := by
          simpa using
            dotProduct_prodLinearEquiv_append_coord
              (n := n + 1)
              (p := (prodLinearEquiv_append_coord (n := n) (x, μ), lam))
              (q := (prodLinearEquiv_append_coord (n := n) (b, t), c))
      _ = x ⬝ᵥ b + μ * t + lam * c := by
          have hInner :
              dotProduct (prodLinearEquiv_append_coord (n := n) (x, μ))
                  (prodLinearEquiv_append_coord (n := n) (b, t)) =
                x ⬝ᵥ b + μ * t := by
            simpa using
              dotProduct_prodLinearEquiv_append_coord
                (n := n) (p := (x, μ)) (q := (b, t))
          rw [hInner]
  obtain ⟨xg, rg, hxgVal⟩ :=
    properConvexFunctionOn_exists_finite_point (n := n) (f := g) hg
  have hdomG : Set.Nonempty (effectiveDomain (Set.univ : Set (Fin n → ℝ)) g) := by
    refine ⟨xg, ?_⟩
    refine ⟨rg, ?_⟩
    rw [mem_epigraph_univ_iff]
    simpa [hxgVal]
  have hLpoly : IsPolyhedralConvexSet (n + 2) L :=
    ERealConvex.shiftedLowerLiftedEpigraph_polyhedral
      (n := n) (g := g) α hg_poly
  have hLconv : Convex ℝ L :=
    hLpoly.convex
  have hLnonempty : L.Nonempty :=
    ERealConvex.shiftedLowerLiftedEpigraph_nonempty
      (n := n) (g := g) α hg hdomG
  have hIndicatorPoly : IsPolyhedralConvexFunction (n + 2) (extendedIndicator L) :=
    hLpoly.extendedIndicator
  have hIndicatorProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin (n + 2) → ℝ)) (extendedIndicator L) :=
    properConvexFunctionOn_extendedIndicator_of_convex_of_nonempty hLconv hLnonempty
  have hφPoly : IsPolyhedralConvexFunction (n + 2) φ :=
    by
      -- Unfold the local alias so the affine-function polyhedral lemma applies definitionally.
      simpa [φ] using
        isPolyhedralConvexFunction_dotProduct_sub_const wPacked 0
  have hφProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin (n + 2) → ℝ)) φ :=
    by
      -- The same definitional unfolding packages the real affine map as a proper convex
      -- `EReal`-valued function.
      simpa [φ, sub_eq_add_neg] using
        properConvexFunctionOn_affine_dotProduct wPacked (-(0 : ℝ))
  have hFPoly : IsPolyhedralConvexFunction (n + 2) F := by
    simpa [F, φ] using
      hIndicatorPoly.add_of_proper hφPoly hIndicatorProper hφProper
  let A0 : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin 0 → ℝ) := 0
  let y0 : Fin 0 → ℝ := 0
  have hLowerOnL : ∀ z ∈ L, (β : EReal) ≤ φ z := by
    intro z hz
    rcases hz with ⟨x, μ, hμ, rfl⟩
    have hgx_ne_top : g x ≠ (⊤ : EReal) := by
      intro hgx_top
      have : (⊤ : EReal) ≤ (μ : EReal) := by
        simpa [hgx_top] using hμ
      exact (not_top_le_coe μ) this
    have hxDom : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g := by
      rw [effectiveDomain_eq]
      exact ⟨by simp, (lt_top_iff_ne_top).2 hgx_ne_top⟩
    have hgx_ne_bot : g x ≠ (⊥ : EReal) := hg.2.2 x (by simp)
    have hμrealE :
        (((α + (g x).toReal : ℝ) : EReal)) ≤ (μ : EReal) := by
      have hgx_eq : g x = (((g x).toReal : ℝ) : EReal) := by
        simpa using (EReal.coe_toReal (x := g x) hgx_ne_top hgx_ne_bot).symm
      have hμ' := hμ
      rw [hgx_eq] at hμ'
      simpa [EReal.coe_add] using hμ'
    have hμreal : α + (g x).toReal ≤ μ := by
      exact_mod_cast hμrealE
    have hneg : -μ ≤ -(α + (g x).toReal) := by
      linarith
    have htMul :
        t * (-(α + (g x).toReal)) ≤ t * (-μ) := by
      exact mul_le_mul_of_nonpos_left hneg (le_of_lt ht)
    have hβreal : β ≤ -x ⬝ᵥ b + t * (-μ) - c := by
      linarith [hLower (x := x) hxDom, htMul]
    have hphiEq :
        φ (prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (-x, -μ), (-1 : ℝ))) =
          ((-x ⬝ᵥ b + t * (-μ) - c : ℝ) : EReal) := by
      dsimp [φ]
      rw [hdotPacked (-1 : ℝ) (-x) (-μ)]
      change (((-x : Fin n → ℝ) ⬝ᵥ b + (-μ) * t + (-1 : ℝ) * c : ℝ) : EReal) =
          ((-x ⬝ᵥ b + t * (-μ) - c : ℝ) : EReal)
      congr 1
      ring
    rw [hphiEq]
    exact_mod_cast hβreal
  have hImageLower :
      (β : EReal) ≤ imageUnderLinearMap A0 F y0 := by
    rw [imageUnderLinearMap]
    refine le_sInf ?_
    rintro z ⟨x, _hxA, rfl⟩
    by_cases hxL : x ∈ L
    · have hβφ : (β : EReal) ≤ φ x := hLowerOnL x hxL
      have hFx : F x = φ x := by
        simp [F, hxL]
      rw [hFx]
      exact hβφ
    · have hFx : F x = (⊤ : EReal) := by
        change extendedIndicator L x + φ x = (⊤ : EReal)
        rw [extendedIndicator_of_not_mem hxL]
        simpa [φ] using
          (EReal.top_add_of_ne_bot (EReal.coe_ne_bot (x ⬝ᵥ wPacked)))
      rw [hFx]
      simp
  rcases hLnonempty with ⟨zW, hzW⟩
  have hImageUpper :
      imageUnderLinearMap A0 F y0 ≤ φ zW := by
    have hzWmem :
        F zW ∈ {z : EReal | ∃ x : Fin (n + 2) → ℝ, A0 x = y0 ∧ z = F x} := by
      refine ⟨zW, ?_, rfl⟩
      ext i
      exact Fin.elim0 i
    have hsInfLe :
        imageUnderLinearMap A0 F y0 ≤ F zW := by
      simpa [imageUnderLinearMap] using sInf_le hzWmem
    have hFzW : F zW = φ zW := by
      simp [F, hzW]
    rw [hFzW] at hsInfLe
    exact hsInfLe
  have hImage_ne_top : imageUnderLinearMap A0 F y0 ≠ (⊤ : EReal) := by
    intro htop
    have : (⊤ : EReal) ≤ φ zW := by
      simpa [htop] using hImageUpper
    exact (not_top_le_coe (zW ⬝ᵥ wPacked)) this
  have hImage_ne_bot : imageUnderLinearMap A0 F y0 ≠ (⊥ : EReal) := by
    intro hbot
    have : (β : EReal) ≤ (⊥ : EReal) := by
      simpa [hbot] using hImageLower
    simpa using this
  have hImageFinite :
      ∃ r : ℝ, imageUnderLinearMap A0 F y0 = (r : EReal) := by
    refine ⟨(imageUnderLinearMap A0 F y0).toReal, ?_⟩
    simpa using
      (EReal.coe_toReal (x := imageUnderLinearMap A0 F y0) hImage_ne_top hImage_ne_bot).symm
  rcases
      (hFPoly.exists_fiber_minimizer A0 y0 hImageFinite) with
    ⟨zMin, _hzMinA, hzMinEq⟩
  have hzMinL : zMin ∈ L := by
    by_contra hzMinNotL
    have hFtop : F zMin = (⊤ : EReal) := by
      change extendedIndicator L zMin + φ zMin = (⊤ : EReal)
      rw [extendedIndicator_of_not_mem hzMinNotL]
      simpa [φ] using
        (EReal.top_add_of_ne_bot (EReal.coe_ne_bot (zMin ⬝ᵥ wPacked)))
    have hImageTop : imageUnderLinearMap A0 F y0 = (⊤ : EReal) := by
      rw [hzMinEq, hFtop]
    exact hImage_ne_top hImageTop
  rcases hzMinL with ⟨x0, μ0, hμ0, rfl⟩
  have hgx0_ne_top : g x0 ≠ (⊤ : EReal) := by
    intro hgx0_top
    have : (⊤ : EReal) ≤ (μ0 : EReal) := by
      simpa [hgx0_top] using hμ0
    exact (not_top_le_coe μ0) this
  have hx0Dom : x0 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g := by
    rw [effectiveDomain_eq]
    exact ⟨by simp, (lt_top_iff_ne_top).2 hgx0_ne_top⟩
  have hμ0realE :
      (((α + (g x0).toReal : ℝ) : EReal)) ≤ (μ0 : EReal) := by
    have hgx0_ne_bot : g x0 ≠ (⊥ : EReal) := hg.2.2 x0 (by simp)
    have hgx0_eq : g x0 = (((g x0).toReal : ℝ) : EReal) := by
      simpa using (EReal.coe_toReal (x := g x0) hgx0_ne_top hgx0_ne_bot).symm
    have hμ0' := hμ0
    rw [hgx0_eq] at hμ0'
    simpa [EReal.coe_add] using hμ0'
  have hμ0real : α + (g x0).toReal ≤ μ0 := by
    exact_mod_cast hμ0realE
  refine ⟨x0, hx0Dom, ?_⟩
  intro x hx
  let zExact : Fin (n + 2) → ℝ :=
    prodLinearEquiv_append_coord (n := n + 1)
      (prodLinearEquiv_append_coord (n := n) (-x, -(α + (g x).toReal)), (-1 : ℝ))
  have hzExact : zExact ∈ L :=
    ERealConvex.mem_shiftedLowerLiftedEpigraph_of_mem_domain
      (n := n) (g := g) α hg hx
  have hImageLeExact :
      imageUnderLinearMap A0 F y0 ≤ F zExact := by
    have hzExactMem :
        F zExact ∈ {z : EReal | ∃ x' : Fin (n + 2) → ℝ, A0 x' = y0 ∧ z = F x'} := by
      refine ⟨zExact, ?_, rfl⟩
      ext i
      exact Fin.elim0 i
    simpa [imageUnderLinearMap] using sInf_le hzExactMem
  have hPackedLeExactE :
      (((-x0 ⬝ᵥ b + t * (-μ0) - c : ℝ) : EReal)) ≤
        (((-x ⬝ᵥ b + t * (-(α + (g x).toReal)) - c : ℝ) : EReal)) := by
    have hzMinPacked :
        prodLinearEquiv_append_coord (n := n + 1)
          (prodLinearEquiv_append_coord (n := n) (-x0, -μ0), (-1 : ℝ)) ∈ L := by
      exact ⟨x0, μ0, hμ0, rfl⟩
    have hphiMinEq :
        φ (prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (-x0, -μ0), (-1 : ℝ))) =
          (((-x0 ⬝ᵥ b + t * (-μ0) - c : ℝ) : EReal)) := by
      dsimp [φ]
      rw [hdotPacked (-1 : ℝ) (-x0) (-μ0)]
      change (((-x0 : Fin n → ℝ) ⬝ᵥ b + (-μ0) * t + (-1 : ℝ) * c : ℝ) : EReal) =
          (((-x0 ⬝ᵥ b + t * (-μ0) - c : ℝ) : EReal))
      congr 1
      ring
    have hphiExactEq :
        φ zExact = (((-x ⬝ᵥ b + t * (-(α + (g x).toReal)) - c : ℝ) : EReal)) := by
      dsimp [zExact, φ]
      rw [hdotPacked (-1 : ℝ) (-x) (-(α + (g x).toReal))]
      change (((-x : Fin n → ℝ) ⬝ᵥ b + (-(α + (g x).toReal)) * t + (-1 : ℝ) * c : ℝ) : EReal) =
          (((-x ⬝ᵥ b + t * (-(α + (g x).toReal)) - c : ℝ) : EReal))
      congr 1
      ring
    have hMinLeExact : F
          (prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (-x0, -μ0), (-1 : ℝ))) ≤
        F zExact := by
      simpa [hzMinEq] using hImageLeExact
    have hFMinEq :
        F (prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (-x0, -μ0), (-1 : ℝ))) =
          (((-x0 ⬝ᵥ b + t * (-μ0) - c : ℝ) : EReal)) := by
      rw [show F
          (prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (-x0, -μ0), (-1 : ℝ))) =
          φ
            (prodLinearEquiv_append_coord (n := n + 1)
              (prodLinearEquiv_append_coord (n := n) (-x0, -μ0), (-1 : ℝ))) by
            simp [F, hzMinPacked]]
      exact hphiMinEq
    have hFExactEq :
        F zExact = (((-x ⬝ᵥ b + t * (-(α + (g x).toReal)) - c : ℝ) : EReal)) := by
      rw [show F zExact = φ zExact by simp [F, hzExact]]
      exact hphiExactEq
    rw [hFMinEq, hFExactEq] at hMinLeExact
    exact hMinLeExact
  have hPackedLeExact :
      -x0 ⬝ᵥ b + t * (-μ0) - c ≤
        -x ⬝ᵥ b + t * (-(α + (g x).toReal)) - c := by
    exact_mod_cast hPackedLeExactE
  have hExact0LePacked0 :
      -x0 ⬝ᵥ b + t * (-(α + (g x0).toReal)) - c ≤
        -x0 ⬝ᵥ b + t * (-μ0) - c := by
    have hneg0 : -μ0 ≤ -(α + (g x0).toReal) := by
      linarith
    have htMul0 :
        t * (-(α + (g x0).toReal)) ≤ t * (-μ0) := by
      exact mul_le_mul_of_nonpos_left hneg0 (le_of_lt ht)
    linarith
  exact le_trans hExact0LePacked0 hPackedLeExact

/-- A minimizer of the packed lower boundary with negative height coefficient determines
an explicit affine minorant of `α + g` on the effective domain, with equality at the minimizer. -/
lemma lowerBoundary_minimizer_affineMinorant
    {n : ℕ} {g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    {c : ℝ} {b : Fin n → ℝ} {t : ℝ}
    (ht : t < 0)
    {xContact : Fin n → ℝ}
    (hxContact : xContact ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g)
    (hMinimal :
      ∀ {x : Fin n → ℝ}, x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g →
        -xContact ⬝ᵥ b + t * (-(α + (g xContact).toReal)) - c ≤
          -x ⬝ᵥ b + t * (-(α + (g x).toReal)) - c) :
    let gxContact : ℝ := (g xContact).toReal
    let m : ℝ := -xContact ⬝ᵥ b + t * (-(α + gxContact)) - c
    let hAff : AffineMap ℝ (Fin n → ℝ) ℝ :=
      (((-1 / t : ℝ) • dotProductLinear n b).toAffineMap) -
        AffineMap.const ℝ (Fin n → ℝ) ((m + c) / t)
    (∀ x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g,
      (hAff x : EReal) ≤ (α : EReal) + g x) ∧
      ((hAff xContact : EReal) = (α : EReal) + g xContact) := by
  have hgxContact_ne_top : g xContact ≠ (⊤ : EReal) :=
    mem_effectiveDomain_imp_ne_top
      (S := (Set.univ : Set (Fin n → ℝ))) (f := g) hxContact
  have hgxContact_ne_bot : g xContact ≠ (⊥ : EReal) := hg.2.2 xContact (by simp)
  let gxContact : ℝ := (g xContact).toReal
  let m : ℝ := -xContact ⬝ᵥ b + t * (-(α + gxContact)) - c
  let hAff : AffineMap ℝ (Fin n → ℝ) ℝ :=
    (((-1 / t : ℝ) • dotProductLinear n b).toAffineMap) -
      AffineMap.const ℝ (Fin n → ℝ) ((m + c) / t)
  have hAff_repr :
      ∀ x : Fin n → ℝ, hAff x = (-m - c - x ⬝ᵥ b) / t := by
    intro x
    simp [hAff, dotProductLinear, div_eq_mul_inv, sub_eq_add_neg]
    ring
  change
    (∀ x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g,
      (hAff x : EReal) ≤ (α : EReal) + g x) ∧
      ((hAff xContact : EReal) = (α : EReal) + g xContact)
  refine ⟨?_, ?_⟩
  · intro x hxG
    -- Normalize the lower packed inequality by the touched contact level `m`.
    have hgx_ne_top : g x ≠ (⊤ : EReal) :=
      mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := g) hxG
    have hgx_ne_bot : g x ≠ (⊥ : EReal) := hg.2.2 x (by simp)
    let gx : ℝ := (g x).toReal
    let s : ℝ := α + gx
    have hgx_eq : g x = (gx : EReal) := by
      simpa [gx] using (EReal.coe_toReal (x := g x) hgx_ne_top hgx_ne_bot).symm
    have hs_eq : (α : EReal) + g x = (s : EReal) := by
      simp [s, hgx_eq, EReal.coe_add]
    have hMinimalSlice : m ≤ -x ⬝ᵥ b + t * (-s) - c := by
      simpa [m, gxContact, gx, s] using hMinimal (x := x) hxG
    have hNumerator : t * s ≤ -m - c - x ⬝ᵥ b := by
      have hStep0 :
          x ⬝ᵥ b + c + m ≤ x ⬝ᵥ b + c + (-x ⬝ᵥ b - t * s - c) :=
        by
          have hStep0' := add_le_add_right hMinimalSlice (x ⬝ᵥ b + c)
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hStep0'
      have hStep' : m + x ⬝ᵥ b + c ≤ -(t * s) := by
        calc
          m + x ⬝ᵥ b + c = x ⬝ᵥ b + c + m := by ring
          _ ≤ x ⬝ᵥ b + c + (-x ⬝ᵥ b - t * s - c) := hStep0
          _ = x ⬝ᵥ b + (-x ⬝ᵥ b) - t * s := by ring
          _ = 0 - t * s := by simp
          _ = -(t * s) := by ring
      have hNeg : t * s ≤ -(m + x ⬝ᵥ b + c) := by
        simpa [neg_mul, mul_comm] using neg_le_neg hStep'
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hNeg
    have hReal : hAff x ≤ s := by
      rw [hAff_repr x]
      exact (div_le_iff_of_neg ht).2 (by simpa [mul_comm] using hNumerator)
    have hCoe : (hAff x : EReal) ≤ (s : EReal) := by
      exact_mod_cast hReal
    calc
      (hAff x : EReal) ≤ (s : EReal) := hCoe
      _ = (α : EReal) + g x := hs_eq.symm
  · -- Evaluate the affine map at the contact point to recover the touched lower boundary.
    have hgxContact_eq : g xContact = (gxContact : EReal) := by
      simpa [gxContact] using
        (EReal.coe_toReal (x := g xContact) hgxContact_ne_top hgxContact_ne_bot).symm
    have hNumerator :
        -m - c - xContact ⬝ᵥ b = t * (α + gxContact) := by
      let d : ℝ := xContact ⬝ᵥ b
      dsimp [m, d]
      have hExpand :
          -(-xContact ⬝ᵥ b + t * (-(α + gxContact)) - c) - c - xContact ⬝ᵥ b =
            -(-xContact ⬝ᵥ b) - (t * (-(α + gxContact))) - xContact ⬝ᵥ b := by
        ring
      rw [hExpand]
      have hCancel : -(-xContact ⬝ᵥ b) - xContact ⬝ᵥ b = 0 := by simp
      nlinarith
    have ht_ne : t ≠ 0 := ne_of_lt ht
    have hRealTouch : hAff xContact = α + gxContact := by
      rw [hAff_repr xContact, hNumerator]
      field_simp [ht_ne]
    have hTouchE : (hAff xContact : EReal) = ((α + gxContact : ℝ) : EReal) := by
      exact_mod_cast hRealTouch
    calc
      (hAff xContact : EReal) = ((α + gxContact : ℝ) : EReal) := hTouchE
      _ = (α : EReal) + (gxContact : EReal) := by simp [EReal.coe_add]
      _ = (α : EReal) + g xContact := by rw [hgxContact_eq]

/-- An upper packed epigraph bound with negative height coefficient gives a global
affine minorant of `f` at a contact level `m` satisfying `m + β ≤ 0`. -/
lemma affineMinorant_of_upperLiftedBound
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    {β c m : ℝ} {b : Fin n → ℝ} {t : ℝ}
    (ht : t < 0)
    (hLevel : m + β ≤ 0)
    (hUpper :
      ∀ {x : Fin n → ℝ} {μ : ℝ}, f x ≤ (μ : EReal) →
        x ⬝ᵥ b + t * μ + c ≤ β)
    (hAff : AffineMap ℝ (Fin n → ℝ) ℝ)
    (hAff_repr : ∀ x : Fin n → ℝ, hAff x = (-m - c - x ⬝ᵥ b) / t) :
    ∀ x : Fin n → ℝ, (hAff x : EReal) ≤ f x := by
  intro x
  -- Evaluate `f` at a finite upper epigraph point when possible; the `⊤` case is immediate.
  by_cases hfx_top : f x = (⊤ : EReal)
  · simpa [hfx_top]
  · have hfx_ne_bot : f x ≠ (⊥ : EReal) := hf.2.2 x (by simp)
    let μ : ℝ := (f x).toReal
    have hμ_eq : f x = (μ : EReal) := by
      simpa [μ] using (EReal.coe_toReal (x := f x) hfx_top hfx_ne_bot).symm
    have hUpperSlice : x ⬝ᵥ b + t * μ + c ≤ β := by
      exact hUpper (x := x) (μ := μ) (by simpa [hμ_eq])
    have hUpperNumerator : μ * t ≤ β - c - x ⬝ᵥ b := by
      nlinarith [hUpperSlice]
    have hUpperReal : (β - c - x ⬝ᵥ b) / t ≤ μ := by
      exact (div_le_iff_of_neg ht).2 hUpperNumerator
    have hCompareReal : hAff x ≤ (β - c - x ⬝ᵥ b) / t := by
      rw [hAff_repr x]
      exact (div_le_div_right_of_neg ht).2 (by linarith)
    have hReal : hAff x ≤ μ := le_trans hCompareReal hUpperReal
    have hCoe : (hAff x : EReal) ≤ (μ : EReal) := by
      exact_mod_cast hReal
    calc
      (hAff x : EReal) ≤ (μ : EReal) := hCoe
      _ = f x := hμ_eq.symm

/-- The packed separator bounds and the gap bound `α ≤ f - g` on the common effective
domain imply a nonpositive upper packed value there when the height coefficient is nonpositive. -/
lemma upperLiftedValue_nonpos_of_commonDomain
    {n : ℕ} {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    {β c : ℝ} {b : Fin n → ℝ} {t : ℝ}
    (htNonpos : t ≤ 0)
    (hUpper :
      ∀ {x : Fin n → ℝ} {μ : ℝ}, f x ≤ (μ : EReal) →
        x ⬝ᵥ b + t * μ + c ≤ β)
    (hLower :
      ∀ {x : Fin n → ℝ}, x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g →
        β ≤ -x ⬝ᵥ b + t * (-(α + (g x).toReal)) - c)
    (hPointwiseOnCommon :
      ∀ x : Fin n → ℝ,
        x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f ∩
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) g →
          (α : EReal) ≤ f x - g x)
    {x : Fin n → ℝ}
    (hxF : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)
    (hxG : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g) :
    x ⬝ᵥ b + t * (f x).toReal + c ≤ 0 := by
  have hfx_ne_top : f x ≠ (⊤ : EReal) :=
    mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := f) hxF
  have hfx_ne_bot : f x ≠ (⊥ : EReal) := hf.2.2 x (by simp)
  have hgx_ne_top : g x ≠ (⊤ : EReal) :=
    mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := g) hxG
  have hgx_ne_bot : g x ≠ (⊥ : EReal) := hg.2.2 x (by simp)
  let fx : ℝ := (f x).toReal
  let gx : ℝ := (g x).toReal
  have hfx_eq : f x = (fx : EReal) := by
    simpa [fx] using (EReal.coe_toReal (x := f x) hfx_ne_top hfx_ne_bot).symm
  have hgx_eq : g x = (gx : EReal) := by
    simpa [gx] using (EReal.coe_toReal (x := g x) hgx_ne_top hgx_ne_bot).symm
  have hShifted :
      ((α + gx : ℝ) : EReal) ≤ (fx : EReal) := by
    -- Rewrite the common-domain lower bound into the exact finite real slice used by the
    -- packed separator at this witness.
    have hPointwiseShifted :
        (α : EReal) + g x ≤ f x :=
      ERealConvex.shift_add_le_of_le_sub_on_commonDomain
        (n := n) (f := f) (g := g) α hg hPointwiseOnCommon hxG
    rw [hfx_eq, hgx_eq] at hPointwiseShifted
    simpa [EReal.coe_add] using hPointwiseShifted
  have hShiftedReal : α + gx ≤ fx := by
    exact_mod_cast hShifted
  have hGapNonneg : 0 ≤ fx - (α + gx) := by
    linarith
  have hUpperAtWitness : x ⬝ᵥ b + t * fx + c ≤ β := by
    exact hUpper (x := x) (μ := fx) (by simpa [hfx_eq])
  have hLowerAtWitness : β ≤ -x ⬝ᵥ b + t * (-(α + gx)) - c := by
    simpa [gx] using hLower (x := x) hxG
  have hGapTermNonpos :
      t * (fx - (α + gx)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg htNonpos hGapNonneg
  have hUpperLeLower :
      x ⬝ᵥ b + t * fx + c ≤ -x ⬝ᵥ b + t * (-(α + gx)) - c := by
    exact le_trans hUpperAtWitness hLowerAtWitness
  have hSumNonpos :
      (x ⬝ᵥ b + t * fx + c) + (-x ⬝ᵥ b + t * (-(α + gx)) - c) ≤ 0 := by
    have hCancel : x ⬝ᵥ b + -x ⬝ᵥ b = 0 := by
      simpa using add_right_neg (x ⬝ᵥ b)
    have hEq :
        (x ⬝ᵥ b + t * fx + c) + (-x ⬝ᵥ b + t * (-(α + gx)) - c) =
          t * (fx - (α + gx)) := by
      calc
        (x ⬝ᵥ b + t * fx + c) + (-x ⬝ᵥ b + t * (-(α + gx)) - c)
            = (x ⬝ᵥ b + -x ⬝ᵥ b) + (t * fx + t * (-(α + gx))) := by ring
        _ = t * fx + t * (-(α + gx)) := by rw [hCancel, zero_add]
        _ = t * (fx - (α + gx)) := by ring
    rw [hEq]
    exact hGapTermNonpos
  -- The common-domain witness lies below its matching lower packed value, so the sum estimate
  -- forces the upper packed value itself to be nonpositive.
  linarith

/-- An upper epigraph bound with zero height coefficient projects to
`x ⬝ᵥ b + c ≤ β` on the effective domain of `f`. -/
lemma horizontalUpperBound_on_domain {n : ℕ}
    {f : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    {β c : ℝ} {b : Fin n → ℝ}
    (hUpper :
      ∀ {x : Fin n → ℝ} {μ : ℝ}, f x ≤ (μ : EReal) →
        x ⬝ᵥ b + (0 : ℝ) * μ + c ≤ β)
    {x : Fin n → ℝ}
    (hxF : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) :
    x ⬝ᵥ b + c ≤ β := by
  have hfx_ne_top : f x ≠ (⊤ : EReal) :=
    mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := f) hxF
  have hfx_ne_bot : f x ≠ (⊥ : EReal) := hf.2.2 x (by simp)
  let μ : ℝ := (f x).toReal
  have hμ_eq : f x = (μ : EReal) := by
    simpa [μ] using (EReal.coe_toReal (x := f x) hfx_ne_top hfx_ne_bot).symm
  have hUpperAtX : x ⬝ᵥ b + (0 : ℝ) * μ + c ≤ β :=
    hUpper (x := x) (μ := μ) (by simpa [hμ_eq])
  -- Remove the degenerate vertical term `0 * μ`.
  simpa using hUpperAtX

/-- A reflected lower-boundary bound with zero height coefficient projects to
`β ≤ -x ⬝ᵥ b - c` on the effective domain of `g`. -/
lemma horizontalLowerBound_on_domain {n : ℕ}
    {g : (Fin n → ℝ) → EReal} (α : ℝ)
    {β c : ℝ} {b : Fin n → ℝ}
    (hLower :
      ∀ {x : Fin n → ℝ}, x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g →
        β ≤ -x ⬝ᵥ b + (0 : ℝ) * (-(α + (g x).toReal)) - c)
    {x : Fin n → ℝ}
    (hxG : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g) :
    β ≤ -x ⬝ᵥ b - c := by
  -- Drop the zero-slope term from the raw lower separator inequality.
  simpa [sub_eq_add_neg] using hLower (x := x) hxG

/-- If an upper lifted epigraph satisfies a horizontal bound and is not contained in
its boundary level set, some effective-domain point satisfies the bound strictly. -/
lemma exists_horizontalUpperBound_strict {n : ℕ}
    {f : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    {β c : ℝ} {b : Fin n → ℝ}
    (hUpper :
      ∀ {x : Fin n → ℝ} {μ : ℝ}, f x ≤ (μ : EReal) →
        x ⬝ᵥ b + (0 : ℝ) * μ + c ≤ β)
    (hUpperNotSubset :
      ¬ ERealConvex.upperLiftedEpigraph f ⊆
          {z : Fin (n + 2) → ℝ |
            z ⬝ᵥ
                prodLinearEquiv_append_coord (n := n + 1)
                  (prodLinearEquiv_append_coord (n := n) (b, (0 : ℝ)), c) =
              β}) :
    ∃ xF : Fin n → ℝ,
      xF ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f ∧
        xF ⬝ᵥ b + c < β := by
  have hExists :
      ∃ z : Fin (n + 2) → ℝ,
        z ∈ ERealConvex.upperLiftedEpigraph f ∧
          z ∉
            {z : Fin (n + 2) → ℝ |
              z ⬝ᵥ
                  prodLinearEquiv_append_coord (n := n + 1)
                    (prodLinearEquiv_append_coord (n := n) (b, (0 : ℝ)), c) =
                β} := by
    by_contra hNoWitness
    apply hUpperNotSubset
    intro z hzUpper
    by_contra hzNotOnLevel
    exact hNoWitness ⟨z, hzUpper, hzNotOnLevel⟩
  rcases hExists with ⟨z, hzUpper, hzNotOnLevel⟩
  rcases hzUpper with ⟨xF, μF, hμF, rfl⟩
  have hfx_ne_top : f xF ≠ (⊤ : EReal) := by
    intro hTop
    have : (⊤ : EReal) ≤ (μF : EReal) := by
      simpa [hTop] using hμF
    exact (not_top_le_coe μF) this
  have hxF : xF ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f := by
    rw [effectiveDomain_eq]
    exact ⟨by simp, (lt_top_iff_ne_top).2 hfx_ne_top⟩
  have hLe : xF ⬝ᵥ b + c ≤ β :=
    horizontalUpperBound_on_domain
      (n := n) (f := f) hf hUpper hxF
  have hDot :
      prodLinearEquiv_append_coord (n := n + 1)
          (prodLinearEquiv_append_coord (n := n) (xF, μF), (1 : ℝ)) ⬝ᵥ
            prodLinearEquiv_append_coord (n := n + 1)
              (prodLinearEquiv_append_coord (n := n) (b, (0 : ℝ)), c) =
        xF ⬝ᵥ b + c := by
    calc
      prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (xF, μF), (1 : ℝ)) ⬝ᵥ
          prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (b, (0 : ℝ)), c)
          =
        (prodLinearEquiv_append_coord (n := n) (xF, μF)) ⬝ᵥ
            (prodLinearEquiv_append_coord (n := n) (b, (0 : ℝ))) +
          (1 : ℝ) * c := by
            simpa using
              dotProduct_prodLinearEquiv_append_coord
                (n := n + 1)
                (p := (prodLinearEquiv_append_coord (n := n) (xF, μF), (1 : ℝ)))
                (q := (prodLinearEquiv_append_coord (n := n) (b, (0 : ℝ)), c))
      _ = xF ⬝ᵥ b + μF * (0 : ℝ) + (1 : ℝ) * c := by
            congr 1
            simpa using
              dotProduct_prodLinearEquiv_append_coord
                (n := n) (p := (xF, μF)) (q := (b, (0 : ℝ)))
      _ = xF ⬝ᵥ b + c := by ring
  have hNe : xF ⬝ᵥ b + c ≠ β := by
    intro hEq
    apply hzNotOnLevel
    simpa [hDot, hEq]
  -- The upper epigraph witness already satisfies the non-strict inequality, so missing the level
  -- set means the projected value is strictly smaller than `β`.
  refine ⟨xF, hxF, lt_of_le_of_ne hLe hNe⟩

/-- A horizontal separator whose upper lifted epigraph is not contained in the
boundary level set gives both projected domain bounds and a strict upper witness. -/
lemma exists_horizontalSupport_on_domains {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    {β c : ℝ} {b : Fin n → ℝ}
    (hUpper :
      ∀ {x : Fin n → ℝ} {μ : ℝ}, f x ≤ (μ : EReal) →
        x ⬝ᵥ b + (0 : ℝ) * μ + c ≤ β)
    (hLower :
      ∀ {x : Fin n → ℝ}, x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g →
        β ≤ -x ⬝ᵥ b + (0 : ℝ) * (-(α + (g x).toReal)) - c)
    (hUpperNotSubset :
      ¬ ERealConvex.upperLiftedEpigraph f ⊆
          {z : Fin (n + 2) → ℝ |
            z ⬝ᵥ
                prodLinearEquiv_append_coord (n := n + 1)
                  (prodLinearEquiv_append_coord (n := n) (b, (0 : ℝ)), c) =
              β}) :
    ∃ xF : Fin n → ℝ,
      xF ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f ∧
        xF ⬝ᵥ b + c < β ∧
          (∀ x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f,
            x ⬝ᵥ b + c ≤ β) ∧
            (∀ x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g,
              β ≤ -x ⬝ᵥ b - c) := by
  rcases
      exists_horizontalUpperBound_strict
        (n := n) (f := f) hf hUpper hUpperNotSubset with
    ⟨xF, hxF, hxFStrict⟩
  refine ⟨xF, hxF, hxFStrict, ?_, ?_⟩
  · intro x hxDomF
    -- This is exactly the projected upper half-space control on `dom f`.
    exact
      horizontalUpperBound_on_domain
        (n := n) (f := f) hf hUpper hxDomF
  · intro x hxDomG
    -- The lower packed inequality collapses to the projected lower half-space when `t = 0`.
    exact
      horizontalLowerBound_on_domain
        (n := n) (g := g) α hLower hxDomG

/-- When the relative interior of the effective domain of `f` meets the effective
domain of `g`, both projected horizontal bounds hold at a point of that intersection. -/
lemma exists_horizontalBounds_at_commonRiPoint {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hri :
      Set.Nonempty
        (euclideanRelativeInterior_fin n (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) ∩
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) g))
    {β c : ℝ} {b : Fin n → ℝ}
    (hUpper :
      ∀ {x : Fin n → ℝ} {μ : ℝ}, f x ≤ (μ : EReal) →
        x ⬝ᵥ b + (0 : ℝ) * μ + c ≤ β)
    (hLower :
      ∀ {x : Fin n → ℝ}, x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g →
        β ≤ -x ⬝ᵥ b + (0 : ℝ) * (-(α + (g x).toReal)) - c) :
    ∃ x0 : Fin n → ℝ,
      x0 ∈ euclideanRelativeInterior_fin n (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) ∧
        x0 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g ∧
          x0 ⬝ᵥ b + c ≤ β ∧
            β ≤ -x0 ⬝ᵥ b - c := by
  rcases hri with ⟨x0, hx0riF, hx0G⟩
  have hx0F : x0 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f := by
    -- Relative-interior membership on `dom f` immediately gives ordinary domain membership.
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior] at hx0riF
    exact intrinsicInterior_subset hx0riF
  have hx0Upper : x0 ⬝ᵥ b + c ≤ β :=
    horizontalUpperBound_on_domain
      (n := n) (f := f) hf hUpper hx0F
  have hx0Lower : β ≤ -x0 ⬝ᵥ b - c :=
    horizontalLowerBound_on_domain
      (n := n) (g := g) α hLower hx0G
  -- Package the common witness together with both projected inequalities for later geometric use.
  exact ⟨x0, hx0riF, hx0G, hx0Upper, hx0Lower⟩

end ERealConvex
