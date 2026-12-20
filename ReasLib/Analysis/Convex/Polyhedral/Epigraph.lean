/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.Analysis.Convex.Polyhedral.Function
public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Data.EReal.Function
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Blocks
import ReasLib.Analysis.Convex.Polyhedral.FiniteGeneration
public import ReasLib.Analysis.Convex.ProperFunctionOn
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Blocks.DotProduct
import Mathlib.Tactic.Linarith

/-!
# Polyhedral epigraphs in coordinate space

An extended-real function with a polyhedral real epigraph is convex and lower
semicontinuous, and it is closed if it is proper. Fixing the height in a
halfspace presentation of the epigraph gives a polyhedral presentation of
each real sublevel set.

The module also gives a properness criterion in terms of the effective
domain and exclusion of minus infinity. A real affine functional has an
epigraph given by a single closed halfspace.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 19 and 31.
-/

public section

/-- A function with a polyhedral real epigraph in the standard appended coordinates
is lower semicontinuous. No properness hypothesis is needed. -/
theorem lowerSemicontinuous_of_polyhedral_epigraph {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (h : IsPolyhedralConvexSet (n + 1)
      (prodLinearEquiv_append_coord n '' epigraph Set.univ f)) :
    LowerSemicontinuous f := by
  have hc : IsClosed (prodLinearEquiv_append_coord n '' epigraph Set.univ f) := by
    obtain ⟨ι, _, b, β, heq⟩ := h
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le (continuous_id.dotProduct continuous_const)
      continuous_const
  let e := (prodLinearEquiv_append_coord n).toAffineEquiv.toHomeomorphOfFiniteDimensional
  have hepi : IsClosed (epigraph Set.univ f) :=
    (e.isClosed_image (s := epigraph Set.univ f)).mp hc
  rw [epigraph_univ_eq_realEpigraph] at hepi
  exact (lowerSemicontinuous_iff_isClosed_real_epigraph f).mpr hepi

/-- A function is convex if its real epigraph in appended coordinates is polyhedral. -/
theorem convexFunctionOn_of_polyhedral_epigraph {n : ℕ} {g : (Fin n → ℝ) → EReal}
    (hpoly : IsPolyhedralConvexSet (n + 1)
      (prodLinearEquiv_append_coord n '' epigraph Set.univ g)) :
    ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g := by
  let e := prodLinearEquiv_append_coord n
  have hconv : Convex ℝ (e ⁻¹' (e '' epigraph Set.univ g)) :=
    hpoly.convex.linear_preimage e.toLinearMap
  rw [Set.preimage_image_eq _ e.injective] at hconv
  exact hconv

/-- A function with a polyhedral real epigraph in appended coordinates is polyhedral convex. -/
theorem IsPolyhedralConvexFunction.of_polyhedral_epigraph {n : ℕ} {g : (Fin n → ℝ) → EReal}
    (hpoly : IsPolyhedralConvexSet (n + 1)
      (prodLinearEquiv_append_coord n '' epigraph Set.univ g)) :
    IsPolyhedralConvexFunction n g :=
  ⟨convexFunctionOn_of_polyhedral_epigraph hpoly, hpoly⟩

/-- A proper polyhedral convex function is closed. -/
theorem IsPolyhedralConvexFunction.closed_of_proper {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hpoly : IsPolyhedralConvexFunction n f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    ERealFunction.ClosedConvexFunction f :=
  (properConvexFunction_closed_iff_lowerSemicontinuous hproper).2
    (lowerSemicontinuous_of_polyhedral_epigraph f hpoly.2)

open scoped Matrix BigOperators

/-- Every real sublevel of a polyhedral convex function is polyhedral. -/
theorem IsPolyhedralConvexFunction.realSublevelSet {n : ℕ} {g : (Fin n → ℝ) → EReal}
    (hg : IsPolyhedralConvexFunction n g) (r : ℝ) :
    IsPolyhedralConvexSet n (_root_.realSublevelSet g r) := by
  let e := prodLinearEquiv_append_coord n
  obtain ⟨m, b, β, heq⟩ := (isPolyhedralConvexSet_iff_exists_finite_halfspaces _ _).1 hg.2
  refine (isPolyhedralConvexSet_iff_exists_finite_halfspaces n _).2
    ⟨m, fun i j => b i j.castSucc, fun i => β i - r * b i (Fin.last n), ?_⟩
  ext x
  have hx : x ∈ _root_.realSublevelSet g r ↔ e (x, r) ∈ e '' epigraph Set.univ g := by
    rw [epigraph_univ_eq_realEpigraph]
    constructor
    · exact fun h => ⟨(x, r), h, rfl⟩
    · rintro ⟨z, hz, he⟩
      have hzr : z = (x, r) := e.injective he
      subst z
      exact hz
  change (e : _ → _) '' epigraph Set.univ g = _ at heq
  rw [hx, heq]
  simp only [Set.mem_iInter, Set.mem_setOf_eq]
  apply forall_congr'
  intro i
  have hd : e (x, r) ⬝ᵥ b i = x ⬝ᵥ (fun j => b i j.castSucc) + r * b i (Fin.last n) := by
    unfold dotProduct
    rw [Fin.sum_univ_castSucc]
    simp only [← helperForTheorem_19_2_prodLinearEquivAppendCoord_castSucc,
      ← helperForTheorem_19_2_prodLinearEquivAppendCoord_last, e]
  change e (x, r) ⬝ᵥ b i ≤ β i ↔ _
  rw [hd, ← le_sub_iff_add_le]

/-- A polyhedral convex function with nonempty effective domain is proper if it never takes
the value `⊥`. -/
lemma IsPolyhedralConvexFunction.proper_of_nonempty_domain {n : ℕ}
    (g : (Fin n → ℝ) → EReal)
    (hg_poly : IsPolyhedralConvexFunction n g)
    (hg_ne_bot : ∀ x, g x ≠ (⊥ : EReal))
    (hdom : Set.Nonempty (effectiveDomain (Set.univ : Set (Fin n → ℝ)) g)) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g := by
  -- Keep the convex part from the polyhedral definition and read properness from the domain.
  refine ⟨hg_poly.1, ?_, ?_⟩
  · -- A nonempty effective domain is equivalent to a nonempty epigraph.
    exact (nonempty_epigraph_iff_nonempty_effectiveDomain
      (Set.univ : Set (Fin n → ℝ)) g).2 hdom
  · -- The extra side condition rules out `-∞` everywhere on `ℝ^n`.
    intro x _hx
    exact hg_ne_bot x

/-- A real affine functional coerced to `EReal` is polyhedral convex: its packed epigraph
is the closed half-space with appended normal `(a, -1)` and threshold `δ`. -/
lemma isPolyhedralConvexFunction_dotProduct_sub_const {m : ℕ}
    (a : Fin m → ℝ) (δ : ℝ) :
    IsPolyhedralConvexFunction m
      (fun z : Fin m → ℝ => ((z ⬝ᵥ a - δ : ℝ) : EReal)) := by
  apply IsPolyhedralConvexFunction.of_polyhedral_epigraph
  let e := prodLinearEquiv_append_coord m
  refine (isPolyhedralConvexSet_iff_exists_finite_halfspaces (m + 1) _).2
    ⟨1, fun _ => e (a, -1), fun _ => δ, ?_⟩
  ext z
  obtain ⟨⟨x, μ⟩, rfl⟩ := e.surjective z
  constructor
  · rintro ⟨p, hp, he⟩
    have hp' : p = (x, μ) := e.injective he
    subst p
    have h : x ⬝ᵥ a - δ ≤ μ := EReal.coe_le_coe_iff.mp (mem_epigraph_univ_iff.mp hp)
    refine Set.mem_iInter.mpr fun _ => ?_
    change e (x, μ) ⬝ᵥ e (a, -1) ≤ δ
    rw [dotProduct_prodLinearEquiv_append_coord]
    linarith
  · intro hz
    have h : e (x, μ) ⬝ᵥ e (a, -1) ≤ δ :=
      Set.mem_iInter.mp hz (0 : Fin 1)
    rw [dotProduct_prodLinearEquiv_append_coord] at h
    exact ⟨(x, μ), mem_epigraph_univ_iff.mpr (EReal.coe_le_coe_iff.mpr (by linarith)), rfl⟩
