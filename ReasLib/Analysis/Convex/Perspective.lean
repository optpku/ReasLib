/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

module

public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Data.EReal.Inv
public import ReasLib.Data.EReal.Function
public import ReasLib.Data.EReal.Operations
public import Mathlib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.ConicEpigraph
public import ReasLib.Analysis.Convex.Homogeneity
public import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Set
open scoped Pointwise

universe u

namespace ERealFunction

/-- The adjoint of `φ : ℝ → ]-∞,+∞]` takes values in `]-∞,+∞]`.
At `ξ > 0` it equals `ξ φ(1 / ξ)`, and at `ξ ≤ 0` it equals `+∞`. -/
noncomputable def adjoint (φ : ℝ → Set.Ioi (⊥ : EReal)) : ℝ → Set.Ioi (⊥ : EReal) :=
  fun ξ ↦
    if hξ : 0 < ξ then
      ⟨(ξ : EReal) * (φ (1 / ξ) : EReal), adjoint_mul_mem_Ioi_bot ξ hξ (φ (1 / ξ))⟩
    else
      ⟨(⊤ : EReal), Set.mem_Ioi.2 bot_lt_top⟩

/-- The positive branch of the adjoint definition evaluates to `ξ φ(1 / ξ)`. -/
-- Proof sketch: unfold `adjoint` and simplify the defining `if` using the hypothesis `0 < ξ`.
@[simp] theorem adjoint_apply_of_pos (φ : ℝ → Set.Ioi (⊥ : EReal)) {ξ : ℝ} (hξ : 0 < ξ) :
    (adjoint φ ξ : EReal) = (ξ : EReal) * (φ (1 / ξ) : EReal) := by
  -- Select the positive branch in the defining case split of `adjoint`.
  simp [adjoint, hξ]

/-- The nonpositive branch of the adjoint definition evaluates to `+∞`. -/
-- Proof sketch: unfold `adjoint` and simplify the defining `if` using `¬ 0 < ξ`, obtained from
-- the assumption `ξ ≤ 0`.
@[simp] theorem adjoint_apply_of_nonpos (φ : ℝ → Set.Ioi (⊥ : EReal)) {ξ : ℝ} (hξ : ξ ≤ 0) :
    (adjoint φ ξ : EReal) = ⊤ := by
  -- Select the nonpositive branch in the defining case split of `adjoint`.
  simp [adjoint, not_lt.mpr hξ]

variable {H : Type u}

section

variable [AddCommGroup H] [Module ℝ H]

/-- The perspective of an extended-real-valued function on a real vector space has value
`(ξ : EReal) * φ (ξ⁻¹ • x)` at `(ξ, x)` for `0 < ξ` and `+∞` for `ξ ≤ 0`. -/
noncomputable def perspective (φ : H → EReal) : ℝ × H → EReal :=
  fun p ↦ if 0 < p.1 then (p.1 : EReal) * φ (p.1⁻¹ • p.2) else ⊤

-- Proof sketch: unfold `perspective` and simplify the `if` expression using the positivity
-- hypothesis on the first coordinate.
/-- At a positive first coordinate, the perspective equals `(ξ : EReal) * φ (ξ⁻¹ • x)`. -/
theorem perspective_apply_of_pos (φ : H → EReal) {ξ : ℝ} {x : H} (hξ : 0 < ξ) :
    perspective φ (ξ, x) = (ξ : EReal) * φ (ξ⁻¹ • x) := by
  -- Unfold the definition and select the positive branch of the conditional.
  simp [perspective, hξ]

-- Proof sketch: unfold `perspective` and simplify the `if` expression using the nonpositivity
-- hypothesis on the first coordinate.
/-- At a nonpositive first coordinate, the perspective is `+∞`. -/
theorem perspective_apply_of_nonpos (φ : H → EReal) {ξ : ℝ} {x : H} (hξ : ξ ≤ 0) :
    perspective φ (ξ, x) = ⊤ := by
  -- Unfold the definition and select the nonpositive branch of the conditional.
  simp [perspective, not_lt_of_ge hξ]

end

-- Proof sketch: split on the sign of `ξ`. For `ξ > 0`, use `ξ⁻¹ • (1 : ℝ) = 1 / ξ`.
-- For `ξ ≤ 0`, both sides reduce to `⊤`.
/-- The adjoint is the perspective transform specialized to the second coordinate `1`. -/
theorem adjoint_eq_perspective_one (φ : ℝ → Set.Ioi (⊥ : EReal)) (ξ : ℝ) :
    (adjoint φ ξ : EReal) = perspective (fun x : ℝ ↦ (φ x : EReal)) (ξ, (1 : ℝ)) := by
  by_cases hξ : 0 < ξ
  · rw [adjoint_apply_of_pos φ hξ, perspective_apply_of_pos _ hξ]
    simp [one_div, smul_eq_mul]
  · have hξ_nonpos : ξ ≤ 0 := le_of_not_gt hξ
    rw [adjoint_apply_of_nonpos φ hξ_nonpos, perspective_apply_of_nonpos _ hξ_nonpos]

/-- The unit epigraph slice is the set of triples `((1, x), η)` with `η : ℝ` and
`(x, η) ∈ realEpigraph φ`. -/
def perspectiveEpigraphSlice (φ : H → EReal) : Set ((ℝ × H) × ℝ) :=
  {p | p.1.1 = 1 ∧ (p.1.2, p.2) ∈ realEpigraph φ}

-- Proof sketch: unfold `perspectiveEpigraphSlice` and simplify membership for the explicit triple
-- `((ξ, x), η)`.
/-- Membership in the perspective epigraph slice means that the first coordinate is `1` and the
remaining coordinates form a point of `realEpigraph φ`. -/
theorem mem_perspectiveEpigraphSlice_iff (φ : H → EReal) (ξ : ℝ) (x : H) (η : ℝ) :
    ((ξ, x), η) ∈ perspectiveEpigraphSlice φ ↔ ξ = 1 ∧ (x, η) ∈ realEpigraph φ := by
  -- Unfold the slice definition and read off the two defining coordinates.
  simp [perspectiveEpigraphSlice]

variable [AddCommGroup H] [Module ℝ H]

/-- The unit epigraph slice of `φ` is convex if the real-height epigraph of `φ` is convex. -/
theorem convex_perspectiveEpigraphSlice (φ : H → EReal)
    (hφ_convex : Convex ℝ (realEpigraph φ)) :
    Convex ℝ (perspectiveEpigraphSlice φ) := by
  -- The slice keeps the first coordinate fixed at `1`, while the remaining coordinates stay in the
  -- convex epigraph of `φ`.
  refine (convex_iff_forall_pos).2 ?_
  intro p hp q hq a b ha hb hab
  rcases p with ⟨⟨ξ₁, x₁⟩, η₁⟩
  rcases q with ⟨⟨ξ₂, x₂⟩, η₂⟩
  rw [mem_perspectiveEpigraphSlice_iff] at hp hq ⊢
  rcases hp with ⟨hξ₁, hp⟩
  rcases hq with ⟨hξ₂, hq⟩
  constructor
  · -- The first coordinate remains `1` because both endpoints lie in the unit slice.
    simp [Prod.smul_mk, smul_eq_mul, hξ₁, hξ₂, hab]
  · -- Convexity of the original epigraph transfers to the remaining two coordinates.
    have hcombo :
        a • (x₁, η₁) + b • (x₂, η₂) ∈ realEpigraph φ :=
      (convex_iff_forall_pos.mp hφ_convex) hp hq ha hb hab
    simpa [Prod.smul_mk, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hcombo

/-- A triple `((ξ, x), η)` lies in the real-height epigraph of the perspective exactly when
`ξ > 0` and `(ξ⁻¹ • x, η / ξ)` lies in the real-height epigraph of `φ`. -/
private lemma mem_epigraph_perspective_iff (φ : H → EReal) {ξ : ℝ} {x : H} {η : ℝ} :
    ((ξ, x), η) ∈ realEpigraph (perspective φ) ↔
      0 < ξ ∧ (ξ⁻¹ • x, η / ξ) ∈ realEpigraph φ := by
  by_cases hξ : 0 < ξ
  · -- On the positive branch, divide by `ξ` to recover the normalized epigraph point.
    rw [mem_realEpigraph, perspective_apply_of_pos φ hξ]
    constructor
    · intro hmem
      refine ⟨hξ, ?_⟩
      rw [mem_realEpigraph, EReal.coe_div]
      exact (EReal.le_div_iff_mul_le (EReal.coe_pos.mpr hξ) (EReal.coe_ne_top ξ)).2 <| by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hmem
    · rintro ⟨_, hmem⟩
      rw [mem_realEpigraph, EReal.coe_div] at hmem
      have hscaled :=
        (EReal.le_div_iff_mul_le (EReal.coe_pos.mpr hξ) (EReal.coe_ne_top ξ)).1 hmem
      simpa [mul_comm, mul_left_comm, mul_assoc] using hscaled
  · have hξ_nonpos : ξ ≤ 0 := le_of_not_gt hξ
    -- At a nonpositive first coordinate the value is `⊤`, which has no real upper bound.
    rw [mem_realEpigraph, perspective_apply_of_nonpos φ hξ_nonpos]
    constructor
    · intro hmem
      simp at hmem
    · rintro ⟨hpos, _⟩
      exact (hξ hpos).elim

/-- If the real-height epigraph of `φ` is convex, a triple `((ξ, x), η)` lies in the convex
cone generated by its unit slice exactly when `ξ > 0` and
`(ξ⁻¹ • x, η / ξ)` lies in the real-height epigraph of `φ`. -/
private lemma mem_cone_perspectiveEpigraphSlice_iff (φ : H → EReal)
    (hφ_convex : Convex ℝ (realEpigraph φ)) {ξ : ℝ} {x : H} {η : ℝ} :
    ((ξ, x), η) ∈ (ConvexCone.hull ℝ (perspectiveEpigraphSlice φ) : Set _) ↔
      0 < ξ ∧ (ξ⁻¹ • x, η / ξ) ∈ realEpigraph φ := by
  constructor
  · intro hcone
    rcases (ConvexCone.mem_hull_of_convex (x := ((ξ, x), η))
        (convex_perspectiveEpigraphSlice φ hφ_convex)).1 hcone with ⟨a, ha, hmem⟩
    rcases Set.mem_smul_set.mp hmem with ⟨p, hp, hp_eq⟩
    rcases p with ⟨⟨ζ, y⟩, θ⟩
    rw [mem_perspectiveEpigraphSlice_iff] at hp
    rcases hp with ⟨hζ, hp⟩
    have hξ_eq : ξ = a := by
      have hfirst : a * ζ = ξ := by
        simpa [Prod.smul_mk, smul_eq_mul] using congrArg (fun q : ((ℝ × H) × ℝ) ↦ q.1.1) hp_eq
      simpa [hζ] using hfirst.symm
    refine ⟨?_, ?_⟩
    · -- The cone scalar is the first coordinate because every generator has first coordinate `1`.
      simpa [hξ_eq] using ha
    · -- After cancelling the positive scalar, the normalized point lands back in `realEpigraph φ`.
      have hx_eq : x = a • y := by
        simpa [Prod.smul_mk, smul_eq_mul, hζ] using
          (congrArg (fun q : ((ℝ × H) × ℝ) ↦ q.1.2) hp_eq).symm
      have hη_eq : η = a * θ := by
        simpa [Prod.smul_mk, smul_eq_mul, hζ] using
          (congrArg (fun q : ((ℝ × H) × ℝ) ↦ q.2) hp_eq).symm
      have hx_norm : ξ⁻¹ • x = y := by
        calc
          ξ⁻¹ • x = a⁻¹ • x := by simp [hξ_eq]
          _ = a⁻¹ • (a • y) := by rw [hx_eq]
          _ = y := by simpa [smul_smul] using inv_smul_smul₀ ha.ne' y
      have hη_norm : η / ξ = θ := by
        calc
          η / ξ = (a * θ) / a := by rw [hη_eq, hξ_eq]
          _ = θ := by
            rw [div_eq_mul_inv, mul_assoc, mul_comm θ a⁻¹, ← mul_assoc, mul_inv_cancel₀ ha.ne',
              one_mul]
      simpa [hx_norm, hη_norm] using hp
  · rintro ⟨hξ, hmem⟩
    apply (ConvexCone.mem_hull_of_convex (x := ((ξ, x), η))
      (convex_perspectiveEpigraphSlice φ hφ_convex)).2
    refine ⟨ξ, hξ, ?_⟩
    -- Use the normalized point in the unit slice and scale it back by `ξ`.
    refine Set.mem_smul_set.mpr ?_
    refine ⟨((1, ξ⁻¹ • x), η / ξ), ?_, ?_⟩
    · rw [mem_perspectiveEpigraphSlice_iff]
      exact ⟨rfl, hmem⟩
    · -- Expanding the scalar action recovers the original triple from its normalized version.
      apply Prod.ext
      · apply Prod.ext
        · simp [Prod.smul_mk, smul_eq_mul]
        · simp [Prod.smul_mk, smul_eq_mul, smul_smul, hξ.ne']
      · rw [Prod.smul_mk, smul_eq_mul, div_eq_mul_inv, ← mul_assoc, mul_comm ξ η, mul_assoc,
          mul_inv_cancel₀ hξ.ne', mul_one]

-- Proof sketch: use the positivity branch of the perspective to normalize any epigraph point
-- `((ξ, x), η)` with `ξ > 0` to the unit slice `((1, ξ⁻¹ • x), η / ξ)`, and conversely scale a
-- unit-slice point back up. Convexity of `realEpigraph φ` makes the slice convex, so its conical hull
-- is exactly the positive-scalar image appearing in the normalization argument.
/-- If the real-height epigraph of `φ` is convex, the real-height epigraph of its perspective
is the convex cone generated by the unit epigraph slice of `φ`. -/
theorem epigraph_perspective_eq_cone (φ : H → EReal) (hφ_convex : Convex ℝ (realEpigraph φ)) :
    realEpigraph (perspective φ) = (ConvexCone.hull ℝ (perspectiveEpigraphSlice φ) : Set _) := by
  -- Both sets have the same membership criterion after dividing by the positive first coordinate.
  ext p
  rcases p with ⟨⟨ξ, x⟩, η⟩
  rw [mem_epigraph_perspective_iff, mem_cone_perspectiveEpigraphSlice_iff φ hφ_convex]

-- Proof sketch: combine the previous epigraph formula with convexity of the cone over the convex
-- slice `perspectiveEpigraphSlice φ`.
/-- The perspective of `φ` has convex real-height epigraph if `φ` has convex real-height
epigraph. -/
theorem convex_epigraph_perspective (φ : H → EReal) (hφ_convex : Convex ℝ (realEpigraph φ)) :
    Convex ℝ (realEpigraph (perspective φ)) := by
  -- Rewrite the epigraph as the convex cone hull of the unit slice.
  rw [epigraph_perspective_eq_cone φ hφ_convex]
  simpa using (ConvexCone.hull ℝ (perspectiveEpigraphSlice φ)).convex

-- Proof sketch: the first claim is the cone description of the previous theorem, and the second
-- is the resulting convexity of the perspective epigraph.
/-- If `φ` has convex real-height epigraph, the real-height epigraph of its perspective is
the convex cone generated by `{((1, x), η) | (x, η) ∈ realEpigraph φ}` and is convex. -/
theorem perspective_epigraph_eq_cone_and_convex (φ : H → EReal)
    (hφ_convex : Convex ℝ (realEpigraph φ)) :
    realEpigraph (perspective φ) = (ConvexCone.hull ℝ (perspectiveEpigraphSlice φ) : Set _) ∧
      Convex ℝ (realEpigraph (perspective φ)) := by
  -- The two claims are exactly the cone description and the induced convexity proved above.
  exact ⟨epigraph_perspective_eq_cone φ hφ_convex, convex_epigraph_perspective φ hφ_convex⟩

/-- If `φ : ℝ → ]-∞,+∞]` is Jensen convex on all of `ℝ`, the real-height epigraph
of its adjoint is convex. The adjoint equals `ξ φ(1 / ξ)` for `ξ > 0` and `+∞` for
`ξ ≤ 0`, so its effective domain is contained in the positive real axis. -/
theorem convex_realEpigraph_adjoint_of_isConvexOn_univ
    (φ : ℝ → Set.Ioi (⊥ : EReal)) (hφ : IsConvexOn φ Set.univ) :
    Convex ℝ (realEpigraph (fun ξ : ℝ ↦ (adjoint φ ξ : EReal))) := by
  have hdom : effective_domain (fun x : ℝ ↦ (φ x : EReal)) = Set.univ :=
    Subset.antisymm (Set.subset_univ _) hφ.subset_effective_domain
  have hφ' : IsConvexOn φ (effective_domain (fun x : ℝ ↦ (φ x : EReal))) :=
    hdom.symm ▸ hφ
  have hpersp : is_convex_function (perspective (fun x : ℝ ↦ (φ x : EReal))) :=
    convex_epigraph_perspective _ hφ'.convex_realEpigraph
  let slice : ℝ →ᵃ[ℝ] ℝ × ℝ := (AffineMap.id ℝ ℝ).prod (AffineMap.const ℝ ℝ (1 : ℝ))
  have hslice := is_convex_function_precompose_affineMap hpersp slice
  have hadjoint :
      (fun ξ : ℝ ↦ (adjoint φ ξ : EReal)) = perspective (fun x : ℝ ↦ (φ x : EReal)) ∘ slice := by
    funext ξ
    simpa only [slice, Function.comp_apply, AffineMap.prod_apply, AffineMap.id_apply,
      AffineMap.const_apply] using adjoint_eq_perspective_one φ ξ
  rw [hadjoint]
  exact hslice

/-- The perspective of a Jensen-convex extended-real-valued function on a real vector space
is sublinear. -/
theorem perspective_sublinear (φ : H → EReal) (hφ : IsConvex φ) :
    Sublinear (perspective φ) := by
  have hφ_epi : Convex ℝ (realEpigraph φ) := by
    refine (convex_epigraph_iff_jensen_on_dom φ).2 ?_
    intro x y hx hy α hα hα_lt_one
    have hcoef : (1 - (α : EReal)) = ((1 - α : ℝ) : EReal) := by
      rw [EReal.coe_sub]
      norm_num
    simpa only [hcoef] using hφ hα.le hα_lt_one.le
  rcases perspective_epigraph_eq_cone_and_convex φ hφ_epi with
    ⟨hperspective_epi, hperspective_convex⟩
  have hperspective_ph : PositivelyHomogeneous (perspective φ) := by
    rw [positivelyHomogeneous_iff_isPositiveCone_realEpigraph, hperspective_epi,
      Set.isPositiveCone_iff_eq_pos_smul]
    ext x
    constructor
    · intro hx
      exact Set.mem_smul.mpr ⟨1, by simp, x, hx, by simp⟩
    · intro hx
      rcases Set.mem_smul.mp hx with ⟨a, ha, y, hy, rfl⟩
      exact ConvexCone.smul_mem (ConvexCone.hull ℝ (perspectiveEpigraphSlice φ)) ha hy
  exact (sublinear_iff_convex_epigraph_of_positivelyHomogeneous (perspective φ)
    hperspective_ph).2 hperspective_convex

end ERealFunction

noncomputable section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/-- The cone consisting of pairs `(τ, x)` with `τ > 0`, together with the origin. -/
def perspectiveCone (E : Type u) [AddCommMonoid E] [Module ℝ E] : ConvexCone ℝ (ℝ × E) where
  carrier := {z : ℝ × E | 0 < z.1 ∨ z = 0}
  smul_mem' := fun c hc z hz ↦ by
    rcases hz with hz | rfl
    · left
      change 0 < c * z.1
      simpa [smul_eq_mul] using mul_pos hc hz
    · right
      simp
  add_mem' := fun x hx y hy ↦ by
    rcases hx with hx | rfl
    · rcases hy with hy | rfl
      · left
        change 0 < x.1 + y.1
        exact add_pos hx hy
      · left
        simpa using hx
    · simpa using hy

/-- Membership in `perspectiveCone` means either strictly positive first coordinate or the
point is the origin. -/
@[simp]
theorem mem_perspectiveCone_iff
    {z : ℝ × E} :
    z ∈ perspectiveCone E ↔ 0 < z.1 ∨ z = 0 :=
  Iff.rfl

/-- The interior of the real perspective cone in the product topology consists exactly of
the pairs with strictly positive first coordinate. -/
theorem interior_perspectiveCone (E : Type u) [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] :
    interior (perspectiveCone E : Set (ℝ × E)) = {z | 0 < z.1} := by
  have hproj : Prod.fst '' (perspectiveCone E : Set (ℝ × E)) ⊆ Ici (0 : ℝ) := by
    rintro _ ⟨z, hz, rfl⟩
    rcases mem_perspectiveCone_iff.mp hz with hz | rfl
    · exact hz.le
    · exact (le_rfl : (0 : ℝ) ≤ 0)
  have hzero : (0 : ℝ × E) ∉ interior (perspectiveCone E : Set (ℝ × E)) := by
    intro hz
    have h := interior_mono hproj
      (isOpenMap_fst.image_interior_subset (perspectiveCone E : Set (ℝ × E)) ⟨0, hz, rfl⟩)
    rw [interior_Ici] at h
    exact (lt_irrefl (0 : ℝ)) h
  have hopen : IsOpen {z : ℝ × E | 0 < z.1} := isOpen_lt continuous_const continuous_fst
  refine subset_antisymm ?_ (hopen.subset_interior_iff.2 ?_)
  · intro z hz
    rcases mem_perspectiveCone_iff.mp (interior_subset hz) with hpos | rfl
    · exact hpos
    · exact (hzero hz).elim
  · intro z hz
    exact mem_perspectiveCone_iff.mpr (Or.inl hz)

/-- The perspective transform of a function `f : E → ℝ`, extended by the value `0` away from the
region `τ > 0`. On `perspectiveCone`, this agrees with the usual formula
`(τ, x) ↦ τ f (τ⁻¹ • x)` together with the value `0` at the origin. -/
def perspectiveTransform
    (f : E → ℝ) :
    ℝ × E → ℝ :=
  fun z ↦
    if _ : 0 < z.1 then
      z.1 * f (z.1⁻¹ • z.2)
    else
      0

/-- On pairs with positive first coordinate, `perspectiveTransform f` is given by the usual
perspective formula. -/
theorem perspectiveTransform_apply_of_pos
    (f : E → ℝ)
    {z : ℝ × E} (hz : 0 < z.1) :
    perspectiveTransform f z = z.1 * f (z.1⁻¹ • z.2) := by
  simp [perspectiveTransform, hz]

/-- On the unit slice `τ = 1`, the perspective transform recovers the original objective `φ`. -/
@[simp] theorem perspectiveTransform_apply_one (φ : E → ℝ) (y : E) :
    perspectiveTransform φ (1, y) = φ y := by
  simp [perspectiveTransform, zero_lt_one]

/-- Minimizing `φ` on `E` is equivalent to minimizing its homogenized perspective transform on the
unit slice `τ = 1`. -/
theorem isMinOn_univ_iff_isMinOn_perspectiveTransform_unitSlice {φ : E → ℝ} {y : E} :
    IsMinOn φ Set.univ y ↔
      IsMinOn (perspectiveTransform φ) {z : ℝ × E | z.1 = 1} (1, y) := by
  constructor
  · intro hy
    rw [isMinOn_iff]
    intro z hz
    rcases z with ⟨τ, x⟩
    have hy' : ∀ x : E, φ y ≤ φ x := isMinOn_univ_iff.mp hy
    have hτ : τ = 1 := hz
    subst hτ
    simpa using hy' x
  · intro hy
    rw [isMinOn_univ_iff]
    intro x
    have hx : (1, x) ∈ ({z : ℝ × E | z.1 = 1} : Set (ℝ × E)) := rfl
    simpa using (isMinOn_iff.mp hy) (1, x) hx

/-- At the origin, `perspectiveTransform f` takes the prescribed value `0`. -/
@[simp] theorem perspectiveTransform_zero
    (f : E → ℝ) :
    perspectiveTransform f 0 = 0 := by
  simp [perspectiveTransform]

/-- A point of `perspectiveCone` with nonpositive first coordinate is
the origin. -/
private lemma eq_zero_of_mem_perspectiveCone_of_not_pos
    {z : ℝ × E} (hz : z ∈ perspectiveCone E) (hzpos : ¬ 0 < z.1) :
    z = 0 := by
  -- A cone point is either strictly positive in the first coordinate or already the origin.
  rcases mem_perspectiveCone_iff.mp hz with hz' | hz'
  · exact (hzpos hz').elim
  · exact hz'

/-- For positive coordinates and convex weights, the weighted coordinate sum is positive and
the two normalized perspective weights are nonnegative and sum to `1`. -/
private lemma perspective_weights_nonneg_sum_one
    {a b τ₁ τ₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    0 < a * τ₁ + b * τ₂ ∧
      0 ≤ a * τ₁ / (a * τ₁ + b * τ₂) ∧
      0 ≤ b * τ₂ / (a * τ₁ + b * τ₂) ∧
      a * τ₁ / (a * τ₁ + b * τ₂) + b * τ₂ / (a * τ₁ + b * τ₂) = 1 := by
  -- One coefficient is positive because `a + b = 1`; the corresponding term makes the sum
  -- strictly positive.
  have hτ : 0 < a * τ₁ + b * τ₂ := by
    have hab_pos : 0 < a ∨ 0 < b := by
      by_cases ha0 : a = 0
      · right
        nlinarith [hb, hab]
      · left
        exact lt_of_le_of_ne ha fun h => ha0 h.symm
    rcases hab_pos with ha_pos | hb_pos
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hτ₁) (mul_nonneg hb hτ₂.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hτ₁.le) (mul_pos hb_pos hτ₂)
  refine ⟨hτ, ?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg ha hτ₁.le) hτ.le
  · exact div_nonneg (mul_nonneg hb hτ₂.le) hτ.le
  · -- After combining the fractions, the numerator is exactly the denominator.
    rw [← add_div, div_self hτ.ne']

/-- For two positive coordinates, normalizing a linear combination gives the corresponding
linear combination of the normalized points with rescaled coefficients. -/
private lemma perspective_normalized_combination_eq
    {a b τ₁ τ₂ : ℝ} {x₁ x₂ : E}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    (a * τ₁ + b * τ₂)⁻¹ • (a • x₁ + b • x₂) =
      (a * τ₁ / (a * τ₁ + b * τ₂)) • (τ₁⁻¹ • x₁) +
        (b * τ₂ / (a * τ₁ + b * τ₂)) • (τ₂⁻¹ • x₂) := by
  -- Distribute the outer normalization, then match the scalar coefficients term by term.
  have normalize (c t : ℝ) (ht : 0 < t) :
      (c * t / (a * τ₁ + b * τ₂)) * t⁻¹ = (a * τ₁ + b * τ₂)⁻¹ * c := by
    rw [div_eq_mul_inv, mul_right_comm, mul_assoc c, mul_inv_cancel₀ ht.ne', mul_one,
      mul_comm]
  simp only [smul_add, smul_smul, normalize a τ₁ hτ₁, normalize b τ₂ hτ₂]

/-- The perspective transform is positively homogeneous of degree `1` on `perspectiveCone` for
every `f : E → ℝ`, including under zero scaling. -/
theorem perspectiveTransform_isPositivelyHomogeneousOn
    {f : E → ℝ} :
    IsPositivelyHomogeneousOn 1 (perspectiveCone E) (perspectiveTransform f) := by
  refine ⟨?_, ?_⟩
  · intro x hx τ
    by_cases hτ : τ = 0
    · -- Zero scaling sends every point to the origin, which lies in the cone.
      rw [hτ]
      simp [mem_perspectiveCone_iff]
    · -- Positive scaling preserves positivity of the first coordinate.
      have hτ_pos : 0 < (τ : ℝ) := by
        exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hτ)
      rcases mem_perspectiveCone_iff.mp hx with hx_pos | hx_zero
      · refine mem_perspectiveCone_iff.mpr (Or.inl ?_)
        change 0 < (τ : ℝ) * x.1
        simpa using mul_pos hτ_pos hx_pos
      · refine mem_perspectiveCone_iff.mpr (Or.inr ?_)
        subst hx_zero
        simp
  · intro x hx τ
    by_cases hτ : τ = 0
    · -- The `τ = 0` branch is exactly the prescribed value at the origin.
      simp [hτ, perspectiveTransform_zero, Real.rpow_one]
    · have hτ_pos : 0 < (τ : ℝ) := by
        exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hτ)
      by_cases hx_pos : 0 < x.1
      · -- In the positive branch, expand the perspective formula and cancel the extra scalar.
        have hsmul_pos : 0 < (τ • x : ℝ × E).1 := by
          change 0 < (τ : ℝ) * x.1
          simpa using mul_pos hτ_pos hx_pos
        have hmul_ne : (τ : ℝ) * x.1 ≠ 0 := by
          exact mul_ne_zero hτ_pos.ne' hx_pos.ne'
        have hcancel :
            (((τ : ℝ) * x.1)⁻¹ : ℝ) * (τ : ℝ) = x.1⁻¹ := by
          apply (inv_mul_eq_iff_eq_mul₀ hmul_ne).2
          rw [mul_assoc, mul_inv_cancel₀ hx_pos.ne', mul_one]
        calc
          perspectiveTransform f (τ • x)
              = (τ • x).1 * f (((τ • x).1)⁻¹ • (τ • x).2) :=
                  perspectiveTransform_apply_of_pos f hsmul_pos
          _ = ((τ : ℝ) * x.1) * f ((((τ : ℝ) * x.1)⁻¹ : ℝ) • ((τ : ℝ) • x.2)) := by
                rfl
          _ = ((τ : ℝ) * x.1) * f (x.1⁻¹ • x.2) := by
                rw [show ((((τ : ℝ) * x.1)⁻¹ : ℝ) • ((τ : ℝ) • x.2)) =
                    x.1⁻¹ • x.2 by
                    rw [smul_smul, hcancel]]
          _ = (τ : ℝ) * (x.1 * f (x.1⁻¹ • x.2)) := by ring
          _ = Real.rpow (τ : ℝ) 1 • perspectiveTransform f x := by
                rw [perspectiveTransform_apply_of_pos f hx_pos]
                simp [Real.rpow_one, smul_eq_mul]
      · -- A nonpositive cone point is the origin, so both sides vanish.
        have hx_zero : x = 0 := eq_zero_of_mem_perspectiveCone_of_not_pos hx hx_pos
        subst hx_zero
        simp [perspectiveTransform_zero, Real.rpow_one]

/-- If `f` is convex on `E`, then its perspective transform is convex on `perspectiveCone`. -/
theorem perspectiveTransform_convexOn
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ (perspectiveCone E) (perspectiveTransform f) := by
  refine ⟨(perspectiveCone E).convex, ?_⟩
  intro x hx y hy a b ha hb hab
  by_cases hx_pos : 0 < x.1
  · by_cases hy_pos : 0 < y.1
    · have hweights := perspective_weights_nonneg_sum_one ha hb hab hx_pos hy_pos
      rcases hweights with ⟨hτ_pos, hw₁_nonneg, hw₂_nonneg, hw_sum⟩
      set τ : ℝ := a * x.1 + b * y.1
      have hτ_pos' : 0 < τ := by simpa [τ] using hτ_pos
      have hjensen :
          f (τ⁻¹ • (a • x.2 + b • y.2)) ≤
            (a * x.1 / τ) * f (x.1⁻¹ • x.2) +
              (b * y.1 / τ) * f (y.1⁻¹ • y.2) := by
        -- Apply convexity of `f` to the normalized points with the normalized perspective weights.
        rw [show τ = a * x.1 + b * y.1 from rfl,
          perspective_normalized_combination_eq hx_pos hy_pos]
        simpa [τ, smul_eq_mul] using
          hf.2 (by simp : x.1⁻¹ • x.2 ∈ Set.univ) (by simp : y.1⁻¹ • y.2 ∈ Set.univ)
            hw₁_nonneg hw₂_nonneg hw_sum
      have hscaled := mul_le_mul_of_nonneg_left hjensen hτ_pos'.le
      have hcomb_pos : 0 < (a • x + b • y : ℝ × E).1 := by
        change 0 < a * x.1 + b * y.1
        simpa [τ] using hτ_pos'
      calc
        perspectiveTransform f (a • x + b • y)
            = τ * f (τ⁻¹ • (a • x.2 + b • y.2)) := by
                -- Expanding the perspective transform on the positive combined first coordinate
                -- recovers the normalized source-proof expression.
                simpa [τ] using perspectiveTransform_apply_of_pos f hcomb_pos
        _ ≤ τ *
              ((a * x.1 / τ) * f (x.1⁻¹ • x.2) +
                (b * y.1 / τ) * f (y.1⁻¹ • y.2)) := hscaled
        _ = a * perspectiveTransform f x + b * perspectiveTransform f y := by
              rw [perspectiveTransform_apply_of_pos f hx_pos, perspectiveTransform_apply_of_pos f hy_pos]
              field_simp [hτ_pos'.ne']
        _ = a • perspectiveTransform f x + b • perspectiveTransform f y := by
              simp [smul_eq_mul]
    · -- If `y` is not positive, membership forces `y = 0`, so homogeneity handles the branch.
      have hy_zero : y = 0 := eq_zero_of_mem_perspectiveCone_of_not_pos hy hy_pos
      subst hy_zero
      have hmap :=
        (perspectiveTransform_isPositivelyHomogeneousOn (f := f)).map_smul hx
          ⟨a, ha⟩
      rw [NNReal.smul_def] at hmap
      change perspectiveTransform f (a • x) = Real.rpow a 1 • perspectiveTransform f x at hmap
      exact le_of_eq <| by
        simpa [Real.rpow_one, smul_eq_mul, perspectiveTransform_zero] using hmap
  · -- If `x` is not positive, membership forces `x = 0`, and we reduce to the other branch.
    have hx_zero : x = 0 := eq_zero_of_mem_perspectiveCone_of_not_pos hx hx_pos
    subst hx_zero
    have hmap :=
      (perspectiveTransform_isPositivelyHomogeneousOn (f := f)).map_smul hy
        ⟨b, hb⟩
    rw [NNReal.smul_def] at hmap
    change perspectiveTransform f (b • y) = Real.rpow b 1 • perspectiveTransform f y at hmap
    exact le_of_eq <| by
      simpa [Real.rpow_one, smul_eq_mul, perspectiveTransform_zero] using hmap

/-- If `f` is convex on `E`, then its perspective transform
`(τ, x) ↦ τ f (τ⁻¹ • x)` is positively homogeneous on the cone `τ > 0` together with the origin,
and it is convex on that same domain. -/
theorem perspectiveTransform_posHomogeneous_and_convexOn
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    IsPositivelyHomogeneousOn 1 (perspectiveCone E) (perspectiveTransform f) ∧
      ConvexOn ℝ (perspectiveCone E) (perspectiveTransform f) := by
  exact ⟨perspectiveTransform_isPositivelyHomogeneousOn, perspectiveTransform_convexOn hf⟩

end
