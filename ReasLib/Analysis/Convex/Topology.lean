module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.List.TFAE
public import ReasLib.Analysis.Convex.RelativeInterior
public import ReasLib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.TFAE
import ReasLib.Analysis.Convex.Set
import ReasLib.LinearAlgebra.AffineSubspace.Direction

universe u

section Topological

variable {E : Type u} [TopologicalSpace E]

/-- If `C` is closed, then
`closure (C ∩ interior D) ⊆ C ∩ closure D`. -/
private lemma closure_inter_interior_subset_inter_closure
    {C D : Set E} (hC_closed : IsClosed C) :
    closure (C ∩ interior D) ⊆ C ∩ closure D := by
  -- First place `C ∩ interior D` inside the closed target set.
  refine closure_minimal ?_ (hC_closed.inter isClosed_closure)
  intro z hz
  exact ⟨hz.1, interior_subset_closure hz.2⟩

end Topological

section TopologicalVector

variable {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- If `C` and `D` are convex and `C ∩ interior D` has a point, every point of
`C ∩ closure D` belongs to `closure (C ∩ interior D)`. -/
private lemma mem_closure_inter_interior_of_mem_inter_closure
    {C D : Set E} (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    {x y : E} (hx : x ∈ C ∩ interior D) (hy : y ∈ C ∩ closure D) :
    y ∈ closure (C ∩ interior D) := by
  -- The geometric core is that the open segment from `x` to `y` stays in `C ∩ interior D`.
  have hsubset : openSegment ℝ x y ⊆ C ∩ interior D := by
    intro z hz
    refine ⟨?_, ?_⟩
    · exact hC_conv.openSegment_subset hx.1 hy.1 hz
    · exact hD_conv.openSegment_interior_closure_subset_interior hx.2 hy.2 hz
  -- The endpoint `y` lies in the segment, hence in the closure of the open segment.
  have hy_mem : y ∈ closure (openSegment ℝ x y) :=
    segment_subset_closure_openSegment (right_mem_segment ℝ x y)
  -- Monotonicity of closure transfers this to the desired closure.
  exact closure_mono hsubset hy_mem

-- Proof sketch: The inclusion `closure (C ∩ interior D) ⊆ C ∩ closure D` follows from
-- `interior D ⊆ closure D` and closedness of `C`. For the reverse inclusion, fix
-- `x ∈ C ∩ interior D` and `y ∈ C ∩ closure D`; convexity puts the points
-- `α • x + (1 - α) • y` in `C ∩ interior D` for `0 < α ≤ 1`, and these converge to `y`.
/-- If `C` and `D` are convex subsets of a real topological vector space, `C`
is closed, and `C ∩ interior D` is nonempty, then the closure of `C ∩ interior D` is
`C ∩ closure D`. -/
public theorem Convex.closure_inter_interior
    {C D : Set E}
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hC_closed : IsClosed C) (h_nonempty : (C ∩ interior D).Nonempty) :
    closure (C ∩ interior D) = C ∩ closure D := by
  refine subset_antisymm ?_ ?_
  · -- The forward inclusion follows from closedness of the target intersection.
    exact closure_inter_interior_subset_inter_closure hC_closed
  · rcases h_nonempty with ⟨x, hx⟩
    -- Fix one point of `C ∩ interior D`; every `y ∈ C ∩ closure D` is reached as a segment endpoint.
    intro y hy
    exact mem_closure_inter_interior_of_mem_inter_closure hC_conv hD_conv hx hy

end TopologicalVector

section ContinuousConstSMul

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]

/-- If `C` is convex, `x ∈ interior C`, and `y ∈ closure C`, then the affine point
`AffineMap.lineMap x y t` lies in `interior C` for every `t ∈ [0,1)`. -/
public theorem Convex.lineMap_mem_interior_of_mem_Ico {C : Set E}
    (hC : Convex ℝ C) {x y : E} (hx : x ∈ interior C) (hy : y ∈ closure C)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    AffineMap.lineMap x y t ∈ interior C := by
  rcases ht with ⟨ht0, ht1⟩
  simpa [AffineMap.lineMap_apply_module] using
    hC.combo_interior_closure_mem_interior hx hy
      (sub_pos.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- If `C` is convex, `x ∈ interior C`, and `y ∈ closure C`, then the half-open
segment `[x,y[` is contained in `interior C`. -/
public theorem Convex.closedOpenSegment_subset_interior {C : Set E}
    (hC : Convex ℝ C) {x y : E} (hx : x ∈ interior C) (hy : y ∈ closure C) :
    closedOpenSegment x y ⊆ interior C := by
  intro z hz
  rcases mem_closedOpenSegment_iff.mp hz with ⟨t, ht, rfl⟩
  exact hC.lineMap_mem_interior_of_mem_Ico hx hy ht

/-- In a convex set containing zero, scaling an interior point by a factor in
`(0, 1]` keeps it in the interior. -/
public theorem Convex.smul_mem_interior_of_zero_mem {C : Set E} (hC_convex : Convex ℝ C)
    (h0C : (0 : E) ∈ C) {y : E} (hy : y ∈ interior C) {t : ℝ} (ht_pos : 0 < t)
    (ht_le : t ≤ 1) : t • y ∈ interior C := by
  -- Express the scaled point as a convex combination of zero and the interior point.
  simpa only [smul_zero, zero_add] using
    hC_convex.combo_self_interior_mem_interior h0C hy (sub_nonneg.mpr ht_le) ht_pos
      (sub_add_cancel 1 t)

/-- If `v` is interior to a convex set and `u + ε • (u - v)` belongs to the set
for some `ε > 0`, then `u` is interior. -/
public theorem Convex.mem_interior_of_add_smul_sub_mem {C : Set E} (hC_convex : Convex ℝ C)
    {u v : E} (hv : v ∈ interior C) {ε : ℝ} (hw : u + ε • (u - v) ∈ C) (hε : 0 < ε) :
    u ∈ interior C := by
  let t : ℝ := 1 / (1 + ε)
  have hden : 0 < 1 + ε := by positivity
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨one_div_pos.mpr hden, (div_lt_one hden).2 (lt_add_of_pos_right 1 hε)⟩
  have hline : AffineMap.lineMap v (u + ε • (u - v)) t = u := by
    -- This affine parameter places `u` between the interior and extrapolated points.
    have hdiff : u + ε • (u - v) - v = (1 + ε) • (u - v) := by
      rw [add_smul, one_smul]
      abel
    have hscale : t * (1 + ε) = 1 := div_mul_cancel₀ 1 hden.ne'
    rw [AffineMap.lineMap_apply_module', hdiff, smul_smul, hscale, one_smul, sub_add_cancel]
  have hu_open : u ∈ openSegment ℝ v (u + ε • (u - v)) := by
    have hmem := lineMap_mem_openSegment (𝕜 := ℝ) v (u + ε • (u - v)) ht
    rwa [hline] at hmem
  exact hC_convex.openSegment_interior_self_subset_interior hv hw hu_open

/-- For `x ∈ L` in a convex set, if extrapolating from `x` past `z` by a positive step
lands in the interior of `L`, then `z` is interior. -/
public theorem Convex.mem_interior_of_add_smul_sub_mem_interior
    {L : Set E} (hLconv : Convex ℝ L) {x z : E} (hx : x ∈ L)
    {δ : ℝ} (hδ : 0 < δ)
    (hpush : z + δ • (z - x) ∈ interior L) :
    z ∈ interior L := by
  have hone : 0 < 1 + δ := by
    linarith
  have hweight0 : 0 < 1 / (1 + δ) := one_div_pos.mpr hone
  have hweight1 : 0 ≤ δ / (1 + δ) := div_nonneg hδ.le hone.le
  have hweights : 1 / (1 + δ) + δ / (1 + δ) = 1 := by
    field_simp [hone.ne']
  -- Express `z` as a strict convex combination of the pushed point and `x`.
  rw [eq_convexCombo_pushOff x z hδ]
  exact hLconv.combo_interior_self_mem_interior hpush hx hweight0 hweight1 hweights

end ContinuousConstSMul

open Set
open scoped Topology

/-- A convex subset of `ℝ` has only finitely many points outside its interior. -/
public theorem Convex.finite_diff_interior {I : Set ℝ} (hI : Convex ℝ I) : (I \ interior I).Finite := by
  let lowerEndpoint : Set ℝ := {x | x ∈ I ∧ ∀ z ∈ I, x ≤ z}
  let upperEndpoint : Set ℝ := {x | x ∈ I ∧ ∀ z ∈ I, z ≤ x}
  have hlower : lowerEndpoint.Subsingleton := by
    intro u hu v hv
    exact le_antisymm (hu.2 v hv.1) (hv.2 u hu.1)
  have hupper : upperEndpoint.Subsingleton := by
    intro u hu v hv
    exact le_antisymm (hv.2 u hu.1) (hu.2 v hv.1)
  refine (hlower.finite.union hupper.finite).subset ?_
  intro z hz
  by_contra hz'
  have hzLower : z ∉ lowerEndpoint := by
    simpa [lowerEndpoint] using fun h ↦ hz' (Or.inl h)
  have hzUpper : z ∉ upperEndpoint := by
    simpa [upperEndpoint] using fun h ↦ hz' (Or.inr h)
  have hzI : z ∈ I := hz.1
  have hzNotInterior : z ∉ interior I := hz.2
  -- A non-interior point of an interval cannot have both a point to its left and a point to its
  -- right inside the interval, otherwise the whole open interval between them would lie in `I`.
  obtain ⟨u, huI, huz : u < z⟩ : ∃ u ∈ I, u < z := by
    by_contra hu
    apply hzLower
    refine ⟨hzI, fun w hw ↦ ?_⟩
    by_contra hzw
    exact hu ⟨w, hw, lt_of_not_ge hzw⟩
  obtain ⟨v, hvI, hzv : z < v⟩ : ∃ v ∈ I, z < v := by
    by_contra hv
    apply hzUpper
    refine ⟨hzI, fun w hw ↦ ?_⟩
    by_contra hwz
    exact hv ⟨w, hw, lt_of_not_ge hwz⟩
  have huvI : Icc u v ⊆ I := hI.ordConnected.out huI hvI
  have hneigh : Ioo u v ∈ 𝓝 z := Ioo_mem_nhds huz hzv
  have hI_nhds : I ∈ 𝓝 z := by
    refine Filter.mem_of_superset hneigh ?_
    intro w hw
    exact huvI (Ioo_subset_Icc_self hw)
  exact hzNotInterior (mem_interior_iff_mem_nhds.2 hI_nhds)

section NormedSpace

open scoped Pointwise

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous open linear map between real normed spaces sends the interior of a convex
set with nonempty interior onto the interior of its image. -/
public theorem Convex.interior_image_eq_image_interior_of_isOpenMap
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {C : Set E}
    (hC : Convex ℝ C) (hC_int : (interior C).Nonempty) (f : E →ₗ[ℝ] F)
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) :
    interior (f '' C) = f '' interior C := by
  have h_image_open : IsOpen (f '' interior C) := hf_open _ isOpen_interior
  have h_subset := hf_open.image_interior_subset C
  have h_image_int : (interior (f '' C)).Nonempty := (hC_int.image f).mono h_subset
  have h_density : closure (f '' C) = closure (f '' interior C) := calc
    closure (f '' C) = closure (f '' closure C) := (closure_image_closure hf_cont).symm
    _ = closure (f '' closure (interior C)) := by
      rw [hC.closure_interior_eq_closure_of_nonempty_interior hC_int]
    _ = closure (f '' interior C) := closure_image_closure hf_cont
  have h_image_interior_int : (interior (f '' interior C)).Nonempty := by
    rw [h_image_open.interior_eq]
    exact hC_int.image f
  calc
    interior (f '' C) = interior (closure (f '' C)) :=
      ((hC.linear_image f).interior_closure_eq_interior_of_nonempty_interior h_image_int).symm
    _ = interior (closure (f '' interior C)) := congrArg interior h_density
    _ = interior (f '' interior C) :=
      (hC.interior.linear_image f).interior_closure_eq_interior_of_nonempty_interior
        h_image_interior_int
    _ = f '' interior C := h_image_open.interior_eq

/-- If a convex subset of a real normed space contains zero and has nonempty
interior, the interior of its convex-cone hull is the convex-cone hull of its
interior. -/
public theorem Convex.interior_cone_eq_cone_interior {C : Set E} (hC_convex : Convex ℝ C)
    (h0C : (0 : E) ∈ C)
    (hC_int_nonempty : (interior C).Nonempty) :
    interior (Set.cone C) = Set.cone (interior C) := by
  have hC_int_convex : Convex ℝ (interior C) := hC_convex.interior
  -- Zero membership lets us normalize the points into a common positive dilate.
  apply subset_antisymm
  · intro x hx
    -- Start from a point of `interior (Set.cone C)` and put it on a positive ray through `C`.
    rcases (mem_cone_iff_exists_pos_smul_mem hC_convex).1 (interior_subset hx) with
      ⟨γ, hγ, hxγ⟩
    rcases hxγ with ⟨x₁, hx₁, rfl⟩
    rcases hC_int_nonempty with ⟨y₁, hy₁⟩
    by_cases hx₁_int : x₁ ∈ interior C
    · -- If the ray point is already interior, the cone witness is immediate.
      exact (mem_cone_iff_exists_pos_smul_mem hC_int_convex).2 ⟨γ, hγ, ⟨x₁, hx₁_int, rfl⟩⟩
    · let y : E := γ • y₁
      have hcone_nhds : Set.cone C ∈ nhds (γ • x₁) := mem_interior_iff_mem_nhds.mp hx
      rcases Metric.mem_nhds_iff.mp hcone_nhds with ⟨ε₀, hε₀, hball⟩
      have hx₁_ne_y₁ : x₁ ≠ y₁ := by
        intro hxy
        exact hx₁_int (hxy ▸ hy₁)
      have hxy : γ • x₁ ≠ y := by
        dsimp [y]
        intro hxy
        exact hx₁_ne_y₁ ((smul_right_injective E hγ.ne') hxy)
      have hxy_norm : 0 < ‖γ • x₁ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      let ε : ℝ := ε₀ / (2 * ‖γ • x₁ - y‖)
      have hε : 0 < ε := by
        dsimp [ε]
        positivity
      have hperturb_ball : γ • x₁ + ε • (γ • x₁ - y) ∈ Metric.ball (γ • x₁) ε₀ := by
        -- Choose a short outward step so the perturbed point stays inside the interior ball.
        rw [Metric.mem_ball, dist_eq_norm]
        have hnorm : ‖(γ • x₁ + ε • (γ • x₁ - y)) - γ • x₁‖ = ε * ‖γ • x₁ - y‖ := by
          rw [add_sub_cancel_left]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        rw [hnorm]
        have hcalc : ε * ‖γ • x₁ - y‖ = ε₀ / 2 := by
          dsimp [ε]
          field_simp [hxy_norm.ne']
        rw [hcalc]
        linarith
      have hperturb_cone : γ • x₁ + ε • (γ • x₁ - y) ∈ Set.cone C := hball hperturb_ball
      rcases (mem_cone_iff_exists_pos_smul_mem hC_convex).1 hperturb_cone with
        ⟨ρ, hρ, hρmem⟩
      let μ : ℝ := max γ ρ
      have hμ_pos : 0 < μ := hγ.trans_le (le_max_left _ _)
      have hperturb_mu : γ • x₁ + ε • (γ • x₁ - y) ∈ μ • C := by
        -- The perturbed cone point also moves into the common dilate.
        exact (Convex.smul_set_subset_smul_set_of_zero_mem hC_convex h0C hρ (le_max_right _ _))
          hρmem
      have hw_mem : μ⁻¹ • (γ • x₁ + ε • (γ • x₁ - y)) ∈ C := by
        rwa [mem_smul_set_iff_inv_smul_mem₀ hμ_pos.ne'] at hperturb_mu
      have hv_int : μ⁻¹ • y ∈ interior C := by
        have hγ_div_pos : 0 < γ / μ := div_pos hγ hμ_pos
        have hγ_div_le_one : γ / μ ≤ 1 := (div_le_one hμ_pos).2 (le_max_left _ _)
        have hy_eq : μ⁻¹ • y = (γ / μ) • y₁ := by
          -- Normalize the comparison point `y = γ • y₁` by the common scale `μ`.
          dsimp [y]
          rw [smul_smul]
          congr 1
          rw [div_eq_mul_inv, mul_comm]
        rw [hy_eq]
        exact Convex.smul_mem_interior_of_zero_mem hC_convex h0C hy₁ hγ_div_pos
          hγ_div_le_one
      have hu_int : μ⁻¹ • (γ • x₁) ∈ interior C := by
        -- The normalized point sits between the normalized interior point and the normalized
        -- extrapolated point, so the segment argument returns it to the interior.
        have hw_eq :
            μ⁻¹ • (γ • x₁ + ε • (γ • x₁ - y)) =
              μ⁻¹ • (γ • x₁) + ε • (μ⁻¹ • (γ • x₁) - μ⁻¹ • y) := by
          simp [smul_add, smul_sub, smul_smul, mul_comm, mul_left_comm, mul_assoc]
        have hw_mem' :
            μ⁻¹ • (γ • x₁) + ε • (μ⁻¹ • (γ • x₁) - μ⁻¹ • y) ∈ C := by
          rw [← hw_eq]
          exact hw_mem
        exact Convex.mem_interior_of_add_smul_sub_mem hC_convex hv_int hw_mem' hε
      refine (mem_cone_iff_exists_pos_smul_mem hC_int_convex).2 ⟨μ, hμ_pos, ?_⟩
      -- Rescale the normalized interior point back up to recover the original point.
      have hrescale : μ • (μ⁻¹ • (γ • x₁)) = γ • x₁ := by
        rw [smul_smul, mul_inv_cancel₀ hμ_pos.ne', one_smul]
      simpa only [hrescale] using (smul_mem_smul_set hu_int :
        μ • (μ⁻¹ • (γ • x₁)) ∈ μ • interior C)
  · intro x hx
    -- A positive dilate of an interior point of `C` is an interior point of the corresponding
    -- positive dilate of `C`, hence belongs to `interior (Set.cone C)`.
    rcases (mem_cone_iff_exists_pos_smul_mem hC_int_convex).1 hx with ⟨γ, hγ, hxγ⟩
    have hx_int : x ∈ interior (γ • C) := by
      rw [interior_smul₀ hγ.ne' C]
      exact hxγ
    have hsubset : γ • C ⊆ Set.cone C := by
      intro z hz
      exact (mem_cone_iff_exists_pos_smul_mem hC_convex).2 ⟨γ, hγ, hz⟩
    exact interior_mono hsubset hx_int

/-- If zero belongs to the convex-cone hull of a convex set, it belongs to the set. -/
public theorem Convex.zero_mem_of_zero_mem_cone {D : Set E} (hD_convex : Convex ℝ D)
    (h0_cone : (0 : E) ∈ Set.cone D) : (0 : E) ∈ D := by
  -- Unpack the cone witness and cancel the positive dilation.
  rcases (mem_cone_iff_exists_pos_smul_mem hD_convex).1 h0_cone with ⟨a, ha, ⟨y, hy, hay⟩⟩
  have hy_zero : y = 0 := (smul_right_injective E ha.ne') (hay.trans (smul_zero a).symm)
  exact hy_zero ▸ hy

/-- If zero is interior to a convex set, the convex-cone hull of its interior is the whole space. -/
public theorem Convex.cone_interior_eq_univ_of_zero_mem_interior {C : Set E}
    (hC_convex : Convex ℝ C) (h0_int : (0 : E) ∈ interior C) :
    Set.cone (interior C) = (univ : Set E) := by
  -- Scale any ambient vector into a small ball contained in the interior.
  have hmem : interior C ∈ nhds (0 : E) := isOpen_interior.mem_nhds h0_int
  rcases Metric.mem_nhds_iff.mp hmem with ⟨ε, hε, hball⟩
  refine eq_univ_of_forall fun y ↦ ?_
  let t : ℝ := ε / (1 + ‖y‖)
  have hden : 0 < 1 + ‖y‖ := by positivity
  have ht : 0 < t := div_pos hε hden
  have hfrac : ‖y‖ / (1 + ‖y‖) < (1 : ℝ) :=
    (div_lt_one hden).2 (lt_one_add _)
  have hty_norm : ‖t • y‖ < ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    simpa [t, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      mul_lt_mul_of_pos_left hfrac hε
  have hty_mem : t • y ∈ interior C := hball <| by
    simpa [Metric.mem_ball, dist_eq_norm] using hty_norm
  exact (mem_cone_iff_exists_pos_smul_mem hC_convex.interior).2
    ⟨t⁻¹, inv_pos.mpr ht, ⟨t • y, hty_mem, by
      change t⁻¹ • (t • y) = y
      rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]⟩⟩

/-- If a convex set has nonempty interior and its interior generates the whole space as a convex
cone, zero is an interior point. -/
public theorem Convex.zero_mem_interior_of_cone_interior_eq_univ {C : Set E}
    (hC_convex : Convex ℝ C) (_hC_int_nonempty : (interior C).Nonempty)
    (hcone : Set.cone (interior C) = (univ : Set E)) : (0 : E) ∈ interior C := by
  apply hC_convex.interior.zero_mem_of_zero_mem_cone
  rw [hcone]
  exact mem_univ _

/-- If a convex set has nonempty interior and its convex-cone hull is dense, the convex-cone hull
of its interior is the whole space. -/
public theorem Convex.cone_interior_eq_univ_of_closure_cone_eq_univ {C : Set E}
    (hC_convex : Convex ℝ C) (hC_int_nonempty : (interior C).Nonempty)
    (hclosure : closure (Set.cone C) = (univ : Set E)) :
    Set.cone (interior C) = (univ : Set E) := by
  have hcone_convex : Convex ℝ (Set.cone C) := (ConvexCone.hull ℝ C).convex
  -- The original interior sits inside the interior of the cone.
  have hcone_int_nonempty : (interior (Set.cone C)).Nonempty :=
    hC_int_nonempty.mono (interior_mono ConvexCone.subset_hull)
  have hcone_int_univ : interior (Set.cone C) = (univ : Set E) := by
    rw [← hcone_convex.interior_closure_eq_interior_of_nonempty_interior hcone_int_nonempty,
      hclosure, interior_univ]
  have h0_cone_int : (0 : E) ∈ interior (Set.cone C) := by
    rw [hcone_int_univ]
    exact mem_univ _
  have h0C : (0 : E) ∈ C :=
    hC_convex.zero_mem_of_zero_mem_cone (interior_subset h0_cone_int)
  rw [← hC_convex.interior_cone_eq_cone_interior h0C hC_int_nonempty, hcone_int_univ]

/-- For a convex subset of a real normed space with nonempty interior, the following are
equivalent: zero belongs to its interior, the convex-cone hull of its interior is the whole space,
its convex-cone hull is the whole space, and its convex-cone hull is dense. -/
public theorem Set.zero_mem_interior_tfae_cone_interior_cone_closure_eq_univ {C : Set E}
    (hC_convex : Convex ℝ C) (hC_int_nonempty : (interior C).Nonempty) :
    List.TFAE
      [ 0 ∈ interior C,
        Set.cone (interior C) = univ,
        Set.cone C = univ,
        closure (Set.cone C) = univ ] := by
  tfae_have 1 → 2 := hC_convex.cone_interior_eq_univ_of_zero_mem_interior
  tfae_have 2 → 3 := by
    intro hcone_int
    have hsubset : Set.cone (interior C) ⊆ Set.cone C :=
      ConvexCone.hull_min fun _ hx ↦ ConvexCone.subset_hull (interior_subset hx)
    rw [hcone_int] at hsubset
    exact subset_antisymm (subset_univ _) hsubset
  tfae_have 3 → 4 := by
    intro hcone
    rw [hcone, closure_univ]
  tfae_have 4 → 2 := hC_convex.cone_interior_eq_univ_of_closure_cone_eq_univ hC_int_nonempty
  tfae_have 2 → 1 := hC_convex.zero_mem_interior_of_cone_interior_eq_univ hC_int_nonempty
  tfae_finish

end NormedSpace

section DirectionalInterior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- From an interior point, every direction admits a positive step staying in the set. -/
public theorem exists_pos_add_smul_mem_of_mem_interior {C : Set E} {z : E}
    (hz : z ∈ interior C) (y : E) :
    ∃ ε : ℝ, 0 < ε ∧ z + ε • y ∈ C := by
  have hcont : Continuous (fun t : ℝ ↦ z + t • y) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hpre : (fun t : ℝ ↦ z + t • y) ⁻¹' C ∈ nhds (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨δ / 2, half_pos hδ, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

/-- A single positive step along two directions stays inside the respective open sets
when both base points belong to those sets. -/
public theorem exists_pos_add_smul_mem_prod_of_isOpen
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : Set E} {D : Set F} (hC_open : IsOpen C) (hD_open : IsOpen D)
    {u : E} {v : F} (hu : u ∈ C) (hv : v ∈ D) (u' : E) (v' : F) :
    ∃ ρ : ℝ, 0 < ρ ∧ u + ρ • u' ∈ C ∧ v + ρ • v' ∈ D := by
  have hInterior : (u, v) ∈ interior (C ×ˢ D) := by
    rw [(hC_open.prod hD_open).interior_eq]
    exact ⟨hu, hv⟩
  obtain ⟨ρ, hρ, hStep⟩ := exists_pos_add_smul_mem_of_mem_interior hInterior (u', v')
  exact ⟨ρ, hρ, hStep.1, hStep.2⟩

/-- An interior point of a set in a real normed space is a strict convex combination of
a distinct anchor and a point obtained by extrapolating away from that anchor inside the set. -/
public theorem exists_strict_convexCombination_of_mem_interior {C : Set E} {x x₀ : E}
    (hx : x ∈ interior C) (_hxx₀ : x ≠ x₀) :
    ∃ y : E, ∃ α : ℝ, y ∈ C ∧ 0 < α ∧ α < 1 ∧ x = α • y + (1 - α) • x₀ := by
  obtain ⟨ε, hε, hy⟩ := exists_pos_add_smul_mem_of_mem_interior hx (x - x₀)
  let α : ℝ := 1 / (1 + ε)
  have hden : 0 < 1 + ε := by positivity
  refine ⟨x + ε • (x - x₀), α, hy, one_div_pos.mpr hden,
    (div_lt_one hden).2 (lt_add_of_pos_right 1 hε), ?_⟩
  have hdiff : x + ε • (x - x₀) - x₀ = (1 + ε) • (x - x₀) := by
    rw [add_smul, one_smul]
    abel
  have hscale : α * (1 + ε) = 1 := div_mul_cancel₀ 1 hden.ne'
  have hline : AffineMap.lineMap x₀ (x + ε • (x - x₀)) α = x := by
    rw [AffineMap.lineMap_apply_module', hdiff, smul_smul, hscale, one_smul, sub_add_cancel]
  simpa only [AffineMap.lineMap_apply_module, add_comm] using hline.symm

/-- In a finite-dimensional real normed space, a point is interior to a convex set
exactly when every direction admits a positive step from that point into the set. -/
public theorem Convex.mem_interior_iff_forall_exists_pos_add_smul_mem [FiniteDimensional ℝ E]
    {C : Set E} (hC : Convex ℝ C) {z : E} :
    z ∈ interior C ↔ ∀ y : E, ∃ ε : ℝ, 0 < ε ∧ z + ε • y ∈ C := by
  refine ⟨exists_pos_add_smul_mem_of_mem_interior, ?_⟩
  intro h
  obtain ⟨v, hv⟩ := hC.interior_nonempty_iff_affineSpan_eq_top.mpr
    (affineSpan_eq_top_of_forall_exists_pos_add_smul_mem h)
  obtain ⟨ε, hε, hw⟩ := h (z - v)
  exact hC.mem_interior_of_add_smul_sub_mem hv hw hε

end DirectionalInterior

/-- In a finite-dimensional Hausdorff real topological vector space, a convex set contains the
origin in its interior iff every vector has a strictly positive scalar multiple in the set. -/
public theorem section14_zero_mem_interior_iff_forall_exists_pos_smul_mem
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [FiniteDimensional ℝ E] [T2Space E]
    {C : Set E} (hCconv : Convex ℝ C) :
    (0 : E) ∈ interior C ↔ ∀ y : E, ∃ ε : ℝ, 0 < ε ∧ ε • y ∈ C := by
  classical
  let n : Nat := Module.finrank ℝ E
  let e : E ≃L[ℝ] EuclideanSpace Real (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := E) (F := EuclideanSpace Real (Fin n))
      (by
        simp [n])
  have h0 :
      (0 : E) ∈ interior C ↔ (0 : EuclideanSpace Real (Fin n)) ∈ interior (e '' C) := by
    have hpre :
        e.toHomeomorph ⁻¹' interior (e '' C) = interior C := by
      simpa [Set.preimage_image_eq C e.injective] using
        (e.toHomeomorph.preimage_interior (s := e '' C))
    constructor
    · intro h
      have : (0 : E) ∈ e.toHomeomorph ⁻¹' interior (e '' C) := by
        rw [hpre]
        exact h
      simpa [Set.mem_preimage, e.map_zero] using this
    · intro h
      have : (0 : E) ∈ e.toHomeomorph ⁻¹' interior (e '' C) := by
        simpa [Set.mem_preimage, e.map_zero] using h
      rw [← hpre]
      exact this
  have hconv_im : Convex ℝ (e '' C) := by
    simpa [Set.image_image] using hCconv.linear_image (e : E →ₗ[ℝ] EuclideanSpace Real (Fin n))
  -- Apply the directional criterion in the Euclidean model.
  have hEuclid :
      (0 : EuclideanSpace Real (Fin n)) ∈ interior (e '' C) ↔
        ∀ y : EuclideanSpace Real (Fin n), ∃ ε > (0 : Real),
          (0 : EuclideanSpace Real (Fin n)) + ε • y ∈ e '' C :=
    hconv_im.mem_interior_iff_forall_exists_pos_add_smul_mem
  have hEuclid' :
      (0 : EuclideanSpace Real (Fin n)) ∈ interior (e '' C) ↔
        ∀ y : EuclideanSpace Real (Fin n), ∃ ε > (0 : Real), ε • y ∈ e '' C := by
    simpa using hEuclid
  have hscale :
      (∀ y : EuclideanSpace Real (Fin n), ∃ ε > (0 : Real), ε • y ∈ e '' C) ↔
        (∀ y : E, ∃ ε > (0 : Real), ε • y ∈ C) := by
    constructor
    · intro h y
      rcases h (e y) with ⟨ε, hε, hmem⟩
      rcases hmem with ⟨x, hxC, hxEq⟩
      have : x = ε • y := by
        apply e.injective
        simpa [e.map_smul] using hxEq
      subst this
      exact ⟨ε, hε, hxC⟩
    · intro h y
      rcases h (e.symm y) with ⟨ε, hε, hyC⟩
      refine ⟨ε, hε, ?_⟩
      refine ⟨ε • e.symm y, hyC, ?_⟩
      simp [e.map_smul]
  constructor
  · intro h0E
    have h0F : (0 : EuclideanSpace Real (Fin n)) ∈ interior (e '' C) := (h0.1 h0E)
    have hF : ∀ y : EuclideanSpace Real (Fin n), ∃ ε > (0 : Real), ε • y ∈ e '' C :=
      (hEuclid'.1 h0F)
    simpa using (hscale.1 hF)
  · intro hE
    have hF : ∀ y : EuclideanSpace Real (Fin n), ∃ ε > (0 : Real), ε • y ∈ e '' C :=
      (hscale.2 (by simpa using hE))
    have h0F : (0 : EuclideanSpace Real (Fin n)) ∈ interior (e '' C) := hEuclid'.2 hF
    exact h0.2 h0F
