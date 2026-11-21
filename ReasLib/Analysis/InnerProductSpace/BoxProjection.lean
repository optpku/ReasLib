module

public import ReasLib.Analysis.InnerProductSpace.HyperplaneProjection
public import ReasLib.Analysis.InnerProductSpace.Halfspace
public import ReasLib.Analysis.Order.CoordinateBox
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

open WithLp

variable {ι : Type*} [Fintype ι]

/-- If the Euclidean projection of `x - μ • toLp 2 a` onto the pulled-back box lies in the
coordinate hyperplane, it equals the projection of `x` onto the pulled-back hyperplane-box
intersection. The extended-real bounds are arbitrary, and the box may be empty. -/
theorem projection_mapping_hyperplane_inter_box_eq_shifted_box
    (a : (ι → ℝ)) (b : ℝ) (l u : ι → EReal) (x : (EuclideanSpace ℝ ι)) (μ : ℝ)
    (hμ : P[((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' Box[l,u])] (x - μ • toLp 2 a) ⊆
      ((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' coordinateHyperplane a b)) :
    P[((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' (coordinateHyperplane a b ∩ Box[l,u]))] x =
      P[((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' Box[l,u])] (x - μ • toLp 2 a) := by
  by_cases hbox : (Box[l,u] : Set (ι → ℝ)).Nonempty
  · have hpreimage_nonempty :
        (((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' Box[l,u]) : Set (EuclideanSpace ℝ ι)).Nonempty :=
      preimage_box_nonempty_of_box_nonempty l u hbox
    have hpreimage_closed :
        IsClosed (((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' Box[l,u]) : Set (EuclideanSpace ℝ ι)) := by
      -- Closedness is preserved under the continuous coordinate-view map `ofLp`.
      exact
        (isClosed_box l u).preimage
          (PiLp.continuous_ofLp (p := (2 : ENNReal)) (β := fun _ : ι ↦ ℝ))
    have hproj_nonempty :
        (P[((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' Box[l,u])] (x - μ • toLp 2 a)).Nonempty :=
      projection_mapping_nonempty_of_nonempty_isClosed
        (((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' Box[l,u]))
        hpreimage_nonempty hpreimage_closed (x - μ • toLp 2 a)
    -- The shifted box projection is nonempty, so the coordinate hyperplane transport theorem
    -- applies directly.
    exact
      projection_mapping_coordinateHyperplane_inter_eq_shifted
        a b (Box[l,u]) x μ hproj_nonempty hμ
  · have hbox_empty : (Box[l,u] : Set (ι → ℝ)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hbox
    -- If the box is empty, both the box and the hyperplane-box intersection have empty
    -- projection owners after pullback.
    ext y
    simp [projection_mapping, hbox_empty]

/-- If every point in the projection of `x` onto the coordinate box `Box[l,u]` lies in
`coordinateHalfSpace a b`, then intersecting the box with that half-space leaves the
projection set unchanged. The statement includes the empty-box case. -/
theorem projection_mapping_inter_box_eq_of_subset
    {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (b : ℝ) (l u : ι → EReal)
    (x : ι → ℝ)
    (hfeas : P[Box[l,u]] x ⊆ coordinateHalfSpace a b) :
    P[(coordinateHalfSpace a b ∩ Box[l,u])] x =
      P[Box[l,u]] x := by
  by_cases hbox : (Box[l,u] : Set (ι → ℝ)).Nonempty
  ·
    -- Local instance justification (proof-local temporary data): finite-dimensional properness is needed only for this existence proof.
    letI : ProperSpace (ι → ℝ) := FiniteDimensional.proper ℝ (ι → ℝ)
    have hproj_nonempty : (P[Box[l,u]] x).Nonempty :=
      projection_mapping_nonempty_of_nonempty_isClosed (Box[l,u]) hbox (isClosed_box l u) x
    simpa [Set.inter_comm] using
      projection_mapping_inter_eq_of_projection_mapping_subset
        (Box[l,u]) (coordinateHalfSpace a b) x hproj_nonempty hfeas
  · have hbox_empty : (Box[l,u] : Set (ι → ℝ)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hbox
    simp [hbox_empty]
