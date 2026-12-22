/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Collar

open scoped Manifold ContDiff Topology

noncomputable section

attribute [local instance] Classical.propDecidable

namespace DifferentialGeometry.Topology

namespace ConnectedSumQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
  {n : ℕ}

variable (c : BallChart n I M) (d : BallChart n J N)
  (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

section DefaultPoint

variable (hn : 0 < n)

def spherePoint : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩

theorem norm_spherePoint : ‖(spherePoint hn : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp [spherePoint]

/-- A point in the punctured manifold, available without choosing a side. -/
def puncturedDefault : c.Punctured :=
  c.radialMap (spherePoint hn) (3 / 2) ⟨by norm_num, by norm_num⟩

theorem puncturedDefault_val :
    (puncturedDefault c hn : M) = c.chart ((3 / 2 : ℝ) • (spherePoint hn : EuclideanSpace ℝ (Fin n))) :=
  BallChart.radialMap_val c (spherePoint hn) (3 / 2) _

theorem puncturedDefault_mem_interior [T2Space M] : (puncturedDefault c hn : M) ∈ (c.interior : Set M) := by
  change (puncturedDefault c hn : M) ∉ c.chart '' Metric.closedBall 0 1
  rw [puncturedDefault_val]
  rintro ⟨y, hy, heq⟩
  have hy1 : ‖y‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hsource : (3 / 2 : ℝ) • (spherePoint hn : EuclideanSpace ℝ (Fin n)) ∈ c.chart.source :=
    c.closedBall_subset_source (by
      rw [Metric.mem_closedBall, dist_zero_right,
        BallChart.norm_radial (spherePoint hn) (by norm_num)]
      norm_num)
  have hyz : y = (3 / 2 : ℝ) • (spherePoint hn : EuclideanSpace ℝ (Fin n)) :=
    c.chart.toPartialEquiv.injOn (c.closedBall_one_subset_source hy) hsource heq
  have hnorm : ‖y‖ = 3 / 2 := by
    rw [hyz, BallChart.norm_radial (spherePoint hn) (by norm_num)]
  linarith

end DefaultPoint

/-! The local construction up to the inclusion into the quotient works for either side. -/

section PuncturedChart

variable [T2Space M]

/-- The portion of the punctured manifold in the source of the chart. -/
def puncturedRegion (f : OpenPartialHomeomorph M H) : Set c.Punctured :=
  Subtype.val ⁻¹' (f.source ∩ (c.interior : Set M))

@[simp]
theorem mem_puncturedRegion (f : OpenPartialHomeomorph M H) (p : c.Punctured) :
    p ∈ puncturedRegion c f ↔ (p : M) ∈ f.source ∧ (p : M) ∈ (c.interior : Set M) :=
  Iff.rfl

theorem isOpen_puncturedRegion (f : OpenPartialHomeomorph M H) : IsOpen (puncturedRegion c f) :=
  (f.open_source.inter c.interior.isOpen).preimage continuous_subtype_val

theorem puncturedRegion_disjoint_seam (f : OpenPartialHomeomorph M H) :
    ∀ z, c.boundaryMap z ∉ puncturedRegion c f := by
  intro z hp
  have hmem : (c.boundaryMap z : M) ∈ c.chart '' Metric.closedBall 0 1 :=
    ⟨(z : EuclideanSpace ℝ (Fin n)),
      by simp [Metric.mem_closedBall],
      rfl⟩
  exact (BallChart.mem_interior (c := c)).mp hp.2 hmem

/-- The part of the coordinate domain mapping into the interior. -/
def interiorChartSource (f : OpenPartialHomeomorph M H) : Set H :=
  f '' (f.source ∩ (c.interior : Set M))

theorem mem_interiorChartSource (f : OpenPartialHomeomorph M H) (y : H) :
    y ∈ interiorChartSource c f ↔ y ∈ f.target ∧ f.symm y ∈ (c.interior : Set M) := by
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨f.map_source hx1, ?_⟩
    rwa [f.left_inv hx1]
  · rintro ⟨hy, hys⟩
    exact ⟨f.symm y, ⟨f.map_target hy, hys⟩, f.right_inv hy⟩

theorem isOpen_interiorChartSource (f : OpenPartialHomeomorph M H) :
    IsOpen (interiorChartSource c f) :=
  f.isOpen_image_of_subset_source (f.open_source.inter c.interior.isOpen) Set.inter_subset_left

theorem interiorChartSource_subset_target (f : OpenPartialHomeomorph M H) :
    interiorChartSource c f ⊆ f.target :=
  fun _ hy => ((mem_interiorChartSource c f _).mp hy).1

theorem symm_mem_of_mem_interiorChartSource (f : OpenPartialHomeomorph M H) (y : H)
    (hy : y ∈ interiorChartSource c f) :
    f.symm y ∈ f.source ∩ (c.interior : Set M) := by
  obtain ⟨x, ⟨hx1, hx2⟩, hxy⟩ := hy
  rw [← hxy, f.left_inv hx1]
  exact ⟨hx1, hx2⟩

/-- The inverse chart extended by the chosen default outside its source. -/
def puncturedCoord (hn : 0 < n) (f : OpenPartialHomeomorph M H) (y : H) : c.Punctured :=
  if h : y ∈ interiorChartSource c f then
    ⟨f.symm y, fun hmem =>
      (BallChart.mem_interior (c := c)).mp (symm_mem_of_mem_interiorChartSource c f y h).2
        (Set.image_mono Metric.ball_subset_closedBall hmem)⟩
  else puncturedDefault c hn

theorem puncturedCoord_val_of_mem (hn : 0 < n) (f : OpenPartialHomeomorph M H) (y : H)
    (hy : y ∈ interiorChartSource c f) : (puncturedCoord c hn f y : M) = f.symm y := by
  rw [puncturedCoord, dite_eq_left hy]

theorem puncturedCoord_mem_puncturedRegion (hn : 0 < n) (f : OpenPartialHomeomorph M H) (y : H)
    (hy : y ∈ interiorChartSource c f) : puncturedCoord c hn f y ∈ puncturedRegion c f := by
  rw [mem_puncturedRegion]
  obtain ⟨h1, h2⟩ := symm_mem_of_mem_interiorChartSource c f y hy
  exact ⟨by rw [puncturedCoord_val_of_mem c hn f y hy]; exact h1,
    by rw [puncturedCoord_val_of_mem c hn f y hy]; exact h2⟩

/-- The inverse chart on its actual coordinate domain. -/
def puncturedSubtypeMap (f : OpenPartialHomeomorph M H) :
    ↥(interiorChartSource c f) → c.Punctured :=
  fun y => ⟨f.symm (y : H), fun hmem =>
    (BallChart.mem_interior (c := c)).mp
      (symm_mem_of_mem_interiorChartSource c f (y : H) y.2).2
      (Set.image_mono Metric.ball_subset_closedBall hmem)⟩

theorem puncturedSubtypeMap_val (f : OpenPartialHomeomorph M H) (y : ↥(interiorChartSource c f)) :
    (puncturedSubtypeMap c f y : M) = f.symm (y : H) := rfl

theorem puncturedCoord_eq_puncturedSubtypeMap (hn : 0 < n) (f : OpenPartialHomeomorph M H)
    (y : ↥(interiorChartSource c f)) :
    puncturedCoord c hn f (y : H) = puncturedSubtypeMap c f y :=
  Subtype.ext (puncturedCoord_val_of_mem c hn f (y : H) y.2)

theorem puncturedSubtypeMap_continuous (f : OpenPartialHomeomorph M H) :
    Continuous (puncturedSubtypeMap c f) := by
  have hbase : Continuous fun y : ↥(interiorChartSource c f) => f.symm (y : H) :=
    f.continuousOn_symm.comp_continuous continuous_subtype_val
      (fun y => interiorChartSource_subset_target c f y.2)
  exact hbase.subtype_mk _

theorem puncturedSubtypeMap_image_subset (f : OpenPartialHomeomorph M H)
    (V : Set ↥(interiorChartSource c f)) : puncturedSubtypeMap c f '' V ⊆ puncturedRegion c f := by
  rintro p ⟨y, -, rfl⟩
  rw [mem_puncturedRegion]
  exact symm_mem_of_mem_interiorChartSource c f (y : H) y.2

theorem isOpen_puncturedSubtypeMap_image (f : OpenPartialHomeomorph M H)
    {V : Set ↥(interiorChartSource c f)} (hV : IsOpen V) :
    IsOpen (puncturedSubtypeMap c f '' V) := by
  have hVopen : IsOpen ((Subtype.val : ↥(interiorChartSource c f) → H) '' V) :=
    (isOpen_interiorChartSource c f).isOpenEmbedding_subtypeVal.isOpenMap V hV
  have hW : IsOpen (f.symm '' ((Subtype.val : ↥(interiorChartSource c f) → H) '' V)) :=
    f.isOpen_image_symm_of_subset_target hVopen (by
      rintro z ⟨y, -, rfl⟩
      exact interiorChartSource_subset_target c f y.2)
  have heq : puncturedSubtypeMap c f '' V =
      Subtype.val ⁻¹' (f.symm '' ((Subtype.val : ↥(interiorChartSource c f) → H) '' V)) := by
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(y : H), ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨y, hy, rfl⟩, hzy⟩
      exact ⟨y, hy, Subtype.ext hzy⟩
  rw [heq]
  exact hW.preimage continuous_subtype_val

end PuncturedChart

section Left

variable [T2Space M]

def leftTarget (f : OpenPartialHomeomorph M H) : Set (ConnectedSumQuotient c d a) :=
  inl c d a '' puncturedRegion c f

theorem mem_leftTarget (f : OpenPartialHomeomorph M H) (x : ConnectedSumQuotient c d a) :
    x ∈ leftTarget c d a f ↔ ∃ p : c.Punctured, p ∈ puncturedRegion c f ∧ inl c d a p = x :=
  Iff.rfl

theorem isOpen_leftTarget (f : OpenPartialHomeomorph M H) : IsOpen (leftTarget c d a f) :=
  isOpen_image_inl c d a (isOpen_puncturedRegion c f) (puncturedRegion_disjoint_seam c f)

def leftToFun (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    H → ConnectedSumQuotient c d a :=
  fun y => inl c d a (puncturedCoord c hn f y)

theorem leftToFun_comp_subtype_val (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    leftToFun c d a hn f ∘ (Subtype.val : ↥(interiorChartSource c f) → H) =
      inl c d a ∘ puncturedSubtypeMap c f := by
  funext y
  exact congrArg (inl c d a) (puncturedCoord_eq_puncturedSubtypeMap c hn f y)

theorem leftToFun_continuousOn (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    ContinuousOn (leftToFun c d a hn f) (interiorChartSource c f) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((continuous_inl c d a).comp (puncturedSubtypeMap_continuous c f)).congr fun y => ?_
  exact congrArg (inl c d a) (puncturedCoord_eq_puncturedSubtypeMap c hn f y).symm

theorem leftToFun_openMap (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    IsOpenMap ((interiorChartSource c f).domRestrict (leftToFun c d a hn f)) := by
  intro V hV
  have himg : (interiorChartSource c f).domRestrict (leftToFun c d a hn f) '' V =
      leftToFun c d a hn f '' ((Subtype.val : ↥(interiorChartSource c f) → H) '' V) := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨(y : H), ⟨y, hy, rfl⟩, hxy⟩
    · rintro ⟨y, ⟨y', hy', hyy'⟩, hxy⟩
      refine ⟨y', hy', ?_⟩
      change leftToFun c d a hn f (y' : H) = x
      rw [hyy']
      exact hxy
  rw [himg]
  rw [← Set.image_comp, leftToFun_comp_subtype_val c d a hn f, Set.image_comp]
  refine isOpen_image_inl c d a (isOpen_puncturedSubtypeMap_image c f hV) ?_
  exact fun z hz => puncturedRegion_disjoint_seam c f z (puncturedSubtypeMap_image_subset c f V hz)

theorem leftTargetExists (f : OpenPartialHomeomorph M H) (x : ConnectedSumQuotient c d a)
    (hx : x ∈ leftTarget c d a f) :
    ∃ p : c.Punctured, p ∈ puncturedRegion c f ∧ inl c d a p = x :=
  (mem_leftTarget c d a f x).mp hx

def leftWitness (f : OpenPartialHomeomorph M H) (x : ConnectedSumQuotient c d a)
    (hx : x ∈ leftTarget c d a f) : c.Punctured :=
  Classical.choose (leftTargetExists c d a f x hx)

theorem leftWitness_mem (f : OpenPartialHomeomorph M H) (x : ConnectedSumQuotient c d a)
    (hx : x ∈ leftTarget c d a f) : leftWitness c d a f x hx ∈ puncturedRegion c f :=
  (Classical.choose_spec (leftTargetExists c d a f x hx)).1

theorem inl_leftWitness (f : OpenPartialHomeomorph M H) (x : ConnectedSumQuotient c d a)
    (hx : x ∈ leftTarget c d a f) : inl c d a (leftWitness c d a f x hx) = x :=
  (Classical.choose_spec (leftTargetExists c d a f x hx)).2

variable [Nonempty H]

def leftInvFun (f : OpenPartialHomeomorph M H) :
    ConnectedSumQuotient c d a → H :=
  fun x => if h : x ∈ leftTarget c d a f then
    f ((leftWitness c d a f x h : c.Punctured) : M) else Classical.arbitrary H

theorem leftInvFun_of_mem (f : OpenPartialHomeomorph M H) (x : ConnectedSumQuotient c d a)
    (hx : x ∈ leftTarget c d a f) :
    leftInvFun c d a f x = f ((leftWitness c d a f x hx : c.Punctured) : M) := by
  rw [leftInvFun, dite_eq_left hx]

def leftPartialEquiv (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    PartialEquiv H (ConnectedSumQuotient c d a) where
  toFun := leftToFun c d a hn f
  invFun := leftInvFun c d a f
  source := interiorChartSource c f
  target := leftTarget c d a f
  map_source' := by
    intro y hy
    exact ⟨puncturedCoord c hn f y, puncturedCoord_mem_puncturedRegion c hn f y hy, rfl⟩
  map_target' := by
    intro x hx
    rw [leftInvFun_of_mem c d a f x hx]
    exact ⟨(leftWitness c d a f x hx : c.Punctured),
      leftWitness_mem c d a f x hx, rfl⟩
  left_inv' := by
    intro y hy
    have hx : leftToFun c d a hn f y ∈ leftTarget c d a f :=
      ⟨puncturedCoord c hn f y, puncturedCoord_mem_puncturedRegion c hn f y hy, rfl⟩
    rw [leftInvFun_of_mem c d a f _ hx]
    have hchoose : (leftWitness c d a f (leftToFun c d a hn f y) hx : c.Punctured) =
        puncturedCoord c hn f y :=
      inl_injective c d a (inl_leftWitness c d a f _ hx)
    rw [hchoose, puncturedCoord_val_of_mem c hn f y hy]
    exact f.right_inv (interiorChartSource_subset_target c f hy)
  right_inv' := by
    intro x hx
    rw [leftInvFun_of_mem c d a f x hx]
    set p := leftWitness c d a f x hx
    have hp : p ∈ puncturedRegion c f := leftWitness_mem c d a f x hx
    have hpx : inl c d a p = x := inl_leftWitness c d a f x hx
    have hsrc : f (p : M) ∈ interiorChartSource c f :=
      ⟨(p : M), ⟨hp.1, hp.2⟩, rfl⟩
    have hcoord : puncturedCoord c hn f (f (p : M)) = p := by
      apply Subtype.ext
      rw [puncturedCoord_val_of_mem c hn f (f (p : M)) hsrc, f.left_inv hp.1]
    rw [leftToFun, hcoord]
    exact hpx

def leftChart (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    OpenPartialHomeomorph H (ConnectedSumQuotient c d a) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (leftPartialEquiv c d a hn f)
    (leftToFun_continuousOn c d a hn f) (leftToFun_openMap c d a hn f)
    (isOpen_interiorChartSource c f)

@[simp]
theorem leftChart_source (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    (leftChart c d a hn f).source = interiorChartSource c f := rfl

@[simp]
theorem leftChart_target (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    (leftChart c d a hn f).target = leftTarget c d a f := rfl

@[simp]
theorem leftChart_apply (hn : 0 < n) (f : OpenPartialHomeomorph M H) (y : H) :
    leftChart c d a hn f y = inl c d a (puncturedCoord c hn f y) := rfl

theorem leftChart_symm_apply_inl (hn : 0 < n) (f : OpenPartialHomeomorph M H)
    {p : c.Punctured} (hp : p ∈ puncturedRegion c f) :
    (leftChart c d a hn f).symm (inl c d a p) = f (p : M) := by
  have hx : inl c d a p ∈ leftTarget c d a f := ⟨p, hp, rfl⟩
  change leftInvFun c d a f (inl c d a p) = f (p : M)
  rw [leftInvFun_of_mem c d a f (inl c d a p) hx]
  have hchoose : (leftWitness c d a f (inl c d a p) hx : c.Punctured) = p :=
    inl_injective c d a (inl_leftWitness c d a f (inl c d a p) hx)
  rw [hchoose]

theorem mem_leftChart_target_of_mem_source (hn : 0 < n) (f : OpenPartialHomeomorph M H)
    {u : c.interior} (hu : (u : M) ∈ f.source) :
    inl c d a (c.interiorToPunctured u) ∈ (leftChart c d a hn f).target := by
  have hmem : f (u : M) ∈ interiorChartSource c f := ⟨(u : M), ⟨hu, u.2⟩, rfl⟩
  rw [leftChart_target]
  refine ⟨puncturedCoord c hn f (f (u : M)), puncturedCoord_mem_puncturedRegion c hn f _ hmem, ?_⟩
  refine congrArg (inl c d a) (Subtype.ext ?_)
  rw [puncturedCoord_val_of_mem c hn f (f (u : M)) hmem, f.left_inv hu]
  exact (BallChart.interiorToPunctured_val c u).symm

theorem exists_leftChart_mem_target_of_interior (hn : 0 < n) (u : c.interior) :
    ∃ f : OpenPartialHomeomorph M H, f ∈ atlas H M ∧
      inl c d a (c.interiorToPunctured u) ∈ (leftChart c d a hn f).target :=
  ⟨chartAt H (u : M), chart_mem_atlas H _, mem_leftChart_target_of_mem_source c d a hn _
    (mem_chart_source H (u : M))⟩

end Left

section Right

variable [T2Space N]

def rightTarget (g : OpenPartialHomeomorph N K) : Set (ConnectedSumQuotient c d a) :=
  inr c d a '' puncturedRegion d g

theorem mem_rightTarget (g : OpenPartialHomeomorph N K) (x : ConnectedSumQuotient c d a) :
    x ∈ rightTarget c d a g ↔ ∃ q : d.Punctured, q ∈ puncturedRegion d g ∧ inr c d a q = x :=
  Iff.rfl

theorem isOpen_rightTarget (g : OpenPartialHomeomorph N K) : IsOpen (rightTarget c d a g) :=
  isOpen_image_inr c d a (isOpen_puncturedRegion d g) (puncturedRegion_disjoint_seam d g)

def rightToFun (hn : 0 < n) (g : OpenPartialHomeomorph N K) :
    K → ConnectedSumQuotient c d a :=
  fun z => inr c d a (puncturedCoord d hn g z)

theorem rightToFun_comp_subtype_val (hn : 0 < n) (g : OpenPartialHomeomorph N K) :
    rightToFun c d a hn g ∘ (Subtype.val : ↥(interiorChartSource d g) → K) =
      inr c d a ∘ puncturedSubtypeMap d g := by
  funext z
  exact congrArg (inr c d a) (puncturedCoord_eq_puncturedSubtypeMap d hn g z)

theorem rightToFun_continuousOn (hn : 0 < n) (g : OpenPartialHomeomorph N K) :
    ContinuousOn (rightToFun c d a hn g) (interiorChartSource d g) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((continuous_inr c d a).comp (puncturedSubtypeMap_continuous d g)).congr fun z => ?_
  exact congrArg (inr c d a) (puncturedCoord_eq_puncturedSubtypeMap d hn g z).symm

theorem rightToFun_openMap (hn : 0 < n) (g : OpenPartialHomeomorph N K) :
    IsOpenMap ((interiorChartSource d g).domRestrict (rightToFun c d a hn g)) := by
  intro V hV
  have himg : (interiorChartSource d g).domRestrict (rightToFun c d a hn g) '' V =
      rightToFun c d a hn g '' ((Subtype.val : ↥(interiorChartSource d g) → K) '' V) := by
    ext x
    constructor
    · rintro ⟨z, hz, hxz⟩
      exact ⟨(z : K), ⟨z, hz, rfl⟩, hxz⟩
    · rintro ⟨w, ⟨z, hz, hzw⟩, hwx⟩
      refine ⟨z, hz, ?_⟩
      change rightToFun c d a hn g (z : K) = x
      rw [hzw]
      exact hwx
  rw [himg]
  rw [← Set.image_comp, rightToFun_comp_subtype_val c d a hn g, Set.image_comp]
  refine isOpen_image_inr c d a (isOpen_puncturedSubtypeMap_image d g hV) ?_
  exact fun z hz => puncturedRegion_disjoint_seam d g z (puncturedSubtypeMap_image_subset d g V hz)

theorem rightTargetExists (g : OpenPartialHomeomorph N K) (x : ConnectedSumQuotient c d a)
    (hx : x ∈ rightTarget c d a g) :
    ∃ q : d.Punctured, q ∈ puncturedRegion d g ∧ inr c d a q = x :=
  (mem_rightTarget c d a g x).mp hx

def rightWitness (g : OpenPartialHomeomorph N K) (x : ConnectedSumQuotient c d a)
    (hx : x ∈ rightTarget c d a g) : d.Punctured :=
  Classical.choose (rightTargetExists c d a g x hx)

theorem rightWitness_mem (g : OpenPartialHomeomorph N K) (x : ConnectedSumQuotient c d a)
    (hx : x ∈ rightTarget c d a g) : rightWitness c d a g x hx ∈ puncturedRegion d g :=
  (Classical.choose_spec (rightTargetExists c d a g x hx)).1

theorem inr_rightWitness (g : OpenPartialHomeomorph N K) (x : ConnectedSumQuotient c d a)
    (hx : x ∈ rightTarget c d a g) : inr c d a (rightWitness c d a g x hx) = x :=
  (Classical.choose_spec (rightTargetExists c d a g x hx)).2

variable [Nonempty K]

def rightInvFun (g : OpenPartialHomeomorph N K) :
    ConnectedSumQuotient c d a → K :=
  fun x => if h : x ∈ rightTarget c d a g then
    g ((rightWitness c d a g x h : d.Punctured) : N) else Classical.arbitrary K

theorem rightInvFun_of_mem (g : OpenPartialHomeomorph N K) (x : ConnectedSumQuotient c d a)
    (hx : x ∈ rightTarget c d a g) :
    rightInvFun c d a g x = g ((rightWitness c d a g x hx : d.Punctured) : N) := by
  rw [rightInvFun, dite_eq_left hx]

def rightPartialEquiv (hn : 0 < n) (g : OpenPartialHomeomorph N K) :
    PartialEquiv K (ConnectedSumQuotient c d a) where
  toFun := rightToFun c d a hn g
  invFun := rightInvFun c d a g
  source := interiorChartSource d g
  target := rightTarget c d a g
  map_source' := by
    intro z hz
    exact ⟨puncturedCoord d hn g z, puncturedCoord_mem_puncturedRegion d hn g z hz, rfl⟩
  map_target' := by
    intro x hx
    rw [rightInvFun_of_mem c d a g x hx]
    exact ⟨(rightWitness c d a g x hx : d.Punctured),
      rightWitness_mem c d a g x hx, rfl⟩
  left_inv' := by
    intro z hz
    have hx : rightToFun c d a hn g z ∈ rightTarget c d a g :=
      ⟨puncturedCoord d hn g z, puncturedCoord_mem_puncturedRegion d hn g z hz, rfl⟩
    rw [rightInvFun_of_mem c d a g _ hx]
    have hchoose : (rightWitness c d a g (rightToFun c d a hn g z) hx : d.Punctured) =
        puncturedCoord d hn g z :=
      inr_injective c d a (inr_rightWitness c d a g _ hx)
    rw [hchoose, puncturedCoord_val_of_mem d hn g z hz]
    exact g.right_inv (interiorChartSource_subset_target d g hz)
  right_inv' := by
    intro x hx
    rw [rightInvFun_of_mem c d a g x hx]
    set q := rightWitness c d a g x hx
    have hq : q ∈ puncturedRegion d g := rightWitness_mem c d a g x hx
    have hqx : inr c d a q = x := inr_rightWitness c d a g x hx
    have hsrc : g (q : N) ∈ interiorChartSource d g := ⟨(q : N), ⟨hq.1, hq.2⟩, rfl⟩
    have hcoord : puncturedCoord d hn g (g (q : N)) = q := by
      apply Subtype.ext
      rw [puncturedCoord_val_of_mem d hn g (g (q : N)) hsrc, g.left_inv hq.1]
    rw [rightToFun, hcoord]
    exact hqx

def rightChart (hn : 0 < n) (g : OpenPartialHomeomorph N K) :
    OpenPartialHomeomorph K (ConnectedSumQuotient c d a) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (rightPartialEquiv c d a hn g)
    (rightToFun_continuousOn c d a hn g) (rightToFun_openMap c d a hn g)
    (isOpen_interiorChartSource d g)

@[simp]
theorem rightChart_source (hn : 0 < n) (g : OpenPartialHomeomorph N K) :
    (rightChart c d a hn g).source = interiorChartSource d g := rfl

@[simp]
theorem rightChart_target (hn : 0 < n) (g : OpenPartialHomeomorph N K) :
    (rightChart c d a hn g).target = rightTarget c d a g := rfl

@[simp]
theorem rightChart_apply (hn : 0 < n) (g : OpenPartialHomeomorph N K) (z : K) :
    rightChart c d a hn g z = inr c d a (puncturedCoord d hn g z) := rfl

theorem rightChart_symm_apply_inr (hn : 0 < n) (g : OpenPartialHomeomorph N K)
    {q : d.Punctured} (hq : q ∈ puncturedRegion d g) :
    (rightChart c d a hn g).symm (inr c d a q) = g (q : N) := by
  have hx : inr c d a q ∈ rightTarget c d a g := ⟨q, hq, rfl⟩
  change rightInvFun c d a g (inr c d a q) = g (q : N)
  rw [rightInvFun_of_mem c d a g (inr c d a q) hx]
  have hchoose : (rightWitness c d a g (inr c d a q) hx : d.Punctured) = q :=
    inr_injective c d a (inr_rightWitness c d a g (inr c d a q) hx)
  rw [hchoose]

theorem mem_rightChart_target_of_mem_source (hn : 0 < n) (g : OpenPartialHomeomorph N K)
    {v : d.interior} (hv : (v : N) ∈ g.source) :
    inr c d a (d.interiorToPunctured v) ∈ (rightChart c d a hn g).target := by
  have hmem : g (v : N) ∈ interiorChartSource d g := ⟨(v : N), ⟨hv, v.2⟩, rfl⟩
  rw [rightChart_target]
  refine ⟨puncturedCoord d hn g (g (v : N)), puncturedCoord_mem_puncturedRegion d hn g _ hmem, ?_⟩
  refine congrArg (inr c d a) (Subtype.ext ?_)
  rw [puncturedCoord_val_of_mem d hn g (g (v : N)) hmem, g.left_inv hv]
  exact (BallChart.interiorToPunctured_val d v).symm

theorem exists_rightChart_mem_target_of_interior (hn : 0 < n) (v : d.interior) :
    ∃ g : OpenPartialHomeomorph N K, g ∈ atlas K N ∧
      inr c d a (d.interiorToPunctured v) ∈ (rightChart c d a hn g).target :=
  ⟨chartAt K (v : N), chart_mem_atlas K _, mem_rightChart_target_of_mem_source c d a hn _
    (mem_chart_source K (v : N))⟩

end Right

section CoverageAll

variable [T2Space M] [T2Space N] [Nonempty H] [Nonempty K]

theorem exists_chart_mem_target_of_mem_interior (hn : 0 < n) (x : ConnectedSumQuotient c d a)
    (hx : (∃ u : c.interior, inl c d a (c.interiorToPunctured u) = x) ∨
      (∃ v : d.interior, inr c d a (d.interiorToPunctured v) = x)) :
    (∃ f : OpenPartialHomeomorph M H, f ∈ atlas H M ∧ x ∈ (leftChart c d a hn f).target) ∨
      ∃ g : OpenPartialHomeomorph N K, g ∈ atlas K N ∧ x ∈ (rightChart c d a hn g).target := by
  rcases hx with ⟨u, rfl⟩ | ⟨v, rfl⟩
  · exact Or.inl (exists_leftChart_mem_target_of_interior c d a hn u)
  · exact Or.inr (exists_rightChart_mem_target_of_interior c d a hn v)

end CoverageAll

section CoverageLeft

variable [T2Space M] [Nonempty H]

theorem leftChart_target_subset_interiorLeft (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    (leftChart c d a hn f).target ⊆
      inl c d a '' (c.interiorToPunctured '' Set.univ) := by
  intro x hx
  rw [leftChart_target] at hx
  obtain ⟨p, hp, rfl⟩ := (mem_leftTarget c d a f x).mp hx
  refine ⟨c.interiorToPunctured ⟨(p : M), hp.2⟩,
    ⟨⟨(p : M), hp.2⟩, Set.mem_univ _, rfl⟩, ?_⟩
  exact congrArg (inl c d a) (Subtype.ext rfl)

end CoverageLeft

section ChartOnManifold

variable [T2Space M] [Nonempty H]

def leftChartOnManifold (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    OpenPartialHomeomorph M (ConnectedSumQuotient c d a) :=
  f.trans (leftChart c d a hn f)

theorem leftChartOnManifold_source (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    (leftChartOnManifold c d a hn f).source = f.source ∩ (c.interior : Set M) := by
  rw [leftChartOnManifold, OpenPartialHomeomorph.trans_source]
  ext x
  constructor
  · rintro ⟨hx1, hx2⟩
    refine ⟨hx1, ?_⟩
    obtain ⟨-, hxs⟩ := (mem_interiorChartSource c f (f x)).mp hx2
    simpa [f.left_inv hx1] using hxs
  · rintro ⟨hx1, hx2⟩
    exact ⟨hx1, (mem_interiorChartSource c f (f x)).mpr
      ⟨f.map_source hx1, by simpa [f.left_inv hx1] using hx2⟩⟩

theorem leftChartOnManifold_apply (hn : 0 < n) (f : OpenPartialHomeomorph M H) {x : M}
    (hx : x ∈ f.source ∩ (c.interior : Set M)) :
    leftChartOnManifold c d a hn f x =
      inl c d a (c.interiorToPunctured ⟨x, hx.2⟩) := by
  have hsrc : f x ∈ interiorChartSource c f := ⟨x, hx, rfl⟩
  rw [leftChartOnManifold, OpenPartialHomeomorph.trans_apply, leftChart_apply]
  refine congrArg (inl c d a) (Subtype.ext ?_)
  rw [puncturedCoord_val_of_mem c hn f (f x) hsrc, f.left_inv hx.1]
  rfl

end ChartOnManifold

section CoverageRight

variable [T2Space N] [Nonempty K]

theorem rightChart_target_subset_interiorRight (hn : 0 < n) (g : OpenPartialHomeomorph N K) :
    (rightChart c d a hn g).target ⊆
      inr c d a '' (d.interiorToPunctured '' Set.univ) := by
  intro x hx
  rw [rightChart_target] at hx
  obtain ⟨q, hq, rfl⟩ := (mem_rightTarget c d a g x).mp hx
  refine ⟨d.interiorToPunctured ⟨(q : N), hq.2⟩,
    ⟨⟨(q : N), hq.2⟩, Set.mem_univ _, rfl⟩, ?_⟩
  exact congrArg (inr c d a) (Subtype.ext rfl)

end CoverageRight

section DisjointTargets

variable [T2Space M] [T2Space N]

theorem disjoint_leftTarget_rightTarget (f : OpenPartialHomeomorph M H)
    (g : OpenPartialHomeomorph N K) :
    Disjoint (leftTarget c d a f) (rightTarget c d a g) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨p, hp, rfl⟩ := (mem_leftTarget c d a f x).mp hx
  obtain ⟨q, hq, hqeq⟩ := (mem_rightTarget c d a g (inl c d a p)).mp hx'
  obtain ⟨z, hz, -⟩ := (inl_eq_inr_iff c d a p q).mp hqeq.symm
  exact puncturedRegion_disjoint_seam c f z (hz ▸ hp)

end DisjointTargets

section DisjointTargetsCharts

variable [T2Space M] [T2Space N] [Nonempty H] [Nonempty K]

theorem leftChart_trans_rightChart_source_eq_empty (hn : 0 < n)
    (f : OpenPartialHomeomorph M H) (g : OpenPartialHomeomorph N K) :
    ((leftChart c d a hn f).trans (rightChart c d a hn g).symm).source = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem, OpenPartialHomeomorph.trans_source]
  rintro y ⟨hy1, hy2⟩
  exact (Set.disjoint_left.mp (disjoint_leftTarget_rightTarget c d a f g))
    ((leftChart c d a hn f).map_source hy1) (by simpa using hy2)

theorem rightChart_trans_leftChart_source_eq_empty (hn : 0 < n)
    (g : OpenPartialHomeomorph N K) (f : OpenPartialHomeomorph M H) :
    ((rightChart c d a hn g).trans (leftChart c d a hn f).symm).source = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem, OpenPartialHomeomorph.trans_source]
  rintro y ⟨hy1, hy2⟩
  exact (Set.disjoint_left.mp (disjoint_leftTarget_rightTarget c d a f g).symm)
    ((rightChart c d a hn g).map_source hy1) (by simpa using hy2)

end DisjointTargetsCharts

section Transition

variable [T2Space M] [Nonempty H]

theorem leftChart_trans_apply_eq (hn : 0 < n) (f g : OpenPartialHomeomorph M H) {y : H}
    (hy : y ∈ ((leftChart c d a hn f).trans (leftChart c d a hn g).symm).source) :
    ((leftChart c d a hn f).trans (leftChart c d a hn g).symm) y = g (f.symm y) := by
  rw [OpenPartialHomeomorph.trans_source] at hy
  have hy1 : y ∈ (leftChart c d a hn f).source := hy.1
  have hy2 : (leftChart c d a hn f) y ∈ (leftChart c d a hn g).target := by
    simpa using hy.2
  have hcoord : puncturedCoord c hn f y ∈ puncturedRegion c g := by
    obtain ⟨q, hq, hqeq⟩ := (mem_leftTarget c d a g ((leftChart c d a hn f) y)).mp hy2
    have hq' : q = puncturedCoord c hn f y := by
      apply inl_injective c d a
      rw [hqeq, leftChart_apply c d a hn f]
    rwa [hq'] at hq
  rw [OpenPartialHomeomorph.trans_apply, leftChart_apply c d a hn f,
    leftChart_symm_apply_inl c d a hn g hcoord]
  exact congrArg g (puncturedCoord_val_of_mem c hn f y hy1)

theorem leftChart_trans_source_subset (hn : 0 < n) (f g : OpenPartialHomeomorph M H) :
    ((leftChart c d a hn f).trans (leftChart c d a hn g).symm).source ⊆
      (f.symm.trans g).source := by
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
  rintro y ⟨hy1, hy2⟩
  have hy2' : (leftChart c d a hn f) y ∈ (leftChart c d a hn g).target := by
    simpa using hy2
  refine ⟨interiorChartSource_subset_target c f hy1, ?_⟩
  obtain ⟨q, hq, hqeq⟩ := (mem_leftTarget c d a g ((leftChart c d a hn f) y)).mp hy2'
  have hq' : q = puncturedCoord c hn f y := by
    apply inl_injective c d a
    rw [hqeq, leftChart_apply c d a hn f]
  rw [hq'] at hq
  rw [mem_puncturedRegion] at hq
  rw [puncturedCoord_val_of_mem c hn f y hy1] at hq
  exact hq.1

end Transition

section TransitionRight

variable [T2Space N] [Nonempty K]

theorem rightChart_trans_apply_eq (hn : 0 < n) (g h : OpenPartialHomeomorph N K) {z : K}
    (hz : z ∈ ((rightChart c d a hn g).trans (rightChart c d a hn h).symm).source) :
    ((rightChart c d a hn g).trans (rightChart c d a hn h).symm) z = h (g.symm z) := by
  rw [OpenPartialHomeomorph.trans_source] at hz
  have hz1 : z ∈ (rightChart c d a hn g).source := hz.1
  have hz2 : (rightChart c d a hn g) z ∈ (rightChart c d a hn h).target := by
    simpa using hz.2
  have hcoord : puncturedCoord d hn g z ∈ puncturedRegion d h := by
    obtain ⟨q, hq, hqeq⟩ := (mem_rightTarget c d a h ((rightChart c d a hn g) z)).mp hz2
    have hq' : q = puncturedCoord d hn g z := by
      apply inr_injective c d a
      rw [hqeq, rightChart_apply c d a hn g]
    rwa [hq'] at hq
  rw [OpenPartialHomeomorph.trans_apply, rightChart_apply c d a hn g,
    rightChart_symm_apply_inr c d a hn h hcoord]
  exact congrArg h (puncturedCoord_val_of_mem d hn g z hz1)

theorem rightChart_trans_source_subset (hn : 0 < n) (g h : OpenPartialHomeomorph N K) :
    ((rightChart c d a hn g).trans (rightChart c d a hn h).symm).source ⊆
      (g.symm.trans h).source := by
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
  rintro z ⟨hz1, hz2⟩
  have hz2' : (rightChart c d a hn g) z ∈ (rightChart c d a hn h).target := by
    simpa using hz2
  refine ⟨interiorChartSource_subset_target d g hz1, ?_⟩
  obtain ⟨q, hq, hqeq⟩ := (mem_rightTarget c d a h ((rightChart c d a hn g) z)).mp hz2'
  have hq' : q = puncturedCoord d hn g z := by
    apply inr_injective c d a
    rw [hqeq, rightChart_apply c d a hn g]
  rw [hq'] at hq
  rw [mem_puncturedRegion] at hq
  rw [puncturedCoord_val_of_mem d hn g z hz1] at hq
  exact hq.1

end TransitionRight

section TransitionSmooth

variable [T2Space M] [Nonempty H] [IsManifold I ∞ M]

theorem contMDiffOn_leftChart_trans_leftChart (hn : 0 < n)
    (f g : OpenPartialHomeomorph M H) (hf : f ∈ atlas H M) (hg : g ∈ atlas H M) :
    ContMDiffOn I I ∞ ((leftChart c d a hn f).trans (leftChart c d a hn g).symm)
      ((leftChart c d a hn f).trans (leftChart c d a hn g).symm).source := by
  have hmem : f.symm.trans g ∈ contDiffGroupoid ∞ I :=
    StructureGroupoid.compatible (contDiffGroupoid ∞ I) hf hg
  have hsmooth : ContMDiffOn I I ∞ (f.symm.trans g) (f.symm.trans g).source :=
    contMDiffOn_of_mem_contDiffGroupoid hmem
  refine (hsmooth.mono (leftChart_trans_source_subset c d a hn f g)).congr ?_
  intro y hy
  rw [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.trans_apply]
  exact leftChart_trans_apply_eq c d a hn f g hy

end TransitionSmooth

section TransitionSmoothRight

variable [T2Space N] [Nonempty K] [IsManifold J ∞ N]

theorem contMDiffOn_rightChart_trans_rightChart (hn : 0 < n)
    (g h : OpenPartialHomeomorph N K) (hg : g ∈ atlas K N) (hh : h ∈ atlas K N) :
    ContMDiffOn J J ∞ ((rightChart c d a hn g).trans (rightChart c d a hn h).symm)
      ((rightChart c d a hn g).trans (rightChart c d a hn h).symm).source := by
  have hmem : g.symm.trans h ∈ contDiffGroupoid ∞ J :=
    StructureGroupoid.compatible (contDiffGroupoid ∞ J) hg hh
  have hsmooth : ContMDiffOn J J ∞ (g.symm.trans h) (g.symm.trans h).source :=
    contMDiffOn_of_mem_contDiffGroupoid hmem
  refine (hsmooth.mono (rightChart_trans_source_subset c d a hn g h)).congr ?_
  intro z hz
  rw [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.trans_apply]
  exact rightChart_trans_apply_eq c d a hn g h hz

end TransitionSmoothRight

end ConnectedSumQuotient

end DifferentialGeometry.Topology
