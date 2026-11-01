import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section02
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue
import ReasLib.MergeRecovery.PrivateAccess

section

section Chap07
section Section02

section

variable {X : Type*} [PseudoMetricSpace X] (x : X) (δ : ℝ)

/- Definition 7.2.1. In a metric space `(X, d)`, the open ball (ball) of radius
`δ > 0` around `x` is `B(x, δ) = { y ∈ X | d(x, y) < δ }`, and the closed ball is
`C(x, δ) = { y ∈ X | d(x, y) ≤ δ }`. -/
def openBall : Set X := {y : X | dist y x < δ}

/- Closed ball with center `x` and radius `δ`. -/
def closedBall : Set X := {y : X | dist y x ≤ δ}

/- The book's open ball agrees with `Metric.ball`. -/
theorem openBall_eq_metric_ball : openBall x δ = Metric.ball x δ := by
  rfl

/- The book's closed ball agrees with `Metric.closedBall`. -/
theorem closedBall_eq_metric_closedBall :
    closedBall x δ = Metric.closedBall x δ := by
  rfl

end

section

variable (x δ : ℝ)

/- Example 7.2.2. In `ℝ` with its usual metric, the open ball `B(x, δ)` of
radius `δ > 0` around `x` is the open interval `(x - δ, x + δ)`, and the closed
ball `C(x, δ)` is the closed interval `[x - δ, x + δ]`. -/
lemma real_openBall_eq_Ioo :
    openBall x δ = Set.Ioo (x - δ) (x + δ) := by
  ext y; constructor
  · intro hy
    have hy' : |x - y| < δ := by
      have : |y - x| < δ := by
        simpa [openBall, Real.dist_eq] using hy
      simpa [abs_sub_comm] using this
    obtain ⟨h₁, h₂⟩ := abs_sub_lt_iff.mp hy'
    have hx : x - δ < y := by linarith
    have hy'' : y < x + δ := by linarith
    exact ⟨hx, hy''⟩
  · intro hy
    have hx : x - y < δ := by linarith [hy.1]
    have hy_lt : y - x < δ := by linarith [hy.2]
    have h : |x - y| < δ := abs_sub_lt_iff.mpr ⟨hx, hy_lt⟩
    have h' : |y - x| < δ := by simpa [abs_sub_comm] using h
    simpa [openBall, Real.dist_eq] using h'

lemma real_closedBall_eq_Icc :
    closedBall x δ = Set.Icc (x - δ) (x + δ) := by
  ext y; constructor
  · intro hy
    have hy' : |x - y| ≤ δ := by
      have : |y - x| ≤ δ := by
        simpa [closedBall, Real.dist_eq] using hy
      simpa [abs_sub_comm] using this
    obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.mp hy'
    have hx : x - δ ≤ y := by linarith
    have hy'' : y ≤ x + δ := by linarith
    exact ⟨hx, hy''⟩
  · intro hy
    have hx : x - y ≤ δ := by linarith [hy.1]
    have hy_le : y - x ≤ δ := by linarith [hy.2]
    have h : |x - y| ≤ δ := abs_sub_le_iff.mpr ⟨hx, hy_le⟩
    have h' : |y - x| ≤ δ := by simpa [abs_sub_comm] using h
    simpa [closedBall, Real.dist_eq] using h'

end

lemma mem_unitInterval_ball_half_iff
    (y : { y : ℝ // y ∈ Set.Icc (0 : ℝ) 1 }) :
    y ∈ Metric.ball
        (x :=
            (⟨0, by
              constructor <;> norm_num⟩ :
            { y : ℝ // y ∈ Set.Icc (0 : ℝ) 1 }))
        (1 / 2 : ℝ) ↔
      (y : ℝ) < (1 / 2 : ℝ) := by
  change dist (y : ℝ) (0 : ℝ) < (1 / 2 : ℝ) ↔ (y : ℝ) < (1 / 2 : ℝ)
  have hy_nonneg : 0 ≤ (y : ℝ) := (y.property).1
  simp [abs_of_nonneg hy_nonneg]

/- Example 7.2.3. In the subspace `[0, 1] ⊆ ℝ`, the open ball of radius
`1/2` around `0` consists of those points of `[0, 1]` whose underlying real
coordinate is `< 1/2`, so it differs from the ambient ball
`(-1/2, 1/2) ⊆ ℝ`. -/
theorem isOpenMetric.mem_nhds {X : Type*} [PseudoMetricSpace X] {V : Set X}
    {x : X} (hV : IsOpenMetric V) (hx : x ∈ V) : V ∈ nhds x := by
  have hV' : IsOpen V := (isOpenMetric_iff_isOpen (V := V)).1 hV
  exact hV'.mem_nhds hx

/- Example 7.2.5. Basic examples of open and closed subsets of `ℝ` and
singletons in metric spaces: `(0, ∞)` is open; `[0, ∞)` is closed; `[0, 1)` is
neither open nor closed; singletons are closed in any metric space, but need
not be open (e.g. `{0} ⊂ ℝ`), while in a one-point metric space `{x}` is open. -/
lemma real_Ioi_zero_isOpen : IsOpen (Set.Ioi (0 : ℝ)) := by
  simpa using (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ)))

lemma real_Ici_zero_isClosed : IsClosed (Set.Ici (0 : ℝ)) := by
  simpa using (isClosed_Ici : IsClosed (Set.Ici (0 : ℝ)))

lemma real_Ico_zero_one_not_isOpen : ¬ IsOpen (Set.Ico (0 : ℝ) 1) := by
  intro h
  rcases (Metric.isOpen_iff.mp h) 0 (by simp) with ⟨ε, hεpos, hsub⟩
  have hmem : (-ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    have hlt : |ε| / 2 < ε := by
      have hpos : 0 < ε := hεpos
      have hlt' : ε / 2 < ε := by linarith
      have hεabs : |ε| = ε := abs_of_pos hpos
      simpa [hεabs] using hlt'
    have htwo : (|(2 : ℝ)|) = 2 := by norm_num
    have hdist_lt : dist (-ε / 2) (0 : ℝ) < ε := by
      simpa [Real.dist_eq, abs_div, abs_neg, htwo] using hlt
    simpa [Metric.mem_ball] using hdist_lt
  have hcontra := hsub hmem
  have : (0 : ℝ) ≤ -ε / 2 := hcontra.1
  linarith

lemma singleton_isClosed {X : Type*} [PseudoMetricSpace X] [T1Space X] (x : X) :
    IsClosed ({x} : Set X) := by
  simp

lemma real_singleton_zero_not_isOpen : ¬ IsOpen ({0} : Set ℝ) := by
  intro h
  rcases (Metric.isOpen_iff.mp h) 0 (by simp) with ⟨ε, hεpos, hsub⟩
  have hmem : (ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    have hlt : |ε| / 2 < ε := by
      have hpos : 0 < ε := hεpos
      have hlt' : ε / 2 < ε := by linarith
      have hεabs : |ε| = ε := abs_of_pos hpos
      simpa [hεabs] using hlt'
    have htwo : (|(2 : ℝ)|) = 2 := by norm_num
    have hdist_lt : dist (ε / 2) (0 : ℝ) < ε := by
      simpa [Real.dist_eq, abs_div, htwo] using hlt
    simpa [Metric.mem_ball] using hdist_lt
  have hcontra : (ε / 2) = (0 : ℝ) := by
    have : (ε / 2) ∈ ({0} : Set ℝ) := hsub hmem
    simpa using this
  linarith

lemma singleton_isOpen_of_subsingleton {X : Type*} [PseudoMetricSpace X]
    [Subsingleton X] (x : X) :
    IsOpen ({x} : Set X) := by
  classical
  have hset : ({x} : Set X) = Set.univ := by
    ext y
    constructor
    · intro hy
      trivial
    · intro _
      have : y = x := Subsingleton.elim _ _
      simp [this]
  simp [hset]

/- Proposition 7.2.6. In a metric space `(X, d)`: (i) `∅` and the whole space
`X` are open; (ii) a finite intersection of open sets is open; (iii) an
arbitrary union of open sets is open. -/
lemma iInter_openIntervals_subset_singleton :
    (⋂ n : ℕ, Set.Ioo (-(1 / (n.succ : ℝ))) (1 / (n.succ : ℝ))) ⊆
      ({0} : Set ℝ) := by
  intro x hx
  have hxabs : ∀ n : ℕ, |x| < 1 / (n.succ : ℝ) := by
    intro n
    have hxmem :
        x ∈ Set.Ioo (-(1 / (n.succ : ℝ))) (1 / (n.succ : ℝ)) :=
      Set.mem_iInter.mp hx n
    exact abs_lt.mpr hxmem
  have hx0 : x = 0 := by
    classical
    by_contra hx0
    have hpos_abs : 0 < |x| := abs_pos.mpr hx0
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / |x|)
    have hn' : (1 / |x|) < (n.succ : ℝ) := by
      have hlt : (n : ℝ) < n.succ := by exact_mod_cast Nat.lt_succ_self n
      exact lt_trans hn hlt
    have hcontr : (1 / (n.succ : ℝ)) < |x| := by
      have hpos_inv : 0 < 1 / |x| := one_div_pos.mpr hpos_abs
      have h := one_div_lt_one_div_of_lt hpos_inv hn'
      simpa [one_div_one_div] using h
    have hxabsn := hxabs n
    exact (lt_asymm hcontr hxabsn).elim
  simp [Set.mem_singleton_iff, hx0]

lemma source0_openBall_isOpen_closedBall_isClosed {X : Type*} [PseudoMetricSpace X]
    (x : X) {δ : ℝ} (_hδ : 0 < δ) :
    IsOpen (openBall x δ) ∧ IsClosed (closedBall x δ) := by
  constructor
  · simp [openBall_eq_metric_ball (x := x) (δ := δ), Metric.isOpen_ball]
  · simp [closedBall_eq_metric_closedBall (x := x) (δ := δ), Metric.isClosed_closedBall]

/- Proposition 7.2.10. If `a < b` in `ℝ`, then the intervals `(a, b)`, `(a, ∞)`
and `(-∞, b)` are open in `ℝ`, while `[a, b]`, `[a, ∞)` and `(-∞, b]` are closed
in `ℝ`. -/
lemma preimage_eq_iff_inter_image_subtype {X : Type*} {Y : Set X} (U : Set Y)
    (V : Set X) :
    Subtype.val ⁻¹' V = U ↔ V ∩ Y = Subtype.val '' U := by
  constructor
  · intro hpre
    ext x; constructor
    · intro hx
      rcases hx with ⟨hxV, hxY⟩
      refine ⟨⟨x, hxY⟩, ?_, rfl⟩
      have hxpre : ⟨x, hxY⟩ ∈ Subtype.val ⁻¹' V := by
        simpa using hxV
      simpa [hpre] using hxpre
    · intro hx
      rcases hx with ⟨y, hy, rfl⟩
      have hy' : y ∈ Subtype.val ⁻¹' V := by simpa [hpre] using hy
      have hyV : y.val ∈ V := by simpa using hy'
      exact ⟨hyV, y.property⟩
  · intro hInter
    ext y; constructor
    · intro hy
      have hy' : y.val ∈ V ∩ Y := ⟨hy, y.property⟩
      have hy'' : y.val ∈ Subtype.val '' U := by simpa [hInter] using hy'
      rcases hy'' with ⟨u, hu, hval⟩
      have : u = y := Subtype.ext hval
      simpa [this] using hu
    · intro hy
      have hy' : y.val ∈ Subtype.val '' U := ⟨y, hy, rfl⟩
      have hy'' : y.val ∈ V ∩ Y := by simpa [hInter] using hy'
      exact hy''.1

lemma subspace_open_exists_open_superset {X : Type*} [PseudoMetricSpace X]
    {Y : Set X} {U : Set Y} :
    IsOpen U → ∃ V : Set X, IsOpen V ∧ V ∩ Y = Subtype.val '' U := by
  intro hU
  rcases
      (isOpen_induced_iff :
        IsOpen U ↔ ∃ V : Set X, IsOpen V ∧ Subtype.val ⁻¹' V = U).mp hU with
    ⟨V, hV, hpre⟩
  exact ⟨V, hV,
    (preimage_eq_iff_inter_image_subtype (U := U) (V := V)).1 hpre⟩

lemma exists_open_superset_subspace_open {X : Type*} [PseudoMetricSpace X]
    {Y : Set X} {U : Set Y} :
    (∃ V : Set X, IsOpen V ∧ V ∩ Y = Subtype.val '' U) → IsOpen U := by
  rintro ⟨V, hV, hVU⟩
  have hpre :
      Subtype.val ⁻¹' V = U :=
    (preimage_eq_iff_inter_image_subtype (U := U) (V := V)).2 hVU
  exact
    (isOpen_induced_iff :
        IsOpen U ↔ ∃ V : Set X, IsOpen V ∧ Subtype.val ⁻¹' V = U).mpr
      ⟨V, hV, hpre⟩

lemma image_preimage_subtype_eq {X : Type*} {V U : Set X} (hUV : U ⊆ V) :
    Subtype.val '' (Subtype.val ⁻¹' U : Set V) = U := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hxU
    exact ⟨⟨x, hUV hxU⟩, hxU, rfl⟩

/- Proposition 7.2.11. For a metric space `(X, d)` and subset `Y ⊆ X`, a subset
`U ⊆ Y` is open in the subspace topology if and only if there exists an open
`V ⊆ X` with `V ∩ Y = U`. -/
lemma subspace_open_iff {X : Type*} [PseudoMetricSpace X] {Y : Set X} (U : Set Y) :
    IsOpen U ↔ ∃ V : Set X, IsOpen V ∧ V ∩ Y = Subtype.val '' U := by
  constructor
  · exact subspace_open_exists_open_superset (U := U)
  · exact exists_open_superset_subspace_open (U := U)

/- Proposition 7.2.12. In a metric space `(X, d)`, if `V ⊆ X` is open and
`E ⊆ X` is closed, then:
(i) a subset `U ⊆ V` is open in the subspace topology on `V` iff `U` is open in
`X`;
(ii) a subset `F ⊆ E` is closed in the subspace topology on `E` iff `F` is
closed in `X`. -/
lemma open_in_open_subspace_iff {X : Type*} [PseudoMetricSpace X] {V U : Set X}
    (hV : IsOpen V) (hUV : U ⊆ V) :
    IsOpen (Subtype.val ⁻¹' U : Set V) ↔ IsOpen U := by
  constructor
  · intro hUsub
    rcases
        (subspace_open_iff
            (U := (Subtype.val ⁻¹' U : Set V))).1
          hUsub with
      ⟨W, hWopen, hW⟩
    have himage :
        Subtype.val '' (Subtype.val ⁻¹' U : Set V) = U :=
      image_preimage_subtype_eq (V := V) (U := U) hUV
    have hW' : W ∩ V = U := by simpa [himage] using hW
    have hopen : IsOpen (W ∩ V) := hWopen.inter hV
    simpa [hW'] using hopen
  · intro hUopen
    refine
      (subspace_open_iff
          (U := (Subtype.val ⁻¹' U : Set V))).2
        ?_
    have hUV' : U ∩ V = U := Set.inter_eq_left.mpr hUV
    have himage :
        Subtype.val '' (Subtype.val ⁻¹' U : Set V) = U :=
      image_preimage_subtype_eq (V := V) (U := U) hUV
    refine ⟨U, hUopen, ?_⟩
    simp [hUV', himage]

lemma closed_in_closed_subspace_iff {X : Type*} [PseudoMetricSpace X]
    {E F : Set X} (hE : IsClosed E) (hFE : F ⊆ E) :
    IsClosed (Subtype.val ⁻¹' F : Set E) ↔ IsClosed F := by
  constructor
  · intro hFsub
    rcases
        (isClosed_induced_iff :
            IsClosed (Subtype.val ⁻¹' F : Set E) ↔
              ∃ C : Set X, IsClosed C ∧
                Subtype.val ⁻¹' C =
                  (Subtype.val ⁻¹' F : Set E)).mp hFsub with
      ⟨C, hCclosed, hpre⟩
    have hCE :
        C ∩ E = Subtype.val '' (Subtype.val ⁻¹' F : Set E) :=
      (preimage_eq_iff_inter_image_subtype
          (U := (Subtype.val ⁻¹' F : Set E)) (V := C)).1 hpre
    have hCE' : C ∩ E = F := by
      have himage :
          Subtype.val '' (Subtype.val ⁻¹' F : Set E) = F :=
        image_preimage_subtype_eq (V := E) (U := F) hFE
      simpa [himage] using hCE
    have hclosed_inter : IsClosed (C ∩ E) := hCclosed.inter hE
    simpa [hCE'] using hclosed_inter
  · intro hF
    refine
      (isClosed_induced_iff :
          IsClosed (Subtype.val ⁻¹' F : Set E) ↔
            ∃ C : Set X, IsClosed C ∧
              Subtype.val ⁻¹' C =
                (Subtype.val ⁻¹' F : Set E)).mpr ?_
    exact ⟨F, hF, rfl⟩

/- Definition 7.2.13. A nonempty metric space `(X, d)` is connected if the only
clopen subsets are `∅` and the whole space. A nonempty space that is not
connected is called disconnected. A nonempty subset `A ⊆ X` is connected when it
is connected with the subspace topology. -/
def IsConnectedSubset {X : Type*} [PseudoMetricSpace X] (A : Set X) : Prop :=
  IsConnected A

/- Proposition 7.2.14. A nonempty subset `S` of a metric space is disconnected
iff there are open sets `U₁` and `U₂` in the ambient space such that
`U₁ ∩ U₂ ∩ S = ∅`, both intersections `U₁ ∩ S` and `U₂ ∩ S` are nonempty, and
`S = (U₁ ∩ S) ∪ (U₂ ∩ S)`. -/
lemma disconnected_iff_exists_open_separation {X : Type*} [PseudoMetricSpace X]
    {S : Set X} (hS : S.Nonempty) :
    ¬ IsConnectedSubset S ↔
      ∃ U₁ U₂ : Set X,
        IsOpen U₁ ∧ IsOpen U₂ ∧
          U₁ ∩ U₂ ∩ S = (∅ : Set X) ∧
          (U₁ ∩ S).Nonempty ∧ (U₂ ∩ S).Nonempty ∧
          S = (U₁ ∩ S) ∪ (U₂ ∩ S) := by
  classical
  have hconn : ¬ IsConnectedSubset S ↔ ¬ IsPreconnected S := by
    constructor
    · intro h
      exact fun hpre => h ⟨hS, hpre⟩
    · intro hpre
      exact fun hconn => hpre hconn.2
  constructor
  · intro hdisc
    have hpre : ¬ IsPreconnected S := hconn.mp hdisc
    have hpre' :
        ∃ U₁ U₂ : Set X,
          IsOpen U₁ ∧ IsOpen U₂ ∧ S ⊆ U₁ ∪ U₂ ∧
            (S ∩ U₁).Nonempty ∧ (S ∩ U₂).Nonempty ∧
            S ∩ (U₁ ∩ U₂) = (∅ : Set X) := by
      classical
      have hpre'' :
          ¬ ∀ U₁ U₂ : Set X,
            IsOpen U₁ → IsOpen U₂ → S ⊆ U₁ ∪ U₂ →
              (S ∩ U₁).Nonempty → (S ∩ U₂).Nonempty →
              (S ∩ (U₁ ∩ U₂)).Nonempty := by
        simpa [IsPreconnected] using hpre
      push_neg at hpre''
      exact hpre''
    rcases hpre' with
      ⟨U₁, U₂, hU₁open, hU₂open, hcover, hU₁ne, hU₂ne, hdisj⟩
    have hdisj' : U₁ ∩ U₂ ∩ S = (∅ : Set X) := by
      simpa [Set.inter_assoc, Set.inter_comm] using hdisj
    refine ⟨U₁, U₂, hU₁open, hU₂open, hdisj', ?_, ?_, ?_⟩
    · simpa [Set.inter_comm] using hU₁ne
    · simpa [Set.inter_comm] using hU₂ne
    · apply subset_antisymm
      · intro x hx
        have hx' : x ∈ U₁ ∪ U₂ := hcover hx
        rcases hx' with hxU₁ | hxU₂
        · exact Or.inl ⟨hxU₁, hx⟩
        · exact Or.inr ⟨hxU₂, hx⟩
      · intro x hx
        rcases hx with hx | hx
        · exact hx.2
        · exact hx.2
  · intro h
    rcases h with ⟨U₁, U₂, hU₁open, hU₂open, hdisj, hU₁ne, hU₂ne, hcoverEq⟩
    have hcover : S ⊆ U₁ ∪ U₂ := by
      intro x hx
      have hx' : x ∈ (U₁ ∩ S) ∪ (U₂ ∩ S) := hcoverEq ▸ hx
      rcases hx' with hx' | hx'
      · exact Or.inl hx'.1
      · exact Or.inr hx'.1
    have hpre : ¬ IsPreconnected S := by
      intro hpre
      have hinter : (U₁ ∩ U₂ ∩ S).Nonempty := by
        have h := hpre U₁ U₂ hU₁open hU₂open hcover
            (by simpa [Set.inter_comm] using hU₁ne)
            (by simpa [Set.inter_comm] using hU₂ne)
        simpa [Set.inter_assoc, Set.inter_comm] using h
      cases hdisj ▸ hinter with
      | intro x hx => cases hx
    exact hconn.mpr hpre

/- A set missing `z` is contained in the union of `(-∞, z)` and `(z, ∞)`. -/
lemma subset_union_Iio_Ioi_of_not_mem {S : Set ℝ} {z : ℝ} (hz : z ∉ S) :
    S ⊆ Set.Iio z ∪ Set.Ioi z := by
  intro s hs
  have hsz : s ≠ z := by
    intro h
    exact hz (h ▸ hs)
  rcases lt_or_gt_of_ne hsz with hlt | hgt
  · exact Or.inl hlt
  · exact Or.inr hgt

/- Example 7.2.15. If a set `S ⊆ ℝ` contains points `x` and `y` with `x < z < y`
for some `z ∉ S`, then `S` is disconnected, for instance by the separation
`(-∞, z)` and `(z, ∞)`. -/
lemma source0_real_set_disconnected_of_gap {S : Set ℝ} {x y z : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hxz : x < z) (hzy : z < y) (hz : z ∉ S) :
    ¬ IsConnectedSubset (S : Set ℝ) := by
  classical
  have hS : S.Nonempty := ⟨x, hx⟩
  refine
    (disconnected_iff_exists_open_separation (S := S) hS).2 ?_
  refine ⟨Set.Iio z, Set.Ioi z, isOpen_Iio, isOpen_Ioi, ?_, ?_, ?_, ?_⟩
  · have hIioIoi : Set.Iio z ∩ Set.Ioi z = (∅ : Set ℝ) := by
      ext u; constructor
      · intro h
        rcases h with ⟨h₁, h₂⟩
        have h₁' : u < z := h₁
        have h₂' : z < u := h₂
        exact (lt_asymm h₁' h₂')
      · intro h
        cases h
    simp [hIioIoi]
  · exact ⟨x, ⟨hxz, hx⟩⟩
  · exact ⟨y, ⟨hzy, hy⟩⟩
  · apply subset_antisymm
    · intro s hs
      have hmem :
          s ∈ Set.Iio z ∪ Set.Ioi z :=
        subset_union_Iio_Ioi_of_not_mem (S := S) (z := z) hz hs
      rcases hmem with hlt | hgt
      · exact Or.inl ⟨hlt, hs⟩
      · exact Or.inr ⟨hgt, hs⟩
    · intro s hs
      rcases hs with hs | hs
      · exact hs.2
      · exact hs.2

/- Proposition 7.2.16. A nonempty subset of `ℝ` is connected if and only if it
is an interval or a single point. -/
section

noncomputable local instance source0_discretePseudoMetricSpaceBool :
    PseudoMetricSpace Bool :=
  PseudoMetricSpace.induced (fun b : Bool => if b then (1 : ℝ) else 0) inferInstance

noncomputable local instance source0_local_5a367175dd_1 : UniformSpace Bool :=
  (inferInstance : PseudoMetricSpace Bool).toUniformSpace

noncomputable local instance source0_local_5a367175dd_2 : TopologicalSpace Bool :=
  (inferInstance : UniformSpace Bool).toTopologicalSpace

/- Example 7.2.17. In a two point space with the discrete metric, the ball of
radius `2` around one point is the whole space, which splits into two disjoint
open singletons and is therefore not connected. -/
lemma source0_discrete_two_point_ball_not_connected :
    Metric.ball (x := true) (2 : ℝ) = (Set.univ : Set Bool) ∧
      ¬ IsConnected (Set.univ : Set Bool) := by
  classical
  have hdist_false_true : dist false true = 1 := by
    change dist (0 : ℝ) 1 = 1
    norm_num
  have hdist_true_false : dist true false = 1 := by
    simpa [dist_comm] using hdist_false_true
  have hball2 :
      Metric.ball (x := true) (2 : ℝ) = (Set.univ : Set Bool) := by
    ext b
    cases b with
    | false =>
        simp [Metric.ball, hdist_false_true]
    | true =>
        simp [Metric.ball]
  let U₁ : Set Bool := Metric.ball (x := true) (1 / 2 : ℝ)
  let U₂ : Set Bool := Metric.ball (x := false) (1 / 2 : ℝ)
  have hopen_true : IsOpen U₁ :=
    (Metric.isOpen_ball : IsOpen (Metric.ball (x := true) (1 / 2 : ℝ)))
  have hopen_false : IsOpen U₂ :=
    (Metric.isOpen_ball : IsOpen (Metric.ball (x := false) (1 / 2 : ℝ)))
  have hnonempty : (Set.univ : Set Bool).Nonempty := Set.univ_nonempty
  have hdisc :
      ¬ IsConnected (Set.univ : Set Bool) := by
    have hsep :
        ∃ U₁ U₂ : Set Bool,
          IsOpen U₁ ∧ IsOpen U₂ ∧
            U₁ ∩ U₂ ∩ (Set.univ : Set Bool) = (∅ : Set Bool) ∧
            (U₁ ∩ (Set.univ : Set Bool)).Nonempty ∧
            (U₂ ∩ (Set.univ : Set Bool)).Nonempty ∧
            (Set.univ : Set Bool) =
              (U₁ ∩ (Set.univ : Set Bool)) ∪
                (U₂ ∩ (Set.univ : Set Bool)) := by
      refine ⟨U₁, U₂, hopen_true, hopen_false, ?_, ?_, ?_, ?_⟩
      · ext b
        cases b with
        | false =>
            simp [U₁, U₂, Metric.ball, hdist_false_true] ; norm_num
        | true =>
            simp [U₁, U₂, Metric.ball, hdist_true_false] ; norm_num
      · refine ⟨true, ?_⟩
        simp [U₁, Metric.ball]
      · refine ⟨false, ?_⟩
        simp [U₂, Metric.ball]
      · ext b
        cases b with
        | false =>
            simp [U₁, U₂, Metric.ball, hdist_false_true]
        | true =>
            simp [U₁, U₂, Metric.ball, hdist_true_false]
    have hres :=
      (disconnected_iff_exists_open_separation
          (S := (Set.univ : Set Bool)) hnonempty).2 hsep
    simpa [IsConnectedSubset] using hres
  exact ⟨hball2, hdisc⟩

end

/- Definition 7.2.18. In a metric space `(X, d)` and for `A ⊆ X`, the closure
`Ā` is the intersection of all closed sets containing `A`. -/
def closureByClosed {X : Type*} [PseudoMetricSpace X] (A : Set X) : Set X :=
  ⋂₀ {E : Set X | IsClosed E ∧ A ⊆ E}

/- The closure defined as the intersection of closed supersets agrees with the
topological closure. -/
theorem closureByClosed_eq_closure {X : Type*} [PseudoMetricSpace X]
    (A : Set X) : closureByClosed A = closure A := by
  rfl

/- Proposition 7.2.19. For a subset `A` of a metric space, the closure
`Ā` is closed and contains `A`, and if `A` is already closed then `Ā = A`. -/
lemma closure_openInterval_zero_one :
    closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 := by
  simp [closure_Ioo (a := (0 : ℝ)) (b := 1)]

lemma image_subtype_lt_one_eq_Ioo :
    Subtype.val '' {x : Set.Ioi (0 : ℝ) | (x : ℝ) < 1} = Set.Ioo (0 : ℝ) 1 := by
  ext x; constructor
  · intro hx
    rcases hx with ⟨y, hylt, rfl⟩
    exact ⟨y.property, hylt⟩
  · intro hx
    rcases hx with ⟨hx0, hx1⟩
    refine ⟨⟨x, hx0⟩, ?_, rfl⟩
    exact hx1

lemma closure_subtype_rewrite (x : Set.Ioi (0 : ℝ)) :
    x ∈ closure ({x : Set.Ioi (0 : ℝ) | (x : ℝ) < 1}) ↔
      (x : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
  have h :=
    (Topology.IsInducing.subtypeVal :
      Topology.IsInducing (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)).closure_eq_preimage_closure_image
        ({x : Set.Ioi (0 : ℝ) | (x : ℝ) < 1})
  simp [h, image_subtype_lt_one_eq_Ioo]

lemma mem_target_set_iff_le_one (x : Set.Ioi (0 : ℝ)) :
    (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 ↔ (x : ℝ) ≤ 1 := by
  constructor
  · intro hx
    exact hx.2
  · intro hx
    exact ⟨le_of_lt x.property, hx⟩

/- Example 7.2.21. In the ambient metric space `(0, ∞)`, the closure of
`(0, 1)` is `(0, 1]`, since `0` is not available as a limit point but `1`
remains a boundary point. -/
lemma mem_closure_iff_ball_intersects {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {x : X} :
    x ∈ closure A ↔
      ∀ δ > 0, (Metric.ball x δ ∩ A).Nonempty := by
  constructor
  · intro hx δ hδ
    rcases (Metric.mem_closure_iff.mp hx) δ hδ with ⟨y, hyA, hyδ⟩
    refine ⟨y, ?_, hyA⟩
    have : dist y x < δ := by simpa [dist_comm] using hyδ
    simpa [Metric.ball] using this
  · intro h
    refine (Metric.mem_closure_iff : x ∈ closure A ↔ _).2 ?_
    intro δ hδ
    rcases h δ hδ with ⟨y, hyBall, hyA⟩
    have : dist x y < δ := by
      have : dist y x < δ := by simpa [Metric.ball] using hyBall
      simpa [dist_comm] using this
    exact ⟨y, hyA, this⟩

/- Definition 7.2.23. In a metric space `(X, d)` and a subset `A ⊆ X`, the
interior of `A` is the set of points `x ∈ A` for which there exists `δ > 0`
with `B(x, δ) ⊆ A`. The boundary of `A` is `∂A = \overline{A} \setminus Aᵒ`. -/
lemma not_mem_interior_iff_ball_meets_compl {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {x : X} :
    x ∉ interior A ↔ ∀ δ > 0, (Metric.ball x δ ∩ Aᶜ).Nonempty := by
  classical
  constructor
  · intro hx δ hδ
    by_contra hEmpty
    have hsubset : Metric.ball x δ ⊆ A := by
      intro y hy
      by_contra hyA
      exact hEmpty ⟨y, hy, hyA⟩
    have hx_ball : x ∈ Metric.ball x δ := by
      have : dist x x < δ := by simpa using hδ
      simpa [Metric.ball] using this
    have hball_open : IsOpen (Metric.ball x δ) := Metric.isOpen_ball
    have hball_interior : Metric.ball x δ ⊆ interior A :=
      interior_maximal hsubset hball_open
    exact hx (hball_interior hx_ball)
  · intro h hxint
    rcases (Metric.isOpen_iff.mp isOpen_interior) x hxint with
      ⟨δ, hδ, hsubset⟩
    have hsubsetA : Metric.ball x δ ⊆ A :=
      Set.Subset.trans hsubset interior_subset
    rcases h δ hδ with ⟨y, hyBall, hyCompl⟩
    exact hyCompl (hsubsetA hyBall)

/- Proposition 7.2.26. For a subset `A` of a metric space, the interior `Aᵒ`
is open and the boundary `∂A` is closed. -/
lemma mem_frontier_iff_ball_intersects {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {x : X} :
    x ∈ frontier A ↔
      ∀ δ > 0,
        (Metric.ball x δ ∩ A).Nonempty ∧ (Metric.ball x δ ∩ Aᶜ).Nonempty := by
  classical
  constructor
  · intro hx
    change x ∈ closure A \ interior A at hx
    rcases hx with ⟨hxClosure, hxNotInterior⟩
    intro δ hδ
    constructor
    · exact (mem_closure_iff_ball_intersects).1 hxClosure δ hδ
    · exact (not_mem_interior_iff_ball_meets_compl).1 hxNotInterior δ hδ
  · intro h
    have hA : ∀ δ > 0, (Metric.ball x δ ∩ A).Nonempty :=
      fun δ hδ => (h δ hδ).1
    have hAcompl : ∀ δ > 0, (Metric.ball x δ ∩ Aᶜ).Nonempty :=
      fun δ hδ => (h δ hδ).2
    have hxClosure : x ∈ closure A :=
      (mem_closure_iff_ball_intersects).2 hA
    have hxNotInterior : x ∉ interior A :=
      (not_mem_interior_iff_ball_meets_compl).2 hAcompl
    exact by
      change x ∈ closure A \ interior A
      exact ⟨hxClosure, hxNotInterior⟩

/- Corollary 7.2.28. For a subset `A` of a metric space, the boundary is the
intersection of the closures of `A` and its complement:
`∂A = Ā ∩ \overline{Aᶜ}`. -/
lemma frontier_eq_closure_inter_closure_compl {X : Type*} [PseudoMetricSpace X]
    (A : Set X) : frontier A = closure A ∩ closure (Aᶜ) := by
  simpa using (frontier_eq_closure_inter_closure (s := A))

end Section02
end Chap07
