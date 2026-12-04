/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao,
  Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang,
  Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw, Zaiwen Wen
-/

module

public import Mathlib.Topology.Instances.EReal.Lemmas

public import ReasLib.Analysis.Order.LiminfAt
public import ReasLib.Data.EReal.Function

/-!
# Lower semicontinuous envelopes and closures

For an extended-real-valued function, the pointwise supremum of all lower
semicontinuous minorants is itself the greatest such minorant. At each point
this envelope equals the neighborhood liminf, and it agrees with the original
function there exactly when the function is lower semicontinuous at that point.

The closure agrees with the envelope when the function avoids `-∞` and is
constant `-∞` otherwise. Bifunction closure applies this construction on a
product space. The greatest-minorant hull for functions on real coordinate
spaces agrees with the general envelope.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 1.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 7.
-/

public section

universe u v

open Filter Set

namespace ERealFunction

variable {X : Type u} [TopologicalSpace X]

/-- The set of lower semicontinuous extended-real-valued functions lying pointwise below `f`. -/
def lowerSemicontinuousMinorants (f : X → EReal) : Set (X → EReal) :=
  {g | LowerSemicontinuous g ∧ g ≤ f}

/-- Membership in the lower semicontinuous minorant set means lower semicontinuity and a
pointwise upper bound by the given function. -/
theorem mem_lowerSemicontinuousMinorants_iff (f g : X → EReal) :
    g ∈ lowerSemicontinuousMinorants f ↔ LowerSemicontinuous g ∧ g ≤ f :=
  Iff.rfl

/-- The lower semicontinuous envelope of `f`, defined as the supremum of its lower
semicontinuous minorants in the function lattice. -/
noncomputable def lowerSemicontinuousEnvelope (f : X → EReal) : X → EReal :=
  sSup (lowerSemicontinuousMinorants f)

/-- The envelope evaluated at a point is the supremum of the values there of all minorants. -/
theorem lowerSemicontinuousEnvelope_apply (f : X → EReal) (x : X) :
    lowerSemicontinuousEnvelope f x =
      sSup ((fun g : X → EReal ↦ g x) '' lowerSemicontinuousMinorants f) := by
  change sSup (lowerSemicontinuousMinorants f) x =
    sSup ((fun g : X → EReal ↦ g x) '' lowerSemicontinuousMinorants f)
  exact sSup_apply_eq_sSup_image

/-- At each point, the lower semicontinuous envelope is the indexed supremum of the values
of all lower semicontinuous minorants of the given extended-real-valued function. -/
theorem lowerSemicontinuousEnvelope_eq_iSup (f : X → EReal) (x : X) :
    lowerSemicontinuousEnvelope f x =
      ⨆ g : {g : X → EReal // LowerSemicontinuous g ∧ g ≤ f}, g.1 x := by
  rw [lowerSemicontinuousEnvelope_apply]
  apply le_antisymm
  · refine sSup_le fun y hy ↦ ?_
    rcases hy with ⟨g, hg, rfl⟩
    exact le_iSup_of_le ⟨g, hg⟩ le_rfl
  · refine iSup_le fun g ↦ ?_
    exact le_sSup ⟨g.1, g.2, rfl⟩

/-- The lower semicontinuous closure of an extended-real-valued function is its envelope if it
never takes the value `-∞`, and is constantly `-∞` otherwise. -/
noncomputable def lowerSemicontinuousClosure (f : X → EReal) : X → EReal :=
  @ite (X → EReal) (∀ x, f x ≠ (⊥ : EReal)) (Classical.propDecidable _)
    (lowerSemicontinuousEnvelope f) (fun _ ↦ ⊥)

/-- The lower semicontinuous closure equals the envelope if the function never takes `-∞`. -/
theorem lowerSemicontinuousClosure_eq_envelope_of_no_bot (f : X → EReal)
    (h : ∀ x, f x ≠ ⊥) : lowerSemicontinuousClosure f = lowerSemicontinuousEnvelope f := by
  unfold lowerSemicontinuousClosure
  exact if_pos h

/-- The lower semicontinuous closure is constantly `-∞` if the function takes `-∞` anywhere. -/
theorem lowerSemicontinuousClosure_eq_bot_of_exists_bot (f : X → EReal)
    (h : ∃ x, f x = ⊥) : lowerSemicontinuousClosure f = fun _ ↦ ⊥ := by
  obtain ⟨x, hx⟩ := h
  unfold lowerSemicontinuousClosure
  exact if_neg fun hNoBot ↦ hNoBot x hx

/-- The closure of a bifunction is the curried lower semicontinuous closure of its associated
function on the product space. -/
noncomputable def bifunctionClosure {U : Type v} {Y : Type u}
    [TopologicalSpace U] [TopologicalSpace Y] (F : U → Y → EReal) : U → Y → EReal :=
  fun a y ↦ lowerSemicontinuousClosure (fun p : U × Y ↦ F p.1 p.2) (a, y)

/-- Evaluating the bifunction closure at two inputs evaluates the lower semicontinuous closure
of the associated product-space function at the corresponding pair. -/
theorem bifunctionClosure_apply {U : Type v} {Y : Type u}
    [TopologicalSpace U] [TopologicalSpace Y] (F : U → Y → EReal) (a : U) (y : Y) :
    bifunctionClosure F a y =
      lowerSemicontinuousClosure (fun p : U × Y ↦ F p.1 p.2) (a, y) := by
  rw [bifunctionClosure]

/-- The constant-on-open-set function with value `ξ` and value `⊥`
outside is lower semicontinuous. -/
private lemma lowerSemicontinuous_piecewise_bot
    {U : Set X} [DecidablePred (· ∈ U)] (hU : IsOpen U)
    (ξ : EReal) :
    LowerSemicontinuous (fun x : X ↦ if x ∈ U then ξ else ⊥) := by
  -- At points of `U`, openness keeps the value equal to `ξ`; outside `U`, the claim is vacuous.
  rw [lowerSemicontinuous_iff]
  intro x
  rw [lowerSemicontinuousAt_iff]
  by_cases hx : x ∈ U
  · intro y hy
    have hyξ : y < ξ := by
      simpa [hx] using hy
    filter_upwards [hU.mem_nhds hx] with z hz
    simpa [hz] using hyξ
  · intro y hy
    simp [hx] at hy

-- Proof sketch: rewrite the lower semicontinuous envelope as the pointwise `iSup` of the subtype
-- of lower semicontinuous minorants; `lowerSemicontinuous_iSup` gives lower semicontinuity, and
-- the subtype indexing enforces the minorant and maximality properties.
/-- The lower semicontinuous envelope is the greatest lower semicontinuous minorant of
`f`. -/
theorem lowerSemicontinuousHull_isGreatest (f : X → EReal) :
    IsGreatest {g : X → EReal | LowerSemicontinuous g ∧ g ≤ f}
      (lowerSemicontinuousEnvelope f) := by
  have hEnvelope_eq_iSup :
      lowerSemicontinuousEnvelope f =
        fun x ↦ ⨆ g : {g : X → EReal // g ∈ lowerSemicontinuousMinorants f}, g.1 x :=
    funext (lowerSemicontinuousEnvelope_eq_iSup f)
  -- The hull belongs to the class of lower semicontinuous minorants.
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · -- Lower semicontinuity follows from lower semicontinuity of each indexed minorant.
      simpa [hEnvelope_eq_iSup, lowerSemicontinuousMinorants] using
        (lowerSemicontinuous_iSup
          fun g : {g : X → EReal // g ∈ lowerSemicontinuousMinorants f} ↦ g.2.1)
    · -- Every indexed function is a minorant of `f`, so their supremum is as well.
      intro x
      rw [hEnvelope_eq_iSup]
      exact iSup_le fun g ↦ g.2.2 x
  · intro g hg x
    -- Any lower semicontinuous minorant appears in the indexing subtype.
    rw [hEnvelope_eq_iSup]
    exact le_iSup_of_le ⟨g, hg⟩ le_rfl

/-- The nonpositive sublevel set of a function is contained in the nonpositive sublevel set of
its lower semicontinuous envelope. -/
theorem realSublevelSet_zero_subset_lscEnvelope (f : X → EReal) :
    realSublevelSet f 0 ⊆ realSublevelSet (lowerSemicontinuousEnvelope f) 0 := by
  intro x hx
  rw [mem_realSublevelSet] at hx ⊢
  exact ((lowerSemicontinuousHull_isGreatest f).1.2 x).trans hx

/-- The lower semicontinuous hull agrees pointwise with the lower limit inferior of `f`. -/
theorem lowerSemicontinuousHull_eq_liminfAt (f : X → EReal) (x : X) :
    lowerSemicontinuousEnvelope f x = liminfAt f x := by
  classical
  refine le_antisymm ?_ ?_
  · -- Lower semicontinuity of the hull gives the upper bound by the liminf.
    exact ((lowerSemicontinuousHull_isGreatest f).1.1.le_liminf x).trans
      (Filter.liminf_le_liminf
        (Filter.Eventually.of_forall (lowerSemicontinuousHull_isGreatest f).1.2))
  · -- Any real level strictly below the liminf can be realized by an open lower semicontinuous
    -- minorant, forcing the hull to stay above it.
    refine (EReal.ge_of_forall_gt_iff_ge).1 ?_
    intro z hz
    have hz_event :
        {y : X | (z : EReal) < f y} ∈ nhds x := by
      exact (Filter.eventually_lt_of_lt_liminf hz : ∀ᶠ y in nhds x, (z : EReal) < f y)
    rcases mem_nhds_iff.mp hz_event with ⟨U, hUsub, hUopen, hxU⟩
    let g : X → EReal := fun y ↦ if y ∈ U then (z : EReal) else ⊥
    have hg_lsc : LowerSemicontinuous g := by
      -- The open set `U` supports a constant value, while outside `U` the value is `⊥`.
      simpa [g] using (lowerSemicontinuous_piecewise_bot hUopen (z : EReal))
    have hg_le_f : g ≤ f := by
      -- On `U` we use the neighborhood lower bound, and outside `U` we use `⊥ ≤ f`.
      intro y
      by_cases hy : y ∈ U
      · simpa [g, hy] using (hUsub hy).le
      · simp [g, hy]
    have hg_le_hull : g ≤ lowerSemicontinuousEnvelope f :=
      (lowerSemicontinuousHull_isGreatest f).2 ⟨hg_lsc, hg_le_f⟩
    -- Evaluating the auxiliary minorant at `x` gives the desired lower bound.
    simpa [g, hxU] using hg_le_hull x

-- Proof sketch: use the pointwise formula for the hull as a limit inferior, together with the
-- neighborhood characterization of lower semicontinuity at a point.
/-- A function is lower semicontinuous at `x` exactly when its lower semicontinuous hull agrees
with it at `x`. -/
theorem lowerSemicontinuousAt_iff_lowerSemicontinuousHull_eq (f : X → EReal) (x : X) :
    LowerSemicontinuousAt f x ↔ lowerSemicontinuousEnvelope f x = f x := by
  constructor
  · intro hfx
    -- The hull is always below `f`, while lower semicontinuity gives the reverse inequality.
    apply le_antisymm
    · exact (lowerSemicontinuousHull_isGreatest f).1.2 x
    · calc
        f x ≤ liminfAt f x := by
          exact LowerSemicontinuousAt.le_liminf hfx
        _ = lowerSemicontinuousEnvelope f x := by
          symm
          exact lowerSemicontinuousHull_eq_liminfAt f x
  · intro hEq
    -- Rewriting the hull as the liminf turns the assumed equality into the standard criterion.
    rw [lowerSemicontinuousAt_iff_le_liminf]
    calc
      f x = lowerSemicontinuousEnvelope f x := hEq.symm
      _ = liminfAt f x := lowerSemicontinuousHull_eq_liminfAt f x
      _ ≤ Filter.liminf f (nhds x) := by
        rfl

end ERealFunction

/-- The pointwise supremum of lower semicontinuous minorants is lower semicontinuous. -/
private lemma lscHull_candidate_lsc {n : Nat} (f : (Fin n → Real) → EReal) :
    LowerSemicontinuous (fun x =>
      ⨆ h :
        {h : (Fin n → Real) → EReal // LowerSemicontinuous h ∧ h ≤ f}, h.1 x) := by
  classical
  refine lowerSemicontinuous_iSup ?_
  intro h
  exact h.property.1

/-- The pointwise supremum of lower semicontinuous minorants lies below their majorant. -/
private lemma lscHull_candidate_le {n : Nat} (f : (Fin n → Real) → EReal) :
    (fun x =>
        ⨆ h :
          {h : (Fin n → Real) → EReal // LowerSemicontinuous h ∧ h ≤ f}, h.1 x) ≤ f := by
  intro x
  refine iSup_le ?_
  intro h
  exact h.property.2 x

/-- Each lower semicontinuous minorant lies below the pointwise supremum of all such minorants. -/
private lemma lscHull_candidate_max {n : Nat} {f : (Fin n → Real) → EReal}
    {h : (Fin n → Real) → EReal} (hh : LowerSemicontinuous h) (hle : h ≤ f) :
    h ≤
      (fun x =>
        ⨆ h' :
          {h : (Fin n → Real) → EReal // LowerSemicontinuous h ∧ h ≤ f}, h'.1 x) := by
  intro x
  exact
    le_iSup (fun h' :
        {h : (Fin n → Real) → EReal // LowerSemicontinuous h ∧ h ≤ f} => h'.1 x)
      ⟨h, hh, hle⟩

/-- Every extended-real-valued coordinate function has a greatest lower semicontinuous
minorant, witnessed by the pointwise supremum of all its lower semicontinuous minorants. -/
theorem exists_lowerSemicontinuousHull {n : Nat} (f : (Fin n → Real) → EReal) :
    ∃ g : (Fin n → Real) → EReal,
      LowerSemicontinuous g ∧ g ≤ f ∧
        ∀ h : (Fin n → Real) → EReal, LowerSemicontinuous h → h ≤ f → h ≤ g := by
  classical
  let g : (Fin n → Real) → EReal :=
    fun x =>
      ⨆ h :
        {h : (Fin n → Real) → EReal // LowerSemicontinuous h ∧ h ≤ f}, h.1 x
  refine ⟨g, ?_, ?_, ?_⟩
  · simpa [g] using (lscHull_candidate_lsc (f := f))
  · simpa [g] using (lscHull_candidate_le (f := f))
  · intro h hh hle
    simpa [g] using (lscHull_candidate_max (f := f) (h := h) hh hle)

/-- The lower semicontinuous hull, chosen from the greatest-minorant specification. -/
@[expose] noncomputable def lowerSemicontinuousHull {n : Nat} (f : (Fin n → Real) → EReal) :
    (Fin n → Real) → EReal := by
  classical
  exact Classical.choose (exists_lowerSemicontinuousHull (n := n) f)

/-- The chosen lower semicontinuous hull equals the supremum of lower semicontinuous minorants. -/
theorem lowerSemicontinuousHull_eq_envelope {n : Nat} (f : (Fin n → ℝ) → EReal) :
    lowerSemicontinuousHull f = ERealFunction.lowerSemicontinuousEnvelope f := by
  have hHull := Classical.choose_spec (exists_lowerSemicontinuousHull f)
  have hEnvelope := ERealFunction.lowerSemicontinuousHull_isGreatest f
  exact le_antisymm (hEnvelope.2 ⟨hHull.1, hHull.2.1⟩)
    (hHull.2.2 _ hEnvelope.1.1 hEnvelope.1.2)

/-- A lower semicontinuous function equals its lower semicontinuous hull. -/
lemma lowerSemicontinuousHull_eq_of_lsc {n : Nat} {f : (Fin n → Real) → EReal}
    (hls : LowerSemicontinuous f) :
    lowerSemicontinuousHull f = f := by
  rw [lowerSemicontinuousHull_eq_envelope]
  have hGreatest := ERealFunction.lowerSemicontinuousHull_isGreatest f
  exact le_antisymm hGreatest.1.2 (hGreatest.2 ⟨hls, le_rfl⟩)
