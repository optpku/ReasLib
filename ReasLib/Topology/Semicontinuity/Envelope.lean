module

public import Mathlib.Topology.Instances.EReal.Lemmas

public import ReasLib.Analysis.Order.LiminfAt

public section

universe u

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
        fun x ↦ ⨆ g : {g : X → EReal // g ∈ lowerSemicontinuousMinorants f}, g.1 x := by
    funext x
    rw [lowerSemicontinuousEnvelope_apply]
    apply le_antisymm
    · refine sSup_le fun y hy ↦ ?_
      rcases hy with ⟨g, hg, rfl⟩
      exact le_iSup_of_le ⟨g, hg⟩ le_rfl
    · refine iSup_le fun g ↦ ?_
      exact le_sSup ⟨g.1, g.2, rfl⟩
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
