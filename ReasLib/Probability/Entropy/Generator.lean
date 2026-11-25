module

public import ReasLib.Probability.Entropy.Dynamical
import ReasLib.Probability.Entropy.Finite
import ReasLib.Probability.Entropy.Subadditivity
import ReasLib.InformationTheory.Entropy
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.PNatToNat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory BigOperators Topology

noncomputable section

namespace MeasurableFinpartition

/-- Take the union of the atoms indexed by a finite set of partition
labels. -/
private def blockPartsUnion {Ω : Type*} [MeasurableSpace Ω] (part : MeasurableFinpartition Ω)
    (U : Finset part.parts) : Set Ω :=
  ⋃ A ∈ U, (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω))

/-- A finite union of atoms of a measurable finite partition is
measurable. -/
private theorem measurableSet_blockPartsUnionCurrent {Ω : Type*} [MeasurableSpace Ω]
    (part : MeasurableFinpartition Ω) (U : Finset part.parts) :
    MeasurableSet (blockPartsUnion part U) := by
  -- Proof comment: each selected block atom is measurable, and there are finitely many of them.
  classical
  unfold blockPartsUnion
  exact MeasurableSet.iUnion fun A ↦ MeasurableSet.iUnion fun _ ↦ A.1.2

/-- A block approximation records a positive block length, a finite selection of its atoms,
and a candidate carrier set. -/
structure BlockApproximationData {Ω : Type*} [MeasurableSpace Ω] {τ : Ω → Ω}
    (hτ : Measurable τ) (part : MeasurableFinpartition Ω) where
  /-- The positive length of the block partition. -/
  length : ℕ+
  /-- The selected atoms of the block partition. -/
  atoms : Finset ((part.block τ hτ length).parts)
  /-- The set proposed as the approximation. -/
  carrier : Set Ω

/-- A finite selection of atoms of a positive-length block gives an approximation whose
carrier is the union of those atoms. -/
def BlockApproximationData.ofAtoms {Ω : Type*} [MeasurableSpace Ω] {τ : Ω → Ω}
    (hτ : Measurable τ) (part : MeasurableFinpartition Ω)
    (N : ℕ+) (U : Finset (part.block τ hτ N).parts) : BlockApproximationData hτ part where
  length := N
  atoms := U
  carrier := ⋃ A ∈ U, (A.1 : Set Ω)

/-- A block approximation is good for `s` with error `ε` if its carrier is exactly the union
of its selected atoms and its symmetric difference with `s` has measure less than `ofReal ε`. -/
def BlockApproximationGood {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {τ : Ω → Ω} (hτ : Measurable τ) (part : MeasurableFinpartition Ω)
    (s : Set Ω) (ε : ℝ) (approx : BlockApproximationData hτ part) : Prop :=
  approx.carrier = (⋃ A ∈ approx.atoms, (A.1 : Set Ω)) ∧
    P ((s \ approx.carrier) ∪ (approx.carrier \ s)) < ENNReal.ofReal ε

/-- A point belongs to the atom selected by the canonical coding of a
measurable finite partition. -/
private theorem mem_toSimpleFunc_atom {Ω : Type*} [MeasurableSpace Ω]
    (part : MeasurableFinpartition Ω) (ω : Ω) :
    ω ∈ (((part.toSimpleFunc ω).1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω) := by
  exact (mem_atom_iff_toSimpleFunc_eq part).2 rfl

/-- The preimage of a value set under a finite-valued code is the union
of those atoms of the associated `ofSimpleFunc` partition whose remembered values lie in that
value set. -/
private theorem preimage_eq_biUnion_parts_filter_of_ofSimpleFuncFiberValue {Ω : Type*}
    [MeasurableSpace Ω] {α : Type*} (g : SimpleFunc Ω α) (S : Set α)
    [DecidablePred fun A : (MeasurableFinpartition.ofSimpleFunc g).parts =>
      ofSimpleFuncFiberValue g A ∈ S] :
    g ⁻¹' S =
      blockPartsUnion (MeasurableFinpartition.ofSimpleFunc g)
        ((MeasurableFinpartition.ofSimpleFunc g).parts.attach.filter
          (fun A ↦ ofSimpleFuncFiberValue g A ∈ S)) := by
  ext ω
  constructor
  · intro hω
    -- Proof comment: choose the atom selected by `ω`; its remembered fiber value is exactly
    -- `g ω`, so that atom appears in the filtered union.
    let A : (MeasurableFinpartition.ofSimpleFunc g).parts :=
      (MeasurableFinpartition.ofSimpleFunc g).toSimpleFunc ω
    refine Set.mem_iUnion.2 ⟨A, ?_⟩
    refine Set.mem_iUnion.2 ?_
    have hvalue : g ω = ofSimpleFuncFiberValue g A := by
      simpa [A] using congrArg (fun f : Ω → α ↦ f ω)
        (simpleFunc_eq_ofSimpleFuncFiberValue_comp_toSimpleFunc g)
    refine ⟨by simpa [A, hvalue] using hω, ?_⟩
    exact mem_toSimpleFunc_atom (MeasurableFinpartition.ofSimpleFunc g) ω
  · intro hω
    rcases Set.mem_iUnion.1 hω with ⟨A, hω⟩
    rcases Set.mem_iUnion.1 hω with ⟨hA, hωA⟩
    have hAS : ofSimpleFuncFiberValue g A ∈ S := (Finset.mem_filter.mp hA).2
    have hvalue : g ω = ofSimpleFuncFiberValue g A := by
      have : ω ∈ g ⁻¹' ({ofSimpleFuncFiberValue g A} : Set α) := by
        simpa [ofSimpleFuncFiberValue_spec g A] using hωA
      simpa using this
    simpa [hvalue] using hAS

/-- A finite union of atoms of `MeasurableFinpartition.ofSimpleFunc g`
is the preimage of the corresponding finite set of remembered values. -/
private theorem blockPartsUnion_eq_preimage_image_of_ofSimpleFuncFiberValue
    {Ω : Type*} [MeasurableSpace Ω] {α : Type*} [DecidableEq α] (g : SimpleFunc Ω α)
    (U : Finset (MeasurableFinpartition.ofSimpleFunc g).parts) :
    blockPartsUnion (MeasurableFinpartition.ofSimpleFunc g) U =
      g ⁻¹' (↑(U.image (ofSimpleFuncFiberValue g)) : Set α) := by
  ext ω
  constructor
  · intro hω
    -- Proof comment: a point in the chosen union lies in one selected atom, so its value is one
    -- of the remembered labels carried by `U`.
    rcases Set.mem_iUnion.1 hω with ⟨A, hω⟩
    rcases Set.mem_iUnion.1 hω with ⟨hA, hωA⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨A, hA, ?_⟩)
    have hvalue : g ω = ofSimpleFuncFiberValue g A := by
      have : ω ∈ g ⁻¹' ({ofSimpleFuncFiberValue g A} : Set α) := by
        simpa [ofSimpleFuncFiberValue_spec g A] using hωA
      simpa using this
    exact hvalue.symm
  · intro hω
    have hω' : g ω ∈ U.image (ofSimpleFuncFiberValue g) := Finset.mem_coe.1 hω
    rcases Finset.mem_image.1 hω' with ⟨A, hA, hvalue⟩
    refine Set.mem_iUnion.2 ⟨A, Set.mem_iUnion.2 ⟨hA, ?_⟩⟩
    have : ω ∈ g ⁻¹' ({ofSimpleFuncFiberValue g A} : Set α) := by
      simpa [hvalue] using (show g ω ∈ ({g ω} : Set α) by simp)
    simpa [ofSimpleFuncFiberValue_spec g A] using this

/-- Truncate a long block word to its initial shorter prefix. -/
private def prefixRestriction {α : Type*} {N M : ℕ+} (hNM : N ≤ M) :
    (Fin M → α) → (Fin N → α) :=
  fun w i ↦ w (Fin.castLE ((PNat.coe_le_coe N M).2 hNM) i)

/-- The short transparent block code is the truncation of any longer
transparent block code. -/
private theorem prefixBlockCode_eq_prefixRestriction {Ω : Type*} [MeasurableSpace Ω]
    {τ : Ω → Ω} (hτ : Measurable τ) (part : MeasurableFinpartition Ω) {N M : ℕ+} (hNM : N ≤ M) :
    blockCode τ hτ part N =
      fun ω ↦ prefixRestriction hNM (blockCode τ hτ part M ω) := by
  -- Proof comment: both sides read off the same first `N` iterates of `τ`.
  funext ω i
  simp [prefixRestriction, blockCode]

/-- The measurable sets determined by one finite prefix code form a
member of the reusable prefix-code approximation family. -/
private def prefixBlockPreimageFamily {Ω : Type*} [MeasurableSpace Ω] {τ : Ω → Ω}
    (hτ : Measurable τ) (part : MeasurableFinpartition Ω) : Set (Set Ω) :=
  Set.range fun p : Σ n : ℕ+, Set (Fin n → part.parts) ↦
    (blockCode τ hτ part p.1) ⁻¹' p.2

/-- Every member of the prefix-code approximation family is measurable.
-/
private theorem measurableSet_of_mem_prefixBlockPreimageFamily {Ω : Type*} [MeasurableSpace Ω]
    {τ : Ω → Ω} (hτ : Measurable τ) (part : MeasurableFinpartition Ω) {s : Set Ω}
    (hs : s ∈ prefixBlockPreimageFamily hτ part) :
    MeasurableSet s := by
  rcases hs with ⟨⟨N, S⟩, rfl⟩
  -- Proof comment: every family member is a prefix-code preimage of a discrete subset.
  exact (blockCode τ hτ part N).measurable (MeasurableSet.of_discrete (s := S))

/-- The prefix-code approximation family is an algebra of sets. -/
private theorem isSetAlgebra_prefixBlockPreimageFamily {Ω : Type*} [MeasurableSpace Ω]
    {τ : Ω → Ω} (hτ : Measurable τ) (part : MeasurableFinpartition Ω) :
    IsSetAlgebra (prefixBlockPreimageFamily hτ part) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · -- Proof comment: the empty set is the preimage of the empty subset of a one-step code space.
    refine Set.mem_range.mpr ⟨⟨(1 : ℕ+), (∅ : Set (Fin (1 : ℕ+) → part.parts))⟩, ?_⟩
    ext ω
    rfl
  · rintro s ⟨⟨N, S⟩, rfl⟩
    -- Proof comment: complements stay at the same block length by complementing the code subset.
    refine Set.mem_range.mpr ⟨⟨N, Sᶜ⟩, ?_⟩
    ext ω
    simp
  · rintro s t ⟨⟨N, S⟩, rfl⟩ ⟨⟨M, T⟩, rfl⟩
    let K : ℕ+ := max N M
    let S' : Set (Fin K → part.parts) :=
      {w | prefixRestriction (show N ≤ K from le_max_left N M) w ∈ S}
    let T' : Set (Fin K → part.parts) :=
      {w | prefixRestriction (show M ≤ K from le_max_right N M) w ∈ T}
    -- Proof comment: raise both prefix constraints to one common block length, then take the
    -- union there.
    refine Set.mem_range.mpr ⟨⟨K, S' ∪ T'⟩, ?_⟩
    ext ω
    simp [S', T',
      prefixBlockCode_eq_prefixRestriction (hτ := hτ) (part := part)
        (hNM := show N ≤ K from le_max_left N M),
      prefixBlockCode_eq_prefixRestriction (hτ := hτ) (part := part)
        (hNM := show M ≤ K from le_max_right N M)]

/-- Each generator atom already belongs to the reusable prefix-code
approximation family. -/
private theorem iterateAtom_mem_prefixBlockPreimageFamily {Ω : Type*} [MeasurableSpace Ω]
    {τ : Ω → Ω} (hτ : Measurable τ) (part : MeasurableFinpartition Ω) (k : ℕ)
    (A : part.parts) :
    (τ^[k]) ⁻¹' (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) ∈
      prefixBlockPreimageFamily hτ part := by
  -- Proof comment: the `k`-th iterate atom is the event that the `k`-th coordinate of the
  -- length-`k+1` prefix word equals `A`.
  refine Set.mem_range.mpr ⟨⟨⟨k + 1, Nat.succ_pos _⟩, {w | w ⟨k, Nat.lt_succ_self k⟩ = A}⟩, ?_⟩
  ext ω
  change part.toSimpleFunc ((τ^[k]) ω) = A ↔ ((τ^[k]) ω) ∈
    (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω))
  simpa using (mem_atom_iff_toSimpleFunc_eq part (A := A) (ω := (τ^[k]) ω)).symm

/-- Two points in the same partition atom have the same canonical
partition code. -/
private theorem toSimpleFunc_eq_of_mem_atom {Ω : Type*} [MeasurableSpace Ω]
    (part : MeasurableFinpartition Ω) {A : part.parts} {ω ω' : Ω}
    (hω : ω ∈ (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)))
    (hω' : ω' ∈ (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω))) :
    part.toSimpleFunc ω = part.toSimpleFunc ω' := by
  -- Proof comment: both points are coded by the unique atom `A` containing them.
  rw [(mem_atom_iff_toSimpleFunc_eq part).mp hω, (mem_atom_iff_toSimpleFunc_eq part).mp hω']

/-- The prefix-code approximation family generated by all finite block
codes already generates the ambient measurable space under the generator hypothesis. -/
private theorem generateFrom_prefixBlockPreimageFamily_eq {Ω : Type*} [MeasurableSpace Ω]
    {τ : Ω → Ω} (hτ : Measurable τ) (part : MeasurableFinpartition Ω)
    (hgen : IsGenerator τ part) :
    MeasurableSpace.generateFrom (prefixBlockPreimageFamily hτ part) = ‹MeasurableSpace Ω› := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · intro s hs
    exact measurableSet_of_mem_prefixBlockPreimageFamily hτ part hs
  · let 𝒢 : Set (Set Ω) :=
      ⋃ n : ℕ,
        Set.range fun A : part.parts ↦
          (τ^[n]) ⁻¹' ((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)
    have hsubset : 𝒢 ⊆ prefixBlockPreimageFamily hτ part := by
      intro s hs
      rw [Set.mem_iUnion] at hs
      rcases hs with ⟨k, hs⟩
      rcases hs with ⟨A, rfl⟩
      exact iterateAtom_mem_prefixBlockPreimageFamily hτ part k A
    calc
      ‹MeasurableSpace Ω› = MeasurableSpace.generateFrom 𝒢 := by
        simpa [IsGenerator] using hgen.symm
      _ ≤ MeasurableSpace.generateFrom (prefixBlockPreimageFamily hτ part) :=
        MeasurableSpace.generateFrom_mono hsubset

/-- Every measurable set can be approximated in measure by a union of
atoms of one sufficiently long block partition of a generating partition. -/
theorem exists_blockApproximation_of_isGenerator
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : Measurable τ) (part : MeasurableFinpartition Ω)
    (hgen : IsGenerator τ part) {s : Set Ω} (hs : MeasurableSet s) {ε : ℝ} (hε : 0 < ε) :
    ∃ approx : BlockApproximationData hτ part,
      BlockApproximationGood P hτ part s ε approx := by
  classical
  let 𝒜 : Set (Set Ω) := prefixBlockPreimageFamily hτ part
  have h𝒜 : IsSetAlgebra 𝒜 := isSetAlgebra_prefixBlockPreimageFamily hτ part
  have hgen𝒜 :
      MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace Ω› :=
    generateFrom_prefixBlockPreimageFamily_eq hτ part hgen
  let hdense : P.MeasureDense 𝒜 :=
    Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (μ := P) (𝒜 := 𝒜) h𝒜 hgen𝒜.symm
  rcases hdense.fin_meas_approx hs (measure_ne_top P s) ε hε with ⟨t, ht, -, hclose⟩
  rcases ht with ⟨⟨N, S⟩, rfl⟩
  let U : Finset (part.block τ hτ N).parts :=
    (part.block τ hτ N).parts.attach.filter
      (fun A ↦ ofSimpleFuncFiberValue (blockCode τ hτ part N) A ∈ S)
  have hpreimage :
      (blockCode τ hτ part N) ⁻¹' S = blockPartsUnion (part.block τ hτ N) U := by
    -- Proof comment: rewrite the approximating prefix-code event as the corresponding finite
    -- union of nonempty block atoms.
    exact preimage_eq_biUnion_parts_filter_of_ofSimpleFuncFiberValue
      (g := blockCode τ hτ part N) (S := S)
  refine ⟨BlockApproximationData.ofAtoms hτ part N U, ?_⟩
  constructor
  · rfl
  · -- Proof comment: the `MeasureDense` approximation is exactly the claimed small symmetric
    -- difference after rewriting the chosen prefix-code preimage.
    simpa [BlockApproximationData.ofAtoms, Set.symmDiff_def, hpreimage, blockPartsUnion] using hclose

/-- Every measurable event can be approximated in measure by a finite union of atoms from
one block of a generating partition. -/
theorem exists_union_blockAtoms_symmDiff_lt
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : Measurable τ) (part : MeasurableFinpartition Ω)
    (hgen : IsGenerator τ part) {s : Set Ω} (hs : MeasurableSet s) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ+, ∃ U : Finset (part.block τ hτ N).parts,
      let t : Set Ω := ⋃ A ∈ U, (A.1 : Set Ω)
      P ((s \ t) ∪ (t \ s)) < ENNReal.ofReal ε := by
  obtain ⟨approx, hcarrier, hclose⟩ :=
    exists_blockApproximation_of_isGenerator P hτ part hgen hs hε
  exact ⟨approx.length, approx.atoms, by simpa [hcarrier, blockPartsUnion] using hclose⟩

/-- A union of `N`-block atoms can be rewritten as a union of atoms of
any longer `M`-block partition. -/
private theorem exists_liftBlockPartsUnion_eq
    {Ω : Type*} [MeasurableSpace Ω] {τ : Ω → Ω} (hτ : Measurable τ)
    (part : MeasurableFinpartition Ω) {N M : ℕ+} (hNM : N ≤ M)
    (U : Finset (part.block τ hτ N).parts) :
    ∃ V : Finset (part.block τ hτ M).parts,
      blockPartsUnion (part.block τ hτ N) U =
        blockPartsUnion (part.block τ hτ M) V := by
  classical
  let shortValues : Finset (Fin N → part.parts) :=
    U.image (ofSimpleFuncFiberValue (blockCode τ hτ part N))
  let longValueSet : Set (Fin M → part.parts) :=
    {w | prefixRestriction hNM w ∈ (↑shortValues : Set (Fin N → part.parts))}
  let V : Finset (part.block τ hτ M).parts :=
    (part.block τ hτ M).parts.attach.filter
      (fun A ↦ ofSimpleFuncFiberValue (blockCode τ hτ part M) A ∈ longValueSet)
  refine ⟨V, ?_⟩
  calc
    blockPartsUnion (part.block τ hτ N) U =
        (blockCode τ hτ part N) ⁻¹' (↑shortValues : Set (Fin N → part.parts)) := by
      -- Proof comment: rewrite the short selected atoms as the preimage of their remembered
      -- short words.
      simpa [shortValues, block] using
        (blockPartsUnion_eq_preimage_image_of_ofSimpleFuncFiberValue
          (g := blockCode τ hτ part N) U)
    _ = (blockCode τ hτ part M) ⁻¹' longValueSet := by
      -- Proof comment: lifting to length `M` only asks that the longer block word has one of the
      -- chosen short prefixes.
      ext ω
      simp [longValueSet,
        prefixBlockCode_eq_prefixRestriction (hτ := hτ) (part := part) (hNM := hNM)]
    _ = blockPartsUnion (part.block τ hτ M) V := by
      -- Proof comment: convert the lifted long-word event back to the corresponding finite union
      -- of `M`-block atoms.
      exact preimage_eq_biUnion_parts_filter_of_ofSimpleFuncFiberValue
        (g := blockCode τ hτ part M) (S := longValueSet)

/-- The atomwise generator approximations can be promoted to one common
long block length while preserving a small total symmetric-difference budget. -/
private theorem existsCommonLengthBlockAtomApproximationFamily
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : Measurable τ) (part : MeasurableFinpartition Ω)
    (hgen : IsGenerator τ part) (q : MeasurableFinpartition Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ+, ∃ U : q.parts → Finset (part.block τ hτ N).parts,
      (∑ A : q.parts,
          P ((((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω) \
                blockPartsUnion (part.block τ hτ N) (U A)) ∪
              (blockPartsUnion (part.block τ hτ N) (U A) \
                (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω))))) <
        ENNReal.ofReal δ := by
  classical
  let δshare : ℝ := δ / (Fintype.card q.parts + 1)
  have hδshare : 0 < δshare := by
    dsimp [δshare]
    positivity
  have happrox :
      ∀ A : q.parts,
        ∃ N : ℕ+, ∃ V : Finset (part.block τ hτ N).parts,
          P ((((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω) \
                blockPartsUnion (part.block τ hτ N) V) ∪
              (blockPartsUnion (part.block τ hτ N) V \
                (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)))) <
            ENNReal.ofReal δshare := by
    intro A
    -- Proof comment: approximate each competitor atom separately by one finite union of block
    -- atoms of the generator.
    rcases exists_blockApproximation_of_isGenerator
        (P := P) (hτ := hτ) (part := part) hgen
        (s := ((A.1 : Subtype _) : Set Ω)) A.1.2 hδshare with
      ⟨approx, hgood⟩
    exact ⟨approx.length, approx.atoms, by
      simpa [hgood.1, blockPartsUnion] using hgood.2⟩
  choose N₀ U₀ hU₀ using happrox
  let Nmax : ℕ := Finset.sup Finset.univ fun A : q.parts ↦ ((N₀ A : ℕ+) : ℕ)
  let N : ℕ+ := ⟨max Nmax 1, by positivity⟩
  have hN₀ : ∀ A : q.parts, N₀ A ≤ N := by
    intro A
    refine (PNat.coe_le_coe _ _).2 ?_
    show ((N₀ A : ℕ+) : ℕ) ≤ ((N : ℕ+) : ℕ)
    simpa [N] using
      le_trans
        (Finset.le_sup (s := Finset.univ)
          (f := fun B : q.parts ↦ ((N₀ B : ℕ+) : ℕ)) (by simp))
        (Nat.le_max_left Nmax 1)
  have hlift :
      ∀ A : q.parts,
        ∃ V : Finset (part.block τ hτ N).parts,
          blockPartsUnion (part.block τ hτ (N₀ A)) (U₀ A) =
            blockPartsUnion (part.block τ hτ N) V := by
    intro A
    exact exists_liftBlockPartsUnion_eq (hτ := hτ) (part := part) (hNM := hN₀ A) (U₀ A)
  choose U hU using hlift
  refine ⟨N, U, ?_⟩
  have hterm_le :
      ∀ A : q.parts,
        P ((((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω) \
              blockPartsUnion (part.block τ hτ N) (U A)) ∪
            (blockPartsUnion (part.block τ hτ N) (U A) \
              (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)))) ≤
          ENNReal.ofReal δshare := by
    intro A
    exact (by simpa [hU A] using (hU₀ A).le)
  calc
    ∑ A : q.parts,
        P ((((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω) \
              blockPartsUnion (part.block τ hτ N) (U A)) ∪
            (blockPartsUnion (part.block τ hτ N) (U A) \
              (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)))) ≤
        ∑ _A : q.parts, ENNReal.ofReal δshare := by
      exact Finset.sum_le_sum fun A _ ↦ hterm_le A
    _ = ENNReal.ofReal ((Fintype.card q.parts) • δshare) := by
      rw [ENNReal.ofReal_nsmul]
      simp
    _ < ENNReal.ofReal δ := by
      rw [ENNReal.ofReal_lt_ofReal_iff hδ]
      rw [nsmul_eq_mul]
      have hcard_lt : ((Fintype.card q.parts : ℕ) : ℝ) < Fintype.card q.parts + 1 := by
        exact_mod_cast Nat.lt_succ_self (Fintype.card q.parts)
      have hdiv_lt_one :
          ((Fintype.card q.parts : ℕ) : ℝ) / (Fintype.card q.parts + 1) < (1 : ℝ) := by
        exact (div_lt_one (by positivity)).2 hcard_lt
      have hmul_lt := mul_lt_mul_of_pos_right hdiv_lt_one hδ
      simpa [δshare, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul_lt

/-- A finite union has measure less than `ofReal ε` whenever the sum of the
measures of its members is less than `ofReal ε`. -/
private theorem measure_badApproxSet_lt_of_sum_lt
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] (bad : ι → Set Ω) {ε : ℝ}
    (hbad : (∑ i, P (bad i)) < ENNReal.ofReal ε) :
    P (⋃ i, bad i) < ENNReal.ofReal ε := by
  exact lt_of_le_of_lt (measure_iUnion_fintype_le P bad) hbad

/-- From a common-length family of block-atom approximants, build a
total label on long block atoms that agrees with `q.toSimpleFunc` outside the bad union. -/
private theorem exists_blockLabel_of_commonLengthApproximationFamily
    {Ω : Type*} [MeasurableSpace Ω] {τ : Ω → Ω} (hτ : Measurable τ)
    (part q : MeasurableFinpartition Ω) (N : ℕ+)
    (U : q.parts → Finset (part.block τ hτ N).parts) :
    ∃ ψ : (part.block τ hτ N).parts → q.parts,
      ∀ ⦃ω : Ω⦄,
        ω ∉
            ⋃ A : q.parts,
              ((((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω) \
                    blockPartsUnion (part.block τ hτ N) (U A)) ∪
                (blockPartsUnion (part.block τ hτ N) (U A) \
                  (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)))) →
        ψ ((part.block τ hτ N).toSimpleFunc ω) = q.toSimpleFunc ω := by
  classical
  let block := part.block τ hτ N
  let claimants : block.parts → Finset q.parts := fun B ↦
    Finset.univ.filter fun A : q.parts => B ∈ U A
  have hreps :
      ∀ B : block.parts,
        ∃ ω : Ω, ω ∈ (((B.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) := by
    intro B
    have hB_nonempty :
        ((((B.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) : Set Ω).Nonempty := by
      by_contra hB_nonempty
      apply block.ne_bot B.2
      ext ω
      simp [Set.not_nonempty_iff_eq_empty.mp hB_nonempty]
    exact hB_nonempty
  choose rep hrep using hreps
  let ψ : block.parts → q.parts := fun B ↦
    if hB : (claimants B).Nonempty then hB.choose else q.toSimpleFunc (rep B)
  refine ⟨ψ, ?_⟩
  intro ω hgood
  let A : q.parts := q.toSimpleFunc ω
  let B : block.parts := block.toSimpleFunc ω
  have hωA :
      ω ∈ (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) := by
    simpa [A] using mem_toSimpleFunc_atom q ω
  have hωB :
      ω ∈ (((B.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) := by
    simpa [B] using mem_toSimpleFunc_atom block ω
  have hnot_badA :
      ω ∉
        ((((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω) \
              blockPartsUnion block (U A)) ∪
          (blockPartsUnion block (U A) \
            (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)))) := by
    intro hbadA
    exact hgood <| Set.mem_iUnion.2 ⟨A, hbadA⟩
  have hω_unionA : ω ∈ blockPartsUnion block (U A) := by
    by_contra hω_unionA
    exact hnot_badA (by
      left
      exact ⟨hωA, hω_unionA⟩)
  have hB_mem : B ∈ U A := by
    rcases Set.mem_iUnion.1 hω_unionA with ⟨B', hω_unionA⟩
    rcases Set.mem_iUnion.1 hω_unionA with ⟨hB', hωB'⟩
    have hBB' : B = B' := by
      exact (mem_atom_iff_toSimpleFunc_eq block).mp hωB'
    simpa [hBB'] using hB'
  have hclaimants_nonempty : (claimants B).Nonempty := by
    refine ⟨A, ?_⟩
    simp [claimants, hB_mem]
  have hclaimants_eq :
      ∀ A' ∈ claimants B, A' = A := by
    intro A' hA'
    have hA'_mem : B ∈ U A' := (Finset.mem_filter.mp hA').2
    have hω_unionA' : ω ∈ blockPartsUnion block (U A') := by
      exact Set.mem_iUnion.2 ⟨B, Set.mem_iUnion.2 ⟨hA'_mem, hωB⟩⟩
    have hnot_badA' :
        ω ∉
          ((((A'.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω) \
                blockPartsUnion block (U A')) ∪
            (blockPartsUnion block (U A') \
              (((A'.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)))) := by
      intro hbadA'
      exact hgood <| Set.mem_iUnion.2 ⟨A', hbadA'⟩
    have hωA' :
        ω ∈ (((A'.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) := by
      by_contra hωA'
      exact hnot_badA' (by
        right
        exact ⟨hω_unionA', hωA'⟩)
    exact ((mem_atom_iff_toSimpleFunc_eq q).mp hωA').symm.trans (by rfl)
  have hψ_eq : ψ B = A := by
    dsimp [ψ]
    simp [hclaimants_nonempty]
    exact hclaimants_eq _ hclaimants_nonempty.choose_spec
  simpa [A, B] using hψ_eq

/-- The generator approximation can be packaged as one long-block
factor of `part` together with a rare `Option`-valued error code that exactly decodes the
competitor code `q.toSimpleFunc`. -/
private theorem existsDecodedBlockCodeWithSmallError
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : Measurable τ) (part : MeasurableFinpartition Ω)
    (hgen : IsGenerator τ part) (q : MeasurableFinpartition Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ+, ∃ ψ : (part.block τ hτ N).parts → q.parts,
      ∃ e : SimpleFunc Ω (Option q.parts),
        (q.toSimpleFunc = fun ω ↦
          Option.elim (e ω) (ψ ((part.block τ hτ N).toSimpleFunc ω)) id) ∧
        P {ω | e ω ≠ none} < ENNReal.ofReal δ := by
  classical
  rcases existsCommonLengthBlockAtomApproximationFamily
      (P := P) (hτ := hτ) (part := part) hgen q hδ with
    ⟨N, U, hU⟩
  rcases exists_blockLabel_of_commonLengthApproximationFamily
      (hτ := hτ) (part := part) (q := q) N U with
    ⟨ψ, hψ⟩
  let block : MeasurableFinpartition Ω := part.block τ hτ N
  let bad : Set Ω :=
    ⋃ A : q.parts,
      (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω) \
          blockPartsUnion block (U A)) ∪
        (blockPartsUnion block (U A) \
          (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)))
  have hbad_meas : MeasurableSet bad := by
    -- Proof comment: the bad region is a finite union of measurable symmetric differences.
    refine MeasurableSet.iUnion fun A ↦ ?_
    exact (A.1.2.diff (measurableSet_blockPartsUnionCurrent block (U A))).union
      ((measurableSet_blockPartsUnionCurrent block (U A)).diff A.1.2)
  let e : SimpleFunc Ω (Option q.parts) :=
    SimpleFunc.piecewise bad hbad_meas (q.toSimpleFunc.map some) (SimpleFunc.const Ω none)
  refine ⟨N, ψ, e, ?_⟩
  constructor
  · -- Proof comment: outside the bad region the block label is correct, and inside the bad
    -- region the error code stores the exact missing atom label.
    funext ω
    by_cases hω : ω ∈ bad
    · simp [e, hω]
    · have hψω : ψ (block.toSimpleFunc ω) = q.toSimpleFunc ω := hψ hω
      simp [e, hω, block, hψω]
  · have hbad_lt : P bad < ENNReal.ofReal δ := by
      -- Proof comment: finite subadditivity turns the atomwise budget into a global bad-region
      -- bound.
      exact measure_badApproxSet_lt_of_sum_lt P _ hU
    have hnonNone : {ω | e ω ≠ none} = bad := by
      ext ω
      by_cases hω : ω ∈ bad <;> simp [e, hω]
    simpa [hnonNone] using hbad_lt

/-- The block entropy of the pair code `(g, e)` is bounded by the sum
of the block entropies of `g` and `e`. -/
private theorem blockPartitionEntropy_pair_le_add
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : Measurable τ) {β : Type*} {γ : Type*}
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
    [Finite γ] [MeasurableSpace γ] [MeasurableSingletonClass γ] [Countable γ]
    (g : SimpleFunc Ω β) (e : SimpleFunc Ω γ) (n : ℕ+) :
    ((MeasurableFinpartition.ofSimpleFunc (g.pair e)).block τ hτ n).partitionEntropy P ≤
      ((MeasurableFinpartition.ofSimpleFunc g).block τ hτ n).partitionEntropy P +
        ((MeasurableFinpartition.ofSimpleFunc e).block τ hτ n).partitionEntropy P := by
  classical
  let gBlock : Ω → (Fin n → β) := fun ω i ↦ g ((τ^[i]) ω)
  let eBlock : Ω → (Fin n → γ) := fun ω i ↦ e ((τ^[i]) ω)
  let geBlock : Ω → (Fin n → β × γ) := fun ω i ↦ (g ((τ^[i]) ω), e ((τ^[i]) ω))
  let Ψ : (Fin n → β × γ) → (Fin n → β) × (Fin n → γ) :=
    fun s ↦ (fun i ↦ (s i).1, fun i ↦ (s i).2)
  have hΨinj : Function.Injective Ψ := by
    intro s t hst
    have hfst : (fun i ↦ (s i).1) = fun i ↦ (t i).1 := congrArg Prod.fst hst
    have hsnd : (fun i ↦ (s i).2) = fun i ↦ (t i).2 := congrArg Prod.snd hst
    funext i
    exact Prod.ext (by simpa using congrFun hfst i) (by simpa using congrFun hsnd i)
  have hgBlock : Measurable gBlock := by
    -- Proof comment: each block coordinate of `g` is measurable after iterating `τ`.
    refine measurable_pi_lambda _ fun i ↦ ?_
    exact g.measurable.comp (Measurable.iterate hτ i)
  have heBlock : Measurable eBlock := by
    -- Proof comment: the same coordinatewise measurability argument applies to `e`.
    refine measurable_pi_lambda _ fun i ↦ ?_
    exact e.measurable.comp (Measurable.iterate hτ i)
  have hgeBlock : Measurable geBlock := by
    -- Proof comment: pair the two measurable block-value maps coordinatewise.
    refine measurable_pi_lambda _ fun i ↦ ?_
    exact (g.measurable.comp (Measurable.iterate hτ i)).prodMk
      (e.measurable.comp (Measurable.iterate hτ i))
  have hgProbability : IsProbabilityMeasure (Measure.map gBlock P) := Measure.isProbabilityMeasure_map hgBlock.aemeasurable
  have heProbability : IsProbabilityMeasure (Measure.map eBlock P) := Measure.isProbabilityMeasure_map heBlock.aemeasurable
  have hpairProbability : IsProbabilityMeasure (Measure.map geBlock P) := Measure.isProbabilityMeasure_map hgeBlock.aemeasurable
  let geLaw : PMF (Fin n → β × γ) := (Measure.toPMF (Measure.map geBlock P) (h := hpairProbability))
  let pairLaw : PMF ((Fin n → β) × (Fin n → γ)) := PMF.map Ψ geLaw
  have hfstLaw : PMF.map Prod.fst pairLaw = (Measure.toPMF (Measure.map gBlock P) (h := hgProbability)) := by
    -- Proof comment: the first marginal of the block-pair law is exactly the block law of `g`.
    calc
      PMF.map Prod.fst pairLaw = PMF.map (Prod.fst ∘ Ψ) geLaw := by
        simp [pairLaw, PMF.map_comp]
      _ = PMF.map (fun s : Fin n → β × γ ↦ fun i ↦ (s i).1) geLaw := rfl
      _ = (Measure.toPMF (Measure.map gBlock P) (h := hgProbability)) := by
        symm
        apply PMF.toMeasure_injective
        rw [Measure.toPMF_toMeasure, ← PMF.toMeasure_map _ _ Measurable.of_discrete]
        unfold geLaw
        rw [Measure.toPMF_toMeasure, Measure.map_map Measurable.of_discrete hgeBlock]
        rfl
  have hsndLaw : PMF.map Prod.snd pairLaw = (Measure.toPMF (Measure.map eBlock P) (h := heProbability)) := by
    -- Proof comment: the second marginal of the block-pair law is exactly the block law of `e`.
    calc
      PMF.map Prod.snd pairLaw = PMF.map (Prod.snd ∘ Ψ) geLaw := by
        simp [pairLaw, PMF.map_comp]
      _ = PMF.map (fun s : Fin n → β × γ ↦ fun i ↦ (s i).2) geLaw := rfl
      _ = (Measure.toPMF (Measure.map eBlock P) (h := heProbability)) := by
        symm
        apply PMF.toMeasure_injective
        rw [Measure.toPMF_toMeasure, ← PMF.toMeasure_map _ _ Measurable.of_discrete]
        unfold geLaw
        rw [Measure.toPMF_toMeasure, Measure.map_map Measurable.of_discrete hgeBlock]
        rfl
  calc
    ((MeasurableFinpartition.ofSimpleFunc (g.pair e)).block τ hτ n).partitionEntropy P =
        entropy geLaw := by
      -- Proof comment: identify the pair-block partition with the Shannon entropy of its block
      -- value law.
      simpa [geLaw, geBlock, SimpleFunc.pair_apply] using
        (blockPartitionEntropy_ofSimpleFunc_eq_entropy_valueBlockLaw
          (μ := P) (hτ := hτ) (g := g.pair e) (n := n))
    _ = entropy pairLaw := by
      -- Proof comment: regroup each block word into the product of its first and second
      -- coordinate words through an injective relabeling.
      symm
      exact PMF.entropy_map_eq_of_injective geLaw Ψ hΨinj
    _ ≤ entropy (PMF.map Prod.fst pairLaw) + entropy (PMF.map Prod.snd pairLaw) := by
      exact entropy_le_entropy_map_fst_add_entropy_map_snd pairLaw
    _ = entropy ((Measure.toPMF (Measure.map gBlock P) (h := hgProbability))) + entropy ((Measure.toPMF (Measure.map eBlock P) (h := heProbability))) := by
      rw [hfstLaw, hsndLaw]
    _ = ((MeasurableFinpartition.ofSimpleFunc g).block τ hτ n).partitionEntropy P +
          ((MeasurableFinpartition.ofSimpleFunc e).block τ hτ n).partitionEntropy P := by
      -- Proof comment: convert both marginal block-value laws back to the corresponding block
      -- partition entropies.
      rw [← blockPartitionEntropy_ofSimpleFunc_eq_entropy_valueBlockLaw
          (μ := P) (hτ := hτ) (g := g) (n := n)]
      rw [← blockPartitionEntropy_ofSimpleFunc_eq_entropy_valueBlockLaw
          (μ := P) (hτ := hτ) (g := e) (n := n)]

/-- If a block code is pointwise decoded from two auxiliary codes, then
its block entropy is at most the sum of the two auxiliary block entropies. -/
private theorem blockPartitionEntropy_le_add_ofPointwiseDecode
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : Measurable τ) {α : Type*} {β : Type*} {γ : Type*}
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
    [Finite γ] [mγ : MeasurableSpace γ] [sγ : MeasurableSingletonClass γ] [Countable γ]
    (q : SimpleFunc Ω α) (g : SimpleFunc Ω β) (e : SimpleFunc Ω γ)
    (decode : β → γ → α)
    (hdecode : q = fun ω ↦ decode (g ω) (e ω)) (n : ℕ+) :
    ((MeasurableFinpartition.ofSimpleFunc q).block τ hτ n).partitionEntropy P ≤
      ((MeasurableFinpartition.ofSimpleFunc g).block τ hτ n).partitionEntropy P +
        ((MeasurableFinpartition.ofSimpleFunc e).block τ hτ n).partitionEntropy P := by
  classical
  let qBlock : Ω → (Fin n → α) := fun ω i ↦ q ((τ^[i]) ω)
  let geBlock : Ω → (Fin n → β × γ) := fun ω i ↦ (g ((τ^[i]) ω), e ((τ^[i]) ω))
  let decodeBlock : (Fin n → β × γ) → (Fin n → α) :=
    fun s i ↦ decode (s i).1 (s i).2
  have hqBlock : Measurable qBlock := by
    -- Proof comment: each decoded block coordinate is a measurable iterate of the original code
    -- `q`.
    refine measurable_pi_lambda _ fun i ↦ ?_
    exact q.measurable.comp (Measurable.iterate hτ i)
  have hgeBlock : Measurable geBlock := by
    -- Proof comment: the paired auxiliary block code is measurable coordinatewise.
    refine measurable_pi_lambda _ fun i ↦ ?_
    exact (g.measurable.comp (Measurable.iterate hτ i)).prodMk
      (e.measurable.comp (Measurable.iterate hτ i))
  have hdecodeBlock :
      qBlock = fun ω ↦ decodeBlock (geBlock ω) := by
    -- Proof comment: decode each time coordinate using the one-step pointwise identity.
    funext ω
    funext i
    have hstep := congrArg (fun f : Ω → α ↦ f ((τ^[i]) ω)) hdecode
    simpa [qBlock, geBlock, decodeBlock] using hstep
  have hqProbability : IsProbabilityMeasure (Measure.map qBlock P) := Measure.isProbabilityMeasure_map hqBlock.aemeasurable
  have hpairProbability : IsProbabilityMeasure (Measure.map geBlock P) := Measure.isProbabilityMeasure_map hgeBlock.aemeasurable
  have hdecodeLaw :
      Measure.toPMF (Measure.map qBlock P) (h := hqProbability) =
        PMF.map decodeBlock (Measure.toPMF (Measure.map geBlock P) (h := hpairProbability)) := by
    apply PMF.toMeasure_injective
    rw [Measure.toPMF_toMeasure, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
      Measure.toPMF_toMeasure, Measure.map_map Measurable.of_discrete hgeBlock]
    exact congrArg (fun f ↦ Measure.map f P) hdecodeBlock
  calc
    ((MeasurableFinpartition.ofSimpleFunc q).block τ hτ n).partitionEntropy P =
        entropy ((Measure.toPMF (Measure.map qBlock P) (h := hqProbability))) := by
      -- Proof comment: normalize the decoded block partition to the Shannon entropy of its block
      -- value law.
      simpa [qBlock] using
        (blockPartitionEntropy_ofSimpleFunc_eq_entropy_valueBlockLaw
          (μ := P) (hτ := hτ) (g := q) (n := n))
    _ = entropy (PMF.map decodeBlock ((Measure.toPMF (Measure.map geBlock P) (h := hpairProbability)))) := by
      rw [hdecodeLaw]
    _ ≤ entropy ((Measure.toPMF (Measure.map geBlock P) (h := hpairProbability))) := by
      exact PMF.entropy_map_le ((Measure.toPMF (Measure.map geBlock P) (h := hpairProbability))) decodeBlock
    _ = ((MeasurableFinpartition.ofSimpleFunc (g.pair e)).block τ hτ n).partitionEntropy P := by
      -- Proof comment: the paired auxiliary block law is exactly the block law of the one-step
      -- pair code `(g, e)`.
      symm
      simpa [geBlock, SimpleFunc.pair_apply] using
        (blockPartitionEntropy_ofSimpleFunc_eq_entropy_valueBlockLaw
          (μ := P) (hτ := hτ) (g := g.pair e) (n := n))
    _ ≤
        ((MeasurableFinpartition.ofSimpleFunc g).block τ hτ n).partitionEntropy P +
          ((MeasurableFinpartition.ofSimpleFunc e).block τ hτ n).partitionEntropy P := by
      exact blockPartitionEntropy_pair_le_add (P := P) (hτ := hτ) g e n

/-- The entropy of an `Option β`-valued pmf is controlled by the
binary mass of `none` plus the rare non-`none` mass times `log |β|`. -/
private theorem entropyOption_le_ofNonNoneMass {β : Type*} [Fintype β] (p : PMF (Option β)) :
    entropy p ≤
      ((Real.negMulLog ((p none).toReal) + Real.negMulLog (1 - (p none).toReal) +
          (1 - (p none).toReal) * Real.log (Fintype.card β)) : ℝ) := by
  classical
  have hnone_le_one : (p none).toReal ≤ 1 := by
    exact ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one none)
  have hsome_sum_real : ∑ b : β, (p (some b)).toReal = 1 - (p none).toReal := by
    have htotal :
        (p none).toReal + ∑ b : β, (p (some b)).toReal = 1 := by
      simpa [Fintype.sum_option, add_comm, add_left_comm, add_assoc] using PMF.sum_toReal_eq_one p
    linarith
  have hentropy_expand :
      entropy p =
        ((Real.negMulLog ((p none).toReal) +
            ∑ b : β, Real.negMulLog ((p (some b)).toReal) : ℝ) : EReal) := by
    -- Proof comment: split the finite entropy sum into the `none` atom and the `some` atoms.
    rw [entropy_eq_sum]
    congr 1
    simp [Fintype.sum_option, Real.negMulLog_def, add_comm, add_left_comm, add_assoc]
  by_cases hq : 1 - (p none).toReal = 0
  · have hpnone : (p none).toReal = 1 := by
      linarith
    have hsome_zero :
        ∀ b : β, (p (some b)).toReal = 0 := by
      intro b
      have hsum_zero : ∑ b : β, (p (some b)).toReal = 0 := by
        simpa [hq] using hsome_sum_real
      exact
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun b _ ↦ ENNReal.toReal_nonneg)).mp hsum_zero b (by simp)
    calc
      entropy p =
          ((Real.negMulLog ((p none).toReal) +
              ∑ b : β, Real.negMulLog ((p (some b)).toReal) : ℝ) : EReal) :=
        hentropy_expand
      _ ≤
          ((Real.negMulLog ((p none).toReal) + Real.negMulLog (1 - (p none).toReal) +
              (1 - (p none).toReal) * Real.log (Fintype.card β) : ℝ) : EReal) := by
        rw [hpnone]
        simp [hsome_zero]
  · set q : ℝ := 1 - (p none).toReal with hq_def
    have hq_pos : 0 < q := by
      have hq_nonneg' : 0 ≤ q := by
        dsimp [q]
        linarith
      exact lt_of_le_of_ne hq_nonneg' (by simpa [eq_comm] using hq)
    have hq_nonneg : 0 ≤ q := le_of_lt hq_pos
    let w : β → ENNReal := fun b ↦ ENNReal.ofReal ((p (some b)).toReal / q)
    have hw_sum_real : ∑ b : β, (p (some b)).toReal / q = 1 := by
      calc
        ∑ b : β, (p (some b)).toReal / q = (∑ b : β, (p (some b)).toReal) / q := by
          rw [Finset.sum_div]
        _ = q / q := by rw [hsome_sum_real, hq_def]
        _ = 1 := by
          field_simp [hq_pos.ne']
    have hw_sum : ∑ b : β, w b = 1 := by
      rw [show (∑ b : β, w b) =
          ENNReal.ofReal (∑ b : β, (p (some b)).toReal / q) by
        simpa [w] using
          (ENNReal.ofReal_sum_of_nonneg
            (s := Finset.univ)
            (f := fun b : β ↦ (p (some b)).toReal / q)
            (fun b _ ↦ by positivity)).symm]
      rw [hw_sum_real]
      simp
    let r : PMF β := PMF.ofFintype w hw_sum
    have hr_apply (b : β) : (r b).toReal = (p (some b)).toReal / q := by
      have hw_nonneg : 0 ≤ (p (some b)).toReal / q := by
        positivity
      simp [r, w, PMF.ofFintype_apply, hw_nonneg]
    have hsome_negMulLog :
        ∑ b : β, Real.negMulLog ((p (some b)).toReal) =
          Real.negMulLog q + q * ∑ b : β, Real.negMulLog ((r b).toReal) := by
      -- Proof comment: normalize the `some` masses by their total mass `q` and factor each
      -- Shannon contribution through `Real.negMulLog_mul`.
      calc
        ∑ b : β, Real.negMulLog ((p (some b)).toReal) =
            ∑ b : β, Real.negMulLog (q * (r b).toReal) := by
          refine Finset.sum_congr rfl ?_
          intro b hb
          have hmul : q * (r b).toReal = (p (some b)).toReal := by
            rw [hr_apply b]
            field_simp [hq_pos.ne']
          rw [← hmul]
        _ =
            ∑ b : β,
              ((r b).toReal * Real.negMulLog q + q * Real.negMulLog ((r b).toReal)) := by
          refine Finset.sum_congr rfl ?_
          intro b hb
          rw [Real.negMulLog_mul]
        _ =
            (∑ b : β, (r b).toReal) * Real.negMulLog q +
              q * ∑ b : β, Real.negMulLog ((r b).toReal) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
        _ = Real.negMulLog q + q * ∑ b : β, Real.negMulLog ((r b).toReal) := by
          simp [PMF.sum_toReal_eq_one r]
    have hr_entropy :
        entropy r = ((∑ b : β, Real.negMulLog ((r b).toReal) : ℝ) : EReal) := by
      rw [entropy_eq_sum]
      simp [Real.negMulLog_def]
    have hr_bound :
        ∑ b : β, Real.negMulLog ((r b).toReal) ≤ Real.log (Fintype.card β) := by
      exact EReal.coe_le_coe_iff.mp <| by
        rw [← hr_entropy]
        exact entropy_le_log_card r
    have hsome_bound :
        ∑ b : β, Real.negMulLog ((p (some b)).toReal) ≤
          Real.negMulLog q + q * Real.log (Fintype.card β) := by
      calc
        ∑ b : β, Real.negMulLog ((p (some b)).toReal) =
            Real.negMulLog q + q * ∑ b : β, Real.negMulLog ((r b).toReal) :=
          hsome_negMulLog
        _ ≤ Real.negMulLog q + q * Real.log (Fintype.card β) := by
          gcongr
    calc
      entropy p =
          ((Real.negMulLog ((p none).toReal) +
              ∑ b : β, Real.negMulLog ((p (some b)).toReal) : ℝ) : EReal) :=
        hentropy_expand
      _ ≤
          ((Real.negMulLog ((p none).toReal) + (Real.negMulLog q +
              q * Real.log (Fintype.card β)) : ℝ) : EReal) := by
        apply EReal.coe_le_coe
        linarith [hsome_bound]
      _ =
          ((Real.negMulLog ((p none).toReal) + Real.negMulLog (1 - (p none).toReal) +
              (1 - (p none).toReal) * Real.log (Fintype.card β) : ℝ) : EReal) := by
        simp [q, add_assoc]

/-- The length-one block partition has the same entropy as the original
partition. -/
private theorem blockPartitionEntropy_one_eq_partitionEntropy
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : MeasurePreserving τ P P) (part : MeasurableFinpartition Ω) :
    (part.block τ hτ.measurable 1).partitionEntropy P = part.partitionEntropy P := by
  classical
  let oneCode : SimpleFunc Ω (Fin 1 → part.parts) :=
    blockCode τ hτ.measurable part (1 : ℕ+)
  let constCode : part.parts → (Fin 1 → part.parts) := fun a _ ↦ a
  have hconstCode_injective : Function.Injective constCode := by
    intro a b hab
    exact congrFun hab 0
  have honeCode :
      oneCode = fun ω ↦ constCode (part.toSimpleFunc ω) := by
    -- Proof comment: a `Fin 1` block records only the time-`0` atom of `part`.
    funext ω
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp [oneCode, constCode, blockCode]
  have hpartProbability : IsProbabilityMeasure (Measure.map part.toSimpleFunc P) := Measure.isProbabilityMeasure_map part.toSimpleFunc.aemeasurable
  have honeProbability : IsProbabilityMeasure (Measure.map oneCode P) := Measure.isProbabilityMeasure_map oneCode.aemeasurable
  have hblockLaw :
      (part.block τ hτ.measurable 1).partitionEntropy P =
        entropy ((Measure.toPMF (Measure.map oneCode P) (h := honeProbability))) := by
    -- Proof comment: normalize the singleton block partition to the entropy of its block-value
    -- law.
    rw [block_eq_ofSimpleFunc_blockCode (hτ := hτ.measurable) (part := part) (n := (1 : ℕ+))]
    simpa [oneCode] using
      (partitionEntropy_ofSimpleFunc_eq_entropy_law (P := P) (g := oneCode))
  have hmapLaw :
      (Measure.toPMF (Measure.map oneCode P) (h := honeProbability)) = PMF.map constCode (part.toPMF P) := by
    -- Proof comment: the singleton block law is the pushforward of the one-step partition law by
    -- the constant-on-`Fin 1` relabeling.
    apply PMF.toMeasure_injective
    rw [Measure.toPMF_toMeasure, ← PMF.toMeasure_map _ _ Measurable.of_discrete]
    unfold toPMF
    rw [Measure.toPMF_toMeasure, Measure.map_map Measurable.of_discrete part.toSimpleFunc.measurable]
    exact congrArg (fun f ↦ Measure.map f P) honeCode
  calc
    (part.block τ hτ.measurable 1).partitionEntropy P =
        entropy ((Measure.toPMF (Measure.map oneCode P) (h := honeProbability))) := hblockLaw
    _ = entropy (PMF.map constCode (part.toPMF P)) := by
      rw [hmapLaw]
    _ = entropy (part.toPMF P) := by
      exact PMF.entropy_map_eq_of_injective (part.toPMF P) constCode hconstCode_injective
    _ = part.partitionEntropy P := by
      rw [MeasurableFinpartition.partitionEntropy_def]

/-- Adding one more time coordinate to a block increases the block
entropy by at most one copy of the one-step partition entropy. -/
private theorem blockPartitionEntropy_succ_le_add_partitionEntropy
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : MeasurePreserving τ P P) (part : MeasurableFinpartition Ω) (n : ℕ+) :
    (part.block τ hτ.measurable (n + 1)).partitionEntropy P ≤
      part.partitionEntropy P + (part.block τ hτ.measurable n).partitionEntropy P := by
  classical
  let q : SimpleFunc Ω (Fin (n + 1) → part.parts) :=
    blockCode τ hτ.measurable part (n + 1)
  let g : SimpleFunc Ω (Fin n → part.parts) :=
    blockCode τ hτ.measurable part n
  let e : SimpleFunc Ω part.parts :=
    part.toSimpleFunc.comp (τ^[n]) (Measurable.iterate hτ.measurable n)
  have hdecode : q = (fun ω : Ω ↦ (Fin.snoc (g ω) (e ω) : Fin (n + 1) → part.parts)) := by
    -- Proof comment: an `(n + 1)`-block is the `n`-prefix together with the final shifted atom.
    funext ω
    funext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simp [q, g, blockCode]
    · simp [q, e, blockCode]
  have hshiftEntropy :
      (MeasurableFinpartition.ofSimpleFunc e).partitionEntropy P = part.partitionEntropy P := by
    have heProbability : IsProbabilityMeasure (Measure.map e P) := Measure.isProbabilityMeasure_map e.aemeasurable
    have hpartProbability : IsProbabilityMeasure (Measure.map part.toSimpleFunc P) := Measure.isProbabilityMeasure_map part.toSimpleFunc.aemeasurable
    have hmap :
        Measure.map e P = Measure.map part.toSimpleFunc P := by
      -- Proof comment: the final coordinate has the same law as the time-`0` partition because
      -- the iterate `τ^[n]` preserves `P`.
      calc
        Measure.map e P = Measure.map part.toSimpleFunc (Measure.map (τ^[n]) P) := by
          simpa [e, Function.comp] using
            (Measure.map_map part.toSimpleFunc.measurable
              (Measurable.iterate hτ.measurable n) (μ := P)).symm
        _ = Measure.map part.toSimpleFunc P := by
          rw [(hτ.iterate n).map_eq]
    have hpmf :
        (Measure.toPMF (Measure.map e P) (h := heProbability)) = (Measure.toPMF (Measure.map part.toSimpleFunc P) (h := hpartProbability)) := by
      apply PMF.toMeasure_injective
      simpa only [Measure.toPMF_toMeasure] using hmap
    calc
      (MeasurableFinpartition.ofSimpleFunc e).partitionEntropy P =
          entropy ((Measure.toPMF (Measure.map e P) (h := heProbability))) := by
        -- Proof comment: rewrite the shifted one-step partition entropy to the entropy of its
        -- pushed-forward law.
        simpa [e] using (partitionEntropy_ofSimpleFunc_eq_entropy_law (P := P) (g := e))
      _ = entropy ((Measure.toPMF (Measure.map part.toSimpleFunc P) (h := hpartProbability))) := by
        rw [hpmf]
      _ = entropy (part.toPMF P) := by
        rw [MeasurableFinpartition.toPMF]
      _ = part.partitionEntropy P := by
        rw [MeasurableFinpartition.partitionEntropy_def]
  have hdecodeEntropy :
      (MeasurableFinpartition.ofSimpleFunc q).partitionEntropy P ≤
        (MeasurableFinpartition.ofSimpleFunc g).partitionEntropy P +
          (MeasurableFinpartition.ofSimpleFunc e).partitionEntropy P := by
    have hblock :=
      blockPartitionEntropy_le_add_ofPointwiseDecode
        (P := P) (hτ := hτ.measurable) (q := q) (g := g) (e := e)
        (decode := fun s a ↦ (Fin.snoc s a : Fin (n + 1) → part.parts)) hdecode (1 : ℕ+)
    -- Proof comment: reduce the decoded one-block estimate back to the original one-step
    -- partition entropies.
    calc
      (MeasurableFinpartition.ofSimpleFunc q).partitionEntropy P =
          ((MeasurableFinpartition.ofSimpleFunc q).block τ hτ.measurable 1).partitionEntropy P := by
        symm
        exact blockPartitionEntropy_one_eq_partitionEntropy
          (P := P) (hτ := hτ) (part := MeasurableFinpartition.ofSimpleFunc q)
      _ ≤
          ((MeasurableFinpartition.ofSimpleFunc g).block τ hτ.measurable 1).partitionEntropy P +
            ((MeasurableFinpartition.ofSimpleFunc e).block τ hτ.measurable 1).partitionEntropy P := hblock
      _ =
          (MeasurableFinpartition.ofSimpleFunc g).partitionEntropy P +
            ((MeasurableFinpartition.ofSimpleFunc e).block τ hτ.measurable 1).partitionEntropy P := by
        rw [blockPartitionEntropy_one_eq_partitionEntropy
          (P := P) (hτ := hτ) (part := MeasurableFinpartition.ofSimpleFunc g)]
      _ =
          (MeasurableFinpartition.ofSimpleFunc g).partitionEntropy P +
            (MeasurableFinpartition.ofSimpleFunc e).partitionEntropy P := by
        rw [blockPartitionEntropy_one_eq_partitionEntropy
          (P := P) (hτ := hτ) (part := MeasurableFinpartition.ofSimpleFunc e)]
  calc
    (part.block τ hτ.measurable (n + 1)).partitionEntropy P =
        (MeasurableFinpartition.ofSimpleFunc q).partitionEntropy P := by
      rw [block_eq_ofSimpleFunc_blockCode (hτ := hτ.measurable) (part := part) (n := n + 1)]
      simp [q]
    _ ≤
        (MeasurableFinpartition.ofSimpleFunc g).partitionEntropy P +
          (MeasurableFinpartition.ofSimpleFunc e).partitionEntropy P := hdecodeEntropy
    _ = (MeasurableFinpartition.ofSimpleFunc g).partitionEntropy P + part.partitionEntropy P := by
      rw [hshiftEntropy]
    _ = part.partitionEntropy P + (part.block τ hτ.measurable n).partitionEntropy P := by
      rw [add_comm]
      rw [block_eq_ofSimpleFunc_blockCode (hτ := hτ.measurable) (part := part) (n := n)]

/-- The entropy of an `n`-block is at most `n` times the one-step
partition entropy. -/
private theorem blockPartitionEntropy_le_mul_partitionEntropy
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : MeasurePreserving τ P P) (part : MeasurableFinpartition Ω) (n : ℕ+) :
    (part.block τ hτ.measurable n).partitionEntropy P ≤
      ((n : ℕ) : EReal) * part.partitionEntropy P := by
  have hpart_nonneg : 0 ≤ part.partitionEntropy P := by
    -- Proof comment: partition entropy is always nonnegative because it is Shannon entropy of a
    -- finite law.
    rw [MeasurableFinpartition.partitionEntropy_def]
    exact entropy_nonneg _
  refine PNat.recOn n ?_ ?_
  · -- Proof comment: at `n = 1`, the block entropy is exactly the one-step partition entropy.
    rw [blockPartitionEntropy_one_eq_partitionEntropy (P := P) (hτ := hτ) (part := part)]
    simp
  · intro k hk
    -- Proof comment: iterate the one-step growth estimate and then insert the induction bound
    -- for the remaining `k`-block.
    calc
      (part.block τ hτ.measurable (k + 1)).partitionEntropy P ≤
          part.partitionEntropy P + (part.block τ hτ.measurable k).partitionEntropy P :=
        blockPartitionEntropy_succ_le_add_partitionEntropy (P := P) (hτ := hτ) (part := part) k
      _ ≤ part.partitionEntropy P + (((k : ℕ) : EReal) * part.partitionEntropy P) := by
        simpa [add_comm, add_left_comm, add_assoc] using
          add_le_add_right hk (part.partitionEntropy P)
      _ = (1 : EReal) * part.partitionEntropy P + ((k : ℕ) : EReal) * part.partitionEntropy P := by
        rw [one_mul]
      _ = (1 + ((k : ℕ) : EReal)) * part.partitionEntropy P := by
        symm
        exact EReal.right_distrib_of_nonneg (by positivity) (by positivity)
      _ = ((((k : ℕ) + 1 : ℕ) : EReal) * part.partitionEntropy P) := by
        norm_num [add_comm]

/-- Every normalized block term is bounded by the corresponding
one-step partition entropy. -/
private theorem normalizedBlockEntropyRate_le_partitionEntropy
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : MeasurePreserving τ P P) (part : MeasurableFinpartition Ω) (n : ℕ+) :
    (part.block τ hτ.measurable n).partitionEntropy P * (((n : ℕ) : EReal)⁻¹) ≤
      part.partitionEntropy P := by
  have hblock :
      (part.block τ hτ.measurable n).partitionEntropy P ≤
        ((n : ℕ) : EReal) * part.partitionEntropy P :=
    blockPartitionEntropy_le_mul_partitionEntropy (P := P) (hτ := hτ) (part := part) n
  have hInv_nonneg : 0 ≤ (((n : ℕ) : EReal)⁻¹) := by
    positivity
  have hpart_nonneg : 0 ≤ part.partitionEntropy P := by
    -- Proof comment: the target one-step entropy is nonnegative, so multiplying by a reciprocal
    -- preserves inequalities.
    rw [MeasurableFinpartition.partitionEntropy_def]
    exact entropy_nonneg _
  calc
    (part.block τ hτ.measurable n).partitionEntropy P * (((n : ℕ) : EReal)⁻¹) ≤
        ((((n : ℕ) : EReal) * part.partitionEntropy P) * (((n : ℕ) : EReal)⁻¹)) := by
      exact mul_le_mul_of_nonneg_right hblock hInv_nonneg
    _ = part.partitionEntropy P := by
      have hnat_cancel : (((n : ℕ) : EReal) * (((n : ℕ) : EReal)⁻¹)) = 1 := by
        have hn_real_ne : ((n : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast n.ne_zero
        change ((((n : ℕ) : ℝ) : EReal) * ((((n : ℕ) : ℝ) : EReal)⁻¹)) = 1
        rw [← EReal.coe_inv, ← EReal.coe_mul]
        norm_num [hn_real_ne]
      calc
        ((((n : ℕ) : EReal) * part.partitionEntropy P) * (((n : ℕ) : EReal)⁻¹)) =
            part.partitionEntropy P * ((((n : ℕ) : EReal) * (((n : ℕ) : EReal)⁻¹))) := by
          ac_rfl
        _ = part.partitionEntropy P * 1 := by
          rw [hnat_cancel]
        _ = part.partitionEntropy P := by
          rw [mul_one]

/-- The normalized block entropy of an `Option β`-valued code is
bounded by the one-step rare-symbol entropy expression of its pushforward law. -/
private theorem normalizedOptionBlockEntropyRate_le_entropyLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : MeasurePreserving τ P P) {β : Type*}
    [Fintype β] [mOption : MeasurableSpace (Option β)] [sOption : MeasurableSingletonClass (Option β)]
    [Countable (Option β)]
    (e : SimpleFunc Ω (Option β)) (n : ℕ+) :
    let p := Measure.toPMF (Measure.map e P)
      (h := Measure.isProbabilityMeasure_map e.measurable.aemeasurable)
    ((MeasurableFinpartition.ofSimpleFunc e).block τ hτ.measurable n).partitionEntropy P *
      (((n : ℕ) : EReal)⁻¹) ≤
      ((Real.negMulLog ((p none).toReal) +
          Real.negMulLog (1 - (p none).toReal) +
          (1 - (p none).toReal) * Real.log (Fintype.card β)) : ℝ) := by
  dsimp only
  let p := Measure.toPMF (Measure.map e P)
    (h := Measure.isProbabilityMeasure_map e.measurable.aemeasurable)
  have hrate :
      ((MeasurableFinpartition.ofSimpleFunc e).block τ hτ.measurable n).partitionEntropy P *
        (((n : ℕ) : EReal)⁻¹) ≤
        (MeasurableFinpartition.ofSimpleFunc e).partitionEntropy P :=
    normalizedBlockEntropyRate_le_partitionEntropy
      (P := P) (hτ := hτ) (part := MeasurableFinpartition.ofSimpleFunc e) n
  have hpart :
      (MeasurableFinpartition.ofSimpleFunc e).partitionEntropy P ≤
        ((Real.negMulLog ((p none).toReal) + Real.negMulLog (1 - (p none).toReal) +
            (1 - (p none).toReal) * Real.log (Fintype.card β)) : ℝ) := by
    calc
      (MeasurableFinpartition.ofSimpleFunc e).partitionEntropy P = entropy p := by
        -- Proof comment: identify the one-step entropy of `e` with the Shannon entropy of its
        -- pushforward law.
        simpa [p] using (partitionEntropy_ofSimpleFunc_eq_entropy_law (P := P) (g := e))
      _ ≤
          ((Real.negMulLog ((p none).toReal) + Real.negMulLog (1 - (p none).toReal) +
              (1 - (p none).toReal) * Real.log (Fintype.card β)) : ℝ) :=
        entropyOption_le_ofNonNoneMass p
  exact le_trans hrate hpart

/-- If the non-`none` region of an `Option β`-valued code has small
measure, then every normalized block entropy of that code is uniformly small. -/
private theorem normalizedOptionBlockEntropyRateLtOfNonNoneMeasureLt
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : MeasurePreserving τ P P) {β : Type*}
    [Fintype β] [mOption : MeasurableSpace (Option β)] [sOption : MeasurableSingletonClass (Option β)]
    [Countable (Option β)] {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (e : SimpleFunc Ω (Option β)),
        P {ω | e ω ≠ none} < ENNReal.ofReal δ →
        ∀ n : ℕ+,
          ((MeasurableFinpartition.ofSimpleFunc e).block τ hτ.measurable n).partitionEntropy P *
            (((n : ℕ) : EReal)⁻¹) < (η : EReal) := by
  let f : ℝ → ℝ := fun x ↦
    Real.negMulLog (1 - x) + Real.negMulLog x + x * Real.log (Fintype.card β)
  have hcont : Continuous f := by
    exact ((Real.continuous_negMulLog.comp (continuous_const.sub continuous_id')).add
      Real.continuous_negMulLog).add (continuous_id'.mul continuous_const)
  have hcont0 : ContinuousAt f 0 := hcont.continuousAt
  have hf_zero : f 0 = 0 := by
    simp [f]
  rcases Metric.continuousAt_iff.mp hcont0 η hη with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, ?_⟩
  intro e hrare n
  have hrate :=
    normalizedOptionBlockEntropyRate_le_entropyLaw
      (P := P) (hτ := hτ) (β := β) e n
  let p := Measure.toPMF (Measure.map e P)
    (h := Measure.isProbabilityMeasure_map e.measurable.aemeasurable)
  have hpnone_eq :
      (p none).toReal = (P {ω | e ω = none}).toReal := by
    unfold p
    rw [Measure.toPMF_apply]
    rw [Measure.map_apply e.measurable (measurableSet_singleton none)]
    rfl
  have hprob_real :
      (P {ω | e ω = none}).toReal + (P {ω | e ω ≠ none}).toReal = 1 := by
    simpa [measureReal_def, Set.compl_setOf, not_not] using
      probReal_add_probReal_compl (μ := P) (s := {ω | e ω = none}) (e.measurableSet_fiber none)
  have hmass :
      1 - ((p none).toReal) = (P {ω | e ω ≠ none}).toReal := by
    linarith [hprob_real, hpnone_eq]
  have hx_lt : (1 - ((p none).toReal)) < δ := by
    rw [hmass]
    exact ENNReal.toReal_lt_of_lt_ofReal hrare
  have hx_nonneg : 0 ≤ 1 - ((p none).toReal) := by
    rw [hmass]
    exact ENNReal.toReal_nonneg
  have hx_abs : |1 - ((p none).toReal)| < δ := by
    simpa [abs_of_nonneg hx_nonneg] using hx_lt
  have hsmall_dist :
      dist (f (1 - ((p none).toReal))) (f 0) < η := by
    exact hδ (by simpa [Real.dist_eq] using hx_abs)
  have hsmall_abs :
      |f (1 - ((p none).toReal)) - f 0| < η := by
    simpa [Real.dist_eq] using hsmall_dist
  have hsmall :
      f (1 - ((p none).toReal)) < η :=
    by simpa [hf_zero] using (abs_lt.mp hsmall_abs).2
  have hsmall' :
      ((Real.negMulLog ((p none).toReal) +
          Real.negMulLog (1 - ((p none).toReal)) +
          (1 - ((p none).toReal)) * Real.log (Fintype.card β)) : ℝ) < η := by
    simpa [f, add_comm, add_left_comm, add_assoc] using hsmall
  exact lt_of_le_of_lt hrate <| by
    exact EReal.coe_lt_coe_iff.mpr hsmall'

/-- A sliding-block factor has entropy at most the entropy of the longer block that determines it. -/
private theorem blockFactorEntropy_le_longBlockEntropy
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : Measurable τ) (part : MeasurableFinpartition Ω)
    {α : Type*} (g : SimpleFunc Ω α) {N : ℕ+} {ψ : (part.block τ hτ N).parts → α}
    (hg : g = fun ω ↦ ψ ((part.block τ hτ N).toSimpleFunc ω)) (n : ℕ+) :
    (((MeasurableFinpartition.ofSimpleFunc g).block τ hτ n).partitionEntropy P) ≤
      (part.block τ hτ (N + n - 1)).partitionEntropy P := by
  rcases exists_blockFactor_of_block hτ part g hg n with ⟨Φ, hΦ⟩
  -- Proof comment: the exact factorization of the `g`-block through the long `part`-block lets
  -- us push entropy monotonicity through the deterministic factor map `Φ`.
  exact partitionEntropy_le_of_toSimpleFuncFactor P Φ hΦ

/-- Block entropy is subadditive in the block length. -/
private theorem blockPartitionEntropy_add_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : MeasurePreserving τ P P) (part : MeasurableFinpartition Ω)
    (m n : ℕ+) :
    (part.block τ hτ.measurable (m + n)).partitionEntropy P ≤
      (part.block τ hτ.measurable m).partitionEntropy P +
        (part.block τ hτ.measurable n).partitionEntropy P := by
  classical
  let q : SimpleFunc Ω (Fin (m + n) → part.parts) :=
    blockCode τ hτ.measurable part (m + n)
  let g : SimpleFunc Ω (Fin m → part.parts) :=
    blockCode τ hτ.measurable part m
  let e : SimpleFunc Ω (Fin n → part.parts) :=
    (blockCode τ hτ.measurable part n).comp (τ^[m]) (Measurable.iterate hτ.measurable m)
  have hdecode :
      q = fun ω : Ω ↦ (Fin.append (g ω) (e ω) : Fin (m + n) → part.parts) := by
    -- Proof comment: an `(m + n)`-block splits into its initial `m` coordinates and the
    -- following `n` coordinates read after shifting by `m`.
    funext ω
    ext i
    cases i using Fin.addCases with
    | left i =>
        simp [q, g, blockCode, Fin.append_left]
    | right i =>
        simp [q, e, blockCode, Fin.append_right, Function.comp_apply,
          Function.iterate_add_apply, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  have hshiftEntropy :
      (MeasurableFinpartition.ofSimpleFunc e).partitionEntropy P =
        (part.block τ hτ.measurable n).partitionEntropy P := by
    let base : SimpleFunc Ω (Fin n → part.parts) := blockCode τ hτ.measurable part n
    have heProbability : IsProbabilityMeasure (Measure.map e P) := Measure.isProbabilityMeasure_map e.aemeasurable
    have hbaseProbability : IsProbabilityMeasure (Measure.map base P) := Measure.isProbabilityMeasure_map base.aemeasurable
    have hmap : Measure.map e P = Measure.map base P := by
      -- Proof comment: the shifted `n`-block has the same law as the unshifted `n`-block because
      -- every iterate of `τ` preserves `P`.
      calc
        Measure.map e P = Measure.map base (Measure.map (τ^[m]) P) := by
          simpa [e, base, Function.comp] using
            (Measure.map_map base.measurable
              (Measurable.iterate hτ.measurable m) (μ := P)).symm
        _ = Measure.map base P := by
          rw [(hτ.iterate m).map_eq]
    have hpmf :
        (Measure.toPMF (Measure.map e P) (h := heProbability)) = (Measure.toPMF (Measure.map base P) (h := hbaseProbability)) := by
      apply PMF.toMeasure_injective
      simpa only [Measure.toPMF_toMeasure] using hmap
    calc
      (MeasurableFinpartition.ofSimpleFunc e).partitionEntropy P =
          entropy ((Measure.toPMF (Measure.map e P) (h := heProbability))) := by
        -- Proof comment: rewrite the shifted block code entropy to the entropy of its law.
        simpa [e] using (partitionEntropy_ofSimpleFunc_eq_entropy_law (P := P) (g := e))
      _ = entropy ((Measure.toPMF (Measure.map base P) (h := hbaseProbability))) := by
        rw [hpmf]
      _ = (MeasurableFinpartition.ofSimpleFunc base).partitionEntropy P := by
        symm
        simpa [base] using (partitionEntropy_ofSimpleFunc_eq_entropy_law (P := P) (g := base))
      _ = (part.block τ hτ.measurable n).partitionEntropy P := by
        rw [block_eq_ofSimpleFunc_blockCode (hτ := hτ.measurable) (part := part) (n := n)]
  have hdecodeEntropy :
      (MeasurableFinpartition.ofSimpleFunc q).partitionEntropy P ≤
        (MeasurableFinpartition.ofSimpleFunc g).partitionEntropy P +
          (MeasurableFinpartition.ofSimpleFunc e).partitionEntropy P := by
    have hblock :=
      blockPartitionEntropy_le_add_ofPointwiseDecode
        (P := P) (hτ := hτ.measurable) (q := q) (g := g) (e := e)
        (decode := Fin.append) hdecode (1 : ℕ+)
    -- Proof comment: apply the pointwise decoding inequality at block length `1`, where block
    -- entropy agrees with ordinary partition entropy.
    calc
      (MeasurableFinpartition.ofSimpleFunc q).partitionEntropy P =
          ((MeasurableFinpartition.ofSimpleFunc q).block τ hτ.measurable 1).partitionEntropy P := by
        symm
        exact blockPartitionEntropy_one_eq_partitionEntropy
          (P := P) (hτ := hτ) (part := MeasurableFinpartition.ofSimpleFunc q)
      _ ≤
          ((MeasurableFinpartition.ofSimpleFunc g).block τ hτ.measurable 1).partitionEntropy P +
            ((MeasurableFinpartition.ofSimpleFunc e).block τ hτ.measurable 1).partitionEntropy P := hblock
      _ =
          (MeasurableFinpartition.ofSimpleFunc g).partitionEntropy P +
            ((MeasurableFinpartition.ofSimpleFunc e).block τ hτ.measurable 1).partitionEntropy P := by
        rw [blockPartitionEntropy_one_eq_partitionEntropy
          (P := P) (hτ := hτ) (part := MeasurableFinpartition.ofSimpleFunc g)]
      _ =
          (MeasurableFinpartition.ofSimpleFunc g).partitionEntropy P +
            (MeasurableFinpartition.ofSimpleFunc e).partitionEntropy P := by
        rw [blockPartitionEntropy_one_eq_partitionEntropy
          (P := P) (hτ := hτ) (part := MeasurableFinpartition.ofSimpleFunc e)]
  calc
    (part.block τ hτ.measurable (m + n)).partitionEntropy P =
        (MeasurableFinpartition.ofSimpleFunc q).partitionEntropy P := by
      rw [block_eq_ofSimpleFunc_blockCode
        (hτ := hτ.measurable) (part := part) (n := m + n)]
      simp [q]
    _ ≤
        (MeasurableFinpartition.ofSimpleFunc g).partitionEntropy P +
          (MeasurableFinpartition.ofSimpleFunc e).partitionEntropy P := hdecodeEntropy
    _ =
        (MeasurableFinpartition.ofSimpleFunc g).partitionEntropy P +
          (part.block τ hτ.measurable n).partitionEntropy P := by
      rw [hshiftEntropy]
    _ =
        (part.block τ hτ.measurable m).partitionEntropy P +
          (part.block τ hτ.measurable n).partitionEntropy P := by
      rw [block_eq_ofSimpleFunc_blockCode (hτ := hτ.measurable) (part := part) (n := m)]

/-- Every block entropy is nonnegative because it is the Shannon
entropy of a finite pushed-forward law. -/
private theorem blockPartitionEntropy_nonneg
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : Measurable τ) (part : MeasurableFinpartition Ω) (n : ℕ+) :
    0 ≤ (part.block τ hτ n).partitionEntropy P := by
  -- Proof comment: unfold partition entropy to the entropy of the induced block law and apply the
  -- basic Shannon nonnegativity bound.
  rw [MeasurableFinpartition.partitionEntropy_def]
  exact entropy_nonneg _

/-- A shifted long-block term with denominator `n` still dominates the
partition dynamical entropy. -/
private theorem shiftedBlockTermInf_le_dynamicalEntropy
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : MeasurePreserving τ P P) (part : MeasurableFinpartition Ω)
    (N n : ℕ+) :
    h(P, τ, hτ.measurable; part) ≤
      (part.block τ hτ.measurable (N + n - 1)).partitionEntropy P * (((n : ℕ) : EReal)⁻¹) := by
  have hbase :
      h(P, τ, hτ.measurable; part) ≤
        (part.block τ hτ.measurable (N + n - 1)).partitionEntropy P *
          ((((N + n - 1 : ℕ+) : ℕ) : EReal)⁻¹) :=
    dynamicalEntropy_le_blockTerm P τ hτ.measurable part (N + n - 1)
  have hnonneg :
      0 ≤ (part.block τ hτ.measurable (N + n - 1)).partitionEntropy P :=
    blockPartitionEntropy_nonneg P hτ.measurable part (N + n - 1)
  have hnat :
      (n : ℕ) ≤ ((N + n - 1 : ℕ+) : ℕ) := by
    have hm_pnat : n ≤ N + n - 1 := by
      exact PNat.le_sub_one_of_lt (PNat.lt_add_left n N)
    exact (PNat.coe_le_coe n (N + n - 1)).2 hm_pnat
  have hInv :
      ((((N + n - 1 : ℕ+) : ℕ) : EReal)⁻¹) ≤ (((n : ℕ) : EReal)⁻¹) := by
    -- Proof comment: enlarging the block length only decreases the reciprocal denominator.
    change ((((((N + n - 1 : ℕ+) : ℕ) : ℝ) : EReal)⁻¹) ≤
      ((((n : ℕ) : ℝ) : EReal)⁻¹))
    rw [← EReal.coe_inv, ← EReal.coe_inv]
    simpa [one_div] using
      (show 1 / ((((N + n - 1 : ℕ+) : ℕ) : ℝ)) ≤ 1 / ((n : ℕ) : ℝ) from
        one_div_le_one_div_of_le (by exact_mod_cast n.2) (by exact_mod_cast hnat))
  calc
    h(P, τ, hτ.measurable; part) ≤
        (part.block τ hτ.measurable (N + n - 1)).partitionEntropy P *
          ((((N + n - 1 : ℕ+) : ℕ) : EReal)⁻¹) :=
      hbase
    _ ≤ (part.block τ hτ.measurable (N + n - 1)).partitionEntropy P * (((n : ℕ) : EReal)⁻¹) := by
      -- Proof comment: replace the longer reciprocal denominator by the larger `1 / n`.
      exact mul_le_mul_of_nonneg_left hInv hnonneg

/-- The Shannon entropy of a finite measurable partition is finite. -/
private theorem partitionEntropy_lt_top
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (part : MeasurableFinpartition Ω) :
    part.partitionEntropy P < ⊤ := by
  -- Proof comment: the law of a finite partition is a finite pmf, so its Shannon entropy is
  -- bounded by the logarithm of the finite alphabet size.
  rw [MeasurableFinpartition.partitionEntropy_def]
  exact lt_of_le_of_lt (entropy_le_log_card (part.toPMF P)) (by simp)

/-- The entropy of a `k * m` block is controlled by `k` copies of the
`m`-block entropy. -/
private theorem blockPartitionEntropy_mul_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : MeasurePreserving τ P P) (part : MeasurableFinpartition Ω)
    (k m : ℕ+) :
    (part.block τ hτ.measurable (k * m)).partitionEntropy P ≤
      ((k : ℕ) : EReal) * (part.block τ hτ.measurable m).partitionEntropy P := by
  have hm_nonneg :
      0 ≤ (part.block τ hτ.measurable m).partitionEntropy P :=
    blockPartitionEntropy_nonneg P hτ.measurable part m
  refine PNat.recOn k ?_ ?_
  · -- Proof comment: the single multiple is exactly the original `m`-block, and the coefficient
    -- on the right is `1`.
    rw [one_mul]
    simp
  · intro k hk
    have hmul :
        ((k + 1) * m : ℕ+) = k * m + m := by
      apply PNat.coe_injective
      simp [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
        Nat.left_distrib, Nat.right_distrib]
    calc
      (part.block τ hτ.measurable ((k + 1) * m)).partitionEntropy P =
          (part.block τ hτ.measurable (k * m + m)).partitionEntropy P := by
        rw [hmul]
      _ ≤
          (part.block τ hτ.measurable (k * m)).partitionEntropy P +
            (part.block τ hτ.measurable m).partitionEntropy P :=
        blockPartitionEntropy_add_le (P := P) (hτ := hτ) (part := part) (k * m) m
      _ ≤
          ((k : ℕ) : EReal) * (part.block τ hτ.measurable m).partitionEntropy P +
            (part.block τ hτ.measurable m).partitionEntropy P := by
        gcongr
      _ =
          ((((k : ℕ) + 1 : ℕ) : EReal) * (part.block τ hτ.measurable m).partitionEntropy P) := by
        -- Proof comment: rewrite the two summands as one factor times `k + 1` using the
        -- nonnegative distributivity rule available for `EReal`.
        calc
          ((k : ℕ) : EReal) * (part.block τ hτ.measurable m).partitionEntropy P +
              (part.block τ hτ.measurable m).partitionEntropy P =
              ((k : ℕ) : EReal) * (part.block τ hτ.measurable m).partitionEntropy P +
                (part.block τ hτ.measurable m).partitionEntropy P * 1 := by
            rw [mul_one]
          _ =
              (part.block τ hτ.measurable m).partitionEntropy P *
                ((((k : ℕ) + 1 : ℕ) : EReal)) := by
            calc
              ((k : ℕ) : EReal) * (part.block τ hτ.measurable m).partitionEntropy P +
                  (part.block τ hτ.measurable m).partitionEntropy P * 1 =
                  (part.block τ hτ.measurable m).partitionEntropy P * ((k : ℕ) : EReal) +
                    (part.block τ hτ.measurable m).partitionEntropy P * 1 := by
                rw [mul_comm (((k : ℕ) : EReal))]
              _ =
                  (part.block τ hτ.measurable m).partitionEntropy P *
                    (((k : ℕ) : EReal) + 1) := by
                symm
                exact EReal.left_distrib_of_nonneg (by positivity) (by positivity)
              _ = (part.block τ hτ.measurable m).partitionEntropy P *
                    ((((k : ℕ) + 1 : ℕ) : EReal)) := by
                norm_num
          _ =
              ((((k : ℕ) + 1 : ℕ) : EReal) * (part.block τ hτ.measurable m).partitionEntropy P) := by
            rw [mul_comm]
      _ =
          (((k + 1 : ℕ+) : ℕ) : EReal) * (part.block τ hτ.measurable m).partitionEntropy P := by
        norm_num

/-- Normalized block entropy does not increase when the block length is
replaced by a positive multiple. -/
private theorem normalizedBlockEntropyRate_mul_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : MeasurePreserving τ P P) (part : MeasurableFinpartition Ω)
    (k m : ℕ+) :
    (part.block τ hτ.measurable (k * m)).partitionEntropy P *
        ((((k * m : ℕ)) : EReal)⁻¹) ≤
      (part.block τ hτ.measurable m).partitionEntropy P * (((m : ℕ) : EReal)⁻¹) := by
  have hmul :=
    blockPartitionEntropy_mul_le (P := P) (hτ := hτ) (part := part) k m
  have hinv_nonneg : 0 ≤ ((((k * m : ℕ)) : EReal)⁻¹) := by
    positivity
  have hcoeff :
      ((k : ℕ) : EReal) * ((((k * m : ℕ)) : EReal)⁻¹) = (((m : ℕ) : EReal)⁻¹) := by
    have hk_real_ne : ((k : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast k.ne_zero
    have hm_real_ne : ((m : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast m.ne_zero
    have hmul_real :
        ((k * m : ℕ) : ℝ) = ((k : ℕ) : ℝ) * ((m : ℕ) : ℝ) := by
      exact_mod_cast (show ((k * m : ℕ+) : ℕ) = (k : ℕ) * (m : ℕ) by rfl)
    have hcoeff_real :
        ((k : ℕ) : ℝ) * (((k * m : ℕ) : ℝ)⁻¹) = (((m : ℕ) : ℝ)⁻¹) := by
      rw [hmul_real]
      field_simp [hk_real_ne, hm_real_ne]
    calc
      ((k : ℕ) : EReal) * ((((k * m : ℕ)) : EReal)⁻¹) =
          ((((k : ℕ) : ℝ) : EReal) * ((((k * m : ℕ) : ℝ) : EReal)⁻¹)) := by
        norm_num [hmul_real]
      _ = ((((k : ℕ) : ℝ) * (((k * m : ℕ) : ℝ)⁻¹) : ℝ) : EReal) := by
        rw [← EReal.coe_inv, ← EReal.coe_mul]
      _ = (((((m : ℕ) : ℝ)⁻¹ : ℝ) : EReal)) := by
        exact_mod_cast hcoeff_real
      _ = (((m : ℕ) : EReal)⁻¹) := by
        exact EReal.coe_inv (((m : ℕ) : ℝ))
  calc
    (part.block τ hτ.measurable (k * m)).partitionEntropy P * ((((k * m : ℕ)) : EReal)⁻¹) ≤
        (((k : ℕ) : EReal) * (part.block τ hτ.measurable m).partitionEntropy P) *
          ((((k * m : ℕ)) : EReal)⁻¹) := by
      exact mul_le_mul_of_nonneg_right hmul hinv_nonneg
    _ =
        (part.block τ hτ.measurable m).partitionEntropy P *
          (((k : ℕ) : EReal) * ((((k * m : ℕ)) : EReal)⁻¹)) := by
      ac_rfl
    _ =
        (part.block τ hτ.measurable m).partitionEntropy P * (((m : ℕ) : EReal)⁻¹) := by
      rw [hcoeff]

/-- Adding `t` prefix coordinates costs at most `t` copies of the
one-step partition entropy. -/
private theorem blockPartitionEntropy_prefixNat_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : MeasurePreserving τ P P) (part : MeasurableFinpartition Ω)
    (t : ℕ) (n : ℕ+) :
    (part.block τ hτ.measurable ⟨t + n, Nat.add_pos_right t n.2⟩).partitionEntropy P ≤
      ((t : ℕ) : EReal) * part.partitionEntropy P +
        (part.block τ hτ.measurable n).partitionEntropy P := by
  have hpart_nonneg : 0 ≤ part.partitionEntropy P := by
    rw [MeasurableFinpartition.partitionEntropy_def]
    exact entropy_nonneg _
  induction t with
  | zero =>
      -- Proof comment: with no prefix, there is nothing to pay beyond the original `n`-block.
      have hzero : (⟨0 + n, Nat.add_pos_right 0 n.2⟩ : ℕ+) = n := by
        apply PNat.coe_injective
        simp
      rw [hzero]
      simp
  | succ t ih =>
      let n' : ℕ+ := ⟨t + n, Nat.add_pos_right t n.2⟩
      have hindex :
          (⟨Nat.succ t + n, Nat.add_pos_right _ n.2⟩ : ℕ+) = n' + (1 : ℕ+) := by
        apply PNat.coe_injective
        simp [n', Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      calc
        (part.block τ hτ.measurable ⟨Nat.succ t + n, Nat.add_pos_right _ n.2⟩).partitionEntropy P =
            (part.block τ hτ.measurable (n' + (1 : ℕ+))).partitionEntropy P := by
          rw [hindex]
        _ ≤
            part.partitionEntropy P + (part.block τ hτ.measurable n').partitionEntropy P :=
          blockPartitionEntropy_succ_le_add_partitionEntropy
            (P := P) (hτ := hτ) (part := part) n'
        _ ≤ part.partitionEntropy P +
            (((t : ℕ) : EReal) * part.partitionEntropy P +
              (part.block τ hτ.measurable n).partitionEntropy P) := by
          have hih :
              (part.block τ hτ.measurable n').partitionEntropy P ≤
                ((t : ℕ) : EReal) * part.partitionEntropy P +
                  (part.block τ hτ.measurable n).partitionEntropy P := by
            simpa [n'] using ih
          simpa [add_assoc, add_left_comm, add_comm] using
            add_le_add_left hih (part.partitionEntropy P)
        _ =
            (((Nat.succ t : ℕ) : EReal) * part.partitionEntropy P) +
              (part.block τ hτ.measurable n).partitionEntropy P := by
          -- Proof comment: regroup the two prefix-entropy summands before reassembling them as
          -- one copy of `(t + 1) * H(part)`.
          have hprefix_combine :
              part.partitionEntropy P + ((t : ℕ) : EReal) * part.partitionEntropy P =
                ((Nat.succ t : ℕ) : EReal) * part.partitionEntropy P := by
            calc
              part.partitionEntropy P + ((t : ℕ) : EReal) * part.partitionEntropy P =
                  (1 : EReal) * part.partitionEntropy P + ((t : ℕ) : EReal) * part.partitionEntropy P := by
                rw [one_mul]
              _ =
                  ((1 : EReal) + ((t : ℕ) : EReal)) * part.partitionEntropy P := by
                symm
                exact EReal.right_distrib_of_nonneg (by positivity) (by positivity)
              _ = ((Nat.succ t : ℕ) : EReal) * part.partitionEntropy P := by
                congr 1
                norm_num [Nat.succ_eq_add_one, add_comm]
          calc
            part.partitionEntropy P +
                (((t : ℕ) : EReal) * part.partitionEntropy P +
                  (part.block τ hτ.measurable n).partitionEntropy P) =
                (part.partitionEntropy P +
                    ((t : ℕ) : EReal) * part.partitionEntropy P) +
                  (part.block τ hτ.measurable n).partitionEntropy P := by
              ac_rfl
            _ =
                (((Nat.succ t : ℕ) : EReal) * part.partitionEntropy P) +
                  (part.block τ hτ.measurable n).partitionEntropy P := by
              rw [hprefix_combine]

/-- A shifted long-block rate is bounded by the matching unshifted block
rate plus the finite entropy cost of the fixed prefix. -/
private theorem shiftedBlockEntropyRate_le_blockRate_add_prefixTail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : MeasurePreserving τ P P) (part : MeasurableFinpartition Ω)
    (N n : ℕ+) :
    (part.block τ hτ.measurable (N + n - 1)).partitionEntropy P * (((n : ℕ) : EReal)⁻¹) ≤
      (part.block τ hτ.measurable n).partitionEntropy P * (((n : ℕ) : EReal)⁻¹) +
        ((((N : ℕ) - 1 : ℕ) : EReal) * part.partitionEntropy P) * (((n : ℕ) : EReal)⁻¹) := by
  let t : ℕ := (N : ℕ) - 1
  have hindex :
      (N + n - 1 : ℕ+) = ⟨t + n, Nat.add_pos_right t n.2⟩ := by
    apply PNat.coe_injective
    dsimp [t]
    pnat_to_nat
    omega
  have hprefix :=
    blockPartitionEntropy_prefixNat_le (P := P) (hτ := hτ) (part := part) t n
  have hinv_nonneg : 0 ≤ (((n : ℕ) : EReal)⁻¹) := by
    positivity
  have hpart_nonneg : 0 ≤ part.partitionEntropy P := by
    rw [MeasurableFinpartition.partitionEntropy_def]
    exact entropy_nonneg _
  have hprefix_nonneg :
      0 ≤ ((t : ℕ) : EReal) * part.partitionEntropy P := by
    exact mul_nonneg (by positivity) hpart_nonneg
  have hblock_nonneg :
      0 ≤ (part.block τ hτ.measurable n).partitionEntropy P :=
    blockPartitionEntropy_nonneg P hτ.measurable part n
  calc
    (part.block τ hτ.measurable (N + n - 1)).partitionEntropy P * (((n : ℕ) : EReal)⁻¹) =
        (part.block τ hτ.measurable ⟨t + n, Nat.add_pos_right t n.2⟩).partitionEntropy P *
          (((n : ℕ) : EReal)⁻¹) := by
      rw [hindex]
    _ ≤
        ((((t : ℕ) : EReal) * part.partitionEntropy P +
            (part.block τ hτ.measurable n).partitionEntropy P) * (((n : ℕ) : EReal)⁻¹)) := by
      exact mul_le_mul_of_nonneg_right hprefix hinv_nonneg
    _ =
        ((((t : ℕ) : EReal) * part.partitionEntropy P) * (((n : ℕ) : EReal)⁻¹)) +
          ((part.block τ hτ.measurable n).partitionEntropy P * (((n : ℕ) : EReal)⁻¹)) := by
      exact EReal.right_distrib_of_nonneg hprefix_nonneg hblock_nonneg
    _ =
        (part.block τ hτ.measurable n).partitionEntropy P * (((n : ℕ) : EReal)⁻¹) +
          ((((N : ℕ) - 1 : ℕ) : EReal) * part.partitionEntropy P) * (((n : ℕ) : EReal)⁻¹) := by
      dsimp [t]
      rw [add_comm]

/-- A finite nonnegative entropy coefficient can be made arbitrarily
small after multiplying by the reciprocal of a large positive integer. -/
private theorem exists_pnat_mul_inv_lt_of_lt
    {A : EReal} (hA_nonneg : 0 ≤ A) (hA_top : A < ⊤) {w : ℝ} (hw : 0 < w) :
    ∃ k : ℕ+, A * (((k : ℕ) : EReal)⁻¹) < (w : EReal) := by
  by_cases hA_zero : A = 0
  · refine ⟨1, ?_⟩
    simpa [hA_zero] using hw
  have hA_bot : A ≠ ⊥ := by
    intro hA_bot
    simpa [hA_bot] using hA_nonneg
  have hA_pos : 0 < A := by
    exact lt_of_le_of_ne hA_nonneg (by simpa [eq_comm] using hA_zero)
  have hA_real_pos : 0 < A.toReal := EReal.toReal_pos hA_pos hA_top.ne
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < w / A.toReal by
    exact div_pos hw hA_real_pos)
  let k : ℕ+ := ⟨m + 1, Nat.succ_pos _⟩
  refine ⟨k, ?_⟩
  have hreal :
      A.toReal * (1 / ((k : ℕ) : ℝ)) < w := by
    calc
      A.toReal * (1 / ((k : ℕ) : ℝ)) < A.toReal * (w / A.toReal) := by
        exact mul_lt_mul_of_pos_left (by simpa [k] using hm) hA_real_pos
      _ = w := by
        field_simp [hA_real_pos.ne']
  have hEq :
      A * (((k : ℕ) : EReal)⁻¹) = ((A.toReal * (1 / ((k : ℕ) : ℝ)) : ℝ) : EReal) := by
    rw [← EReal.coe_toReal hA_top.ne hA_bot]
    have hInv :
        (((k : ℕ) : EReal)⁻¹) = ((((k : ℝ))⁻¹ : ℝ) : EReal) := by
      rw [show ((k : ℕ) : EReal) = ((k : ℝ) : EReal) by norm_num]
      rw [← EReal.coe_inv (k : ℝ)]
    rw [hInv, ← EReal.coe_mul]
    norm_num [one_div]
  rw [hEq]
  exact_mod_cast hreal

/-- From `h(P, τ; part) < u`, one can choose a shifted long block term
with the same denominator convention that is still below `u`. -/
private theorem existsShiftedLongBlockRateLt
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : MeasurePreserving τ P P) (part : MeasurableFinpartition Ω)
    (N : ℕ+) {u : ℝ} (hu : h(P, τ, hτ.measurable; part) < (u : EReal)) :
    ∃ n : ℕ+,
      (part.block τ hτ.measurable (N + n - 1)).partitionEntropy P * (((n : ℕ) : EReal)⁻¹) <
        (u : EReal) := by
  rw [MeasurableFinpartition.dynamicalEntropy_def] at hu
  rcases sInf_lt_iff.mp hu with ⟨_, ⟨m, rfl⟩, hm_lt_u⟩
  obtain ⟨v, hm_lt_v, hv_lt_u⟩ := EReal.exists_between_coe_real hm_lt_u
  have huv_pos : 0 < u - v := by
    have hvu : v < u := by
      exact_mod_cast hv_lt_u
    linarith
  have hpart_nonneg : 0 ≤ part.partitionEntropy P := by
    rw [MeasurableFinpartition.partitionEntropy_def]
    exact entropy_nonneg _
  let A : EReal := ((((N : ℕ) - 1 : ℕ) : EReal) * part.partitionEntropy P)
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (by positivity) hpart_nonneg
  have hA_top : A < ⊤ := by
    rw [lt_top_iff_ne_top]
    dsimp [A]
    have hNat_ne_top : ((((N : ℕ) - 1 : ℕ) : EReal) ≠ ⊤) := by
      change (((((N : ℕ) - 1 : ℕ) : ℝ) : EReal) ≠ ⊤)
      exact EReal.coe_ne_top ((((N : ℕ) - 1 : ℕ) : ℝ))
    exact (EReal.mul_ne_top _ _).2 ⟨Or.inr hpart_nonneg, Or.inl (by positivity),
      Or.inl hNat_ne_top, Or.inr (partitionEntropy_lt_top P part).ne⟩
  rcases exists_pnat_mul_inv_lt_of_lt hA_nonneg hA_top huv_pos with ⟨k, hk_tail⟩
  let n : ℕ+ := k * m
  have hmain :
      (part.block τ hτ.measurable n).partitionEntropy P * (((n : ℕ) : EReal)⁻¹) <
        (v : EReal) := by
    have hmul_rate :=
      normalizedBlockEntropyRate_mul_le (P := P) (hτ := hτ) (part := part) k m
    exact lt_of_le_of_lt (by simpa [n] using hmul_rate) hm_lt_v
  have htail_le :
      A * (((n : ℕ) : EReal)⁻¹) ≤ A * (((k : ℕ) : EReal)⁻¹) := by
    have hnat : (k : ℕ) ≤ (n : ℕ) := by
      dsimp [n]
      have hm_one : 1 ≤ (m : ℕ) := by exact_mod_cast m.2
      have hmul : (k : ℕ) * 1 ≤ (k : ℕ) * (m : ℕ) := Nat.mul_le_mul_left _ hm_one
      simpa [Nat.mul_one] using hmul
    have hInv :
        (((n : ℕ) : EReal)⁻¹) ≤ (((k : ℕ) : EReal)⁻¹) := by
      change (((((n : ℕ) : ℝ) : EReal)⁻¹) ≤ ((((k : ℕ) : ℝ) : EReal)⁻¹))
      rw [← EReal.coe_inv, ← EReal.coe_inv]
      simpa [one_div] using
        (show 1 / ((n : ℕ) : ℝ) ≤ 1 / ((k : ℕ) : ℝ) from
          one_div_le_one_div_of_le (by exact_mod_cast k.2) (by exact_mod_cast hnat))
    exact mul_le_mul_of_nonneg_left hInv hA_nonneg
  have htail :
      A * (((n : ℕ) : EReal)⁻¹) < ((u - v : ℝ) : EReal) := by
    exact lt_of_le_of_lt htail_le (by simpa [n] using hk_tail)
  refine ⟨n, ?_⟩
  have hshift :=
    shiftedBlockEntropyRate_le_blockRate_add_prefixTail (P := P) (hτ := hτ) (part := part) N n
  calc
    (part.block τ hτ.measurable (N + n - 1)).partitionEntropy P * (((n : ℕ) : EReal)⁻¹) ≤
        (part.block τ hτ.measurable n).partitionEntropy P * (((n : ℕ) : EReal)⁻¹) +
          A * (((n : ℕ) : EReal)⁻¹) := by
      simpa [A] using hshift
    _ < (v : EReal) + (((u - v : ℝ) : EReal)) := EReal.add_lt_add hmain htail
    _ = (u : EReal) := by
      exact_mod_cast (show v + (u - v) = u by ring)

/-- For a measure-preserving map, every finite partition has entropy rate at most that of a
generating partition. -/
private theorem competitorDynamicalEntropy_le_generator
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : MeasurePreserving τ P P) (part : MeasurableFinpartition Ω)
    (hgen : IsGenerator τ part) (q : MeasurableFinpartition Ω) :
    h(P, τ, hτ.measurable; q) ≤ h(P, τ, hτ.measurable; part) := by
  let mOption : MeasurableSpace (Option q.parts) := ⊤
  have sOption : @MeasurableSingletonClass (Option q.parts) mOption :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hsmallError :
      ∀ {η : ℝ}, 0 < η →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ (e : SimpleFunc Ω (Option q.parts)),
            P {ω | e ω ≠ none} < ENNReal.ofReal δ →
            ∀ n : ℕ+,
              ((MeasurableFinpartition.ofSimpleFunc e).block τ hτ.measurable n).partitionEntropy P *
                (((n : ℕ) : EReal)⁻¹) < (η : EReal) := by
    intro η hη
    exact normalizedOptionBlockEntropyRateLtOfNonNoneMeasureLt
      (P := P) (hτ := hτ) (mOption := mOption) (sOption := sOption) hη
  by_contra hq
  have hgap : h(P, τ, hτ.measurable; part) < h(P, τ, hτ.measurable; q) :=
    lt_of_not_ge hq
  obtain ⟨u, hu_part, hu_q⟩ := EReal.exists_between_coe_real hgap
  obtain ⟨v, hv_part, hv_u⟩ := EReal.exists_between_coe_real hu_part
  have huv_pos : 0 < u - v := by
    exact sub_pos.mpr (EReal.coe_lt_coe_iff.mp hv_u)
  obtain ⟨δ, hδ_pos, hδ_small⟩ := hsmallError huv_pos
  rcases existsDecodedBlockCodeWithSmallError
      (P := P) (hτ := hτ.measurable) (part := part) hgen q hδ_pos with
    ⟨N, ψ, e, hdecode, hrare⟩
  obtain ⟨n, hnlt⟩ :=
    existsShiftedLongBlockRateLt (P := P) (hτ := hτ) (part := part) N hv_part
  let g : SimpleFunc Ω q.parts :=
    (part.block τ hτ.measurable N).toSimpleFunc.map ψ
  have hg_factor :
      g = fun ω ↦ ψ ((part.block τ hτ.measurable N).toSimpleFunc ω) := by
    funext ω
    rfl
  have hg_norm_lt :
      ((MeasurableFinpartition.ofSimpleFunc g).block τ hτ.measurable n).partitionEntropy P *
          (((n : ℕ) : EReal)⁻¹) <
        (v : EReal) := by
    have hg_long :
        ((MeasurableFinpartition.ofSimpleFunc g).block τ hτ.measurable n).partitionEntropy P ≤
          (part.block τ hτ.measurable (N + n - 1)).partitionEntropy P :=
      blockFactorEntropy_le_longBlockEntropy
        (P := P) (hτ := hτ.measurable) (part := part) (g := g) (ψ := ψ) hg_factor n
    have hinv_nonneg : 0 ≤ (((n : ℕ) : EReal)⁻¹) := by
      positivity
    have hnorm_le :
        ((MeasurableFinpartition.ofSimpleFunc g).block τ hτ.measurable n).partitionEntropy P *
            (((n : ℕ) : EReal)⁻¹) ≤
          (part.block τ hτ.measurable (N + n - 1)).partitionEntropy P * (((n : ℕ) : EReal)⁻¹) := by
      exact mul_le_mul_of_nonneg_right hg_long hinv_nonneg
    exact lt_of_le_of_lt hnorm_le hnlt
  have he_norm_lt :
      ((MeasurableFinpartition.ofSimpleFunc e).block τ hτ.measurable n).partitionEntropy P *
          (((n : ℕ) : EReal)⁻¹) <
        ((u - v : ℝ) : EReal) := by
    exact hδ_small e hrare n
  have hdecode_block :=
    blockPartitionEntropy_le_add_ofPointwiseDecode
      (P := P) (hτ := hτ.measurable) (q := q.toSimpleFunc) (g := g) (e := e)
      (mγ := mOption) (sγ := sOption) (decode := fun a o ↦ Option.elim o a id) hdecode n
  have hinv_nonneg : 0 ≤ (((n : ℕ) : EReal)⁻¹) := by
    positivity
  have hgnonneg :
      0 ≤ ((MeasurableFinpartition.ofSimpleFunc g).block τ hτ.measurable n).partitionEntropy P :=
    blockPartitionEntropy_nonneg P hτ.measurable (MeasurableFinpartition.ofSimpleFunc g) n
  have henonneg :
      0 ≤ ((MeasurableFinpartition.ofSimpleFunc e).block τ hτ.measurable n).partitionEntropy P :=
    blockPartitionEntropy_nonneg P hτ.measurable (MeasurableFinpartition.ofSimpleFunc e) n
  have hcontr : h(P, τ, hτ.measurable; q) < h(P, τ, hτ.measurable; q) := by
    let qCode : SimpleFunc Ω (Fin n → q.parts) := blockCode τ hτ.measurable q n
    have hqProbability : IsProbabilityMeasure (Measure.map qCode P) := Measure.isProbabilityMeasure_map qCode.aemeasurable
    have hq_block_entropy :
        (q.block τ hτ.measurable n).partitionEntropy P =
          ((MeasurableFinpartition.ofSimpleFunc q.toSimpleFunc).block τ hτ.measurable n).partitionEntropy P := by
      calc
        (q.block τ hτ.measurable n).partitionEntropy P =
            entropy ((Measure.toPMF (Measure.map qCode P) (h := hqProbability))) := by
          rw [block_eq_ofSimpleFunc_blockCode (hτ := hτ.measurable) (part := q) (n := n)]
          simpa [qCode] using (partitionEntropy_ofSimpleFunc_eq_entropy_law (P := P) (g := qCode))
        _ =
            ((MeasurableFinpartition.ofSimpleFunc q.toSimpleFunc).block τ hτ.measurable n).partitionEntropy P := by
          symm
          simpa [qCode, blockCode] using
            (blockPartitionEntropy_ofSimpleFunc_eq_entropy_valueBlockLaw
              (μ := P) (hτ := hτ.measurable) (g := q.toSimpleFunc) (n := n))
    calc
      h(P, τ, hτ.measurable; q) ≤
          (q.block τ hτ.measurable n).partitionEntropy P * (((n : ℕ) : EReal)⁻¹) :=
        dynamicalEntropy_le_blockTerm P τ hτ.measurable q n
      _ =
          ((MeasurableFinpartition.ofSimpleFunc q.toSimpleFunc).block τ hτ.measurable n).partitionEntropy P *
            (((n : ℕ) : EReal)⁻¹) := by
        rw [hq_block_entropy]
      _ ≤
          (((MeasurableFinpartition.ofSimpleFunc g).block τ hτ.measurable n).partitionEntropy P +
              ((MeasurableFinpartition.ofSimpleFunc e).block τ hτ.measurable n).partitionEntropy P) *
            (((n : ℕ) : EReal)⁻¹) := by
        exact mul_le_mul_of_nonneg_right hdecode_block hinv_nonneg
      _ =
          ((MeasurableFinpartition.ofSimpleFunc g).block τ hτ.measurable n).partitionEntropy P *
              (((n : ℕ) : EReal)⁻¹) +
            ((MeasurableFinpartition.ofSimpleFunc e).block τ hτ.measurable n).partitionEntropy P *
              (((n : ℕ) : EReal)⁻¹) := by
        exact EReal.right_distrib_of_nonneg hgnonneg henonneg
      _ < (v : EReal) + ((u - v : ℝ) : EReal) := by
        exact EReal.add_lt_add hg_norm_lt he_norm_lt
      _ = (u : EReal) := by
        exact_mod_cast (show v + (u - v) = u by ring)
      _ < h(P, τ, hτ.measurable; q) := hu_q
  exact lt_irrefl _ hcontr

/-- If `τ` preserves the probability measure `P` and `part` generates the measurable space
under `τ`, then the Kolmogorov--Sinai entropy of `τ` equals the dynamical entropy of `part`. -/
theorem kolmogorovSinai_eq_dynamicalEntropy_of_isGenerator
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Ω} (hτ : MeasurePreserving τ P P) (part : MeasurableFinpartition Ω)
    (hgen : IsGenerator τ part) :
    h(P, τ, hτ.measurable) = h(P, τ, hτ.measurable; part) := by
  -- Proof comment: the easy inequality comes directly from the defining supremum. The remaining
  -- direction is the generator comparison for arbitrary competitor partitions.
  refine le_antisymm ?_ (dynamicalEntropy_le_kolmogorovSinai P τ hτ.measurable part)
  -- Proof comment: after rewriting the Kolmogorov--Sinai entropy as a supremum, it suffices to
  -- dominate each competitor partition by the generating partition `part`.
  rw [kolmogorov_sinai_entropy_def]
  refine sSup_le ?_
  rintro _ ⟨q, rfl⟩
  exact competitorDynamicalEntropy_le_generator P hτ part hgen q

end MeasurableFinpartition
