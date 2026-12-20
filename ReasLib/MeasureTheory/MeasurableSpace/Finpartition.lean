/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.PNatToNat
public import Mathlib.Order.Setoid.Partition
public import Mathlib.MeasureTheory.Function.SimpleFunc
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

/-!
# Finite measurable partitions and orbit blocks

A finite measurable partition has a simple function recording the atom of each
point, and a simple function gives a partition by its nonempty fibers. For a
measurable self-map, the first `n` visits to partition atoms give a block
code and its associated partition. If an observable factors through a block of
length `N`, its first `n` iterates factor through a block of length
`N + n - 1`. A generating partition is defined by requiring that all
iterated preimages of its atoms generate the ambient σ-algebra.
-/

@[expose] public section

open Function MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- A finite partition of `Ω` into nonempty measurable sets. -/
abbrev MeasurableFinpartition (Ω : Type u) [MeasurableSpace Ω] :=
  Finpartition (⊤ : Subtype (MeasurableSet : Set Ω → Prop))

namespace MeasurableFinpartition

/-- The atoms of a finite measurable partition carry the discrete measurable space. -/
instance instMeasurableSpaceParts (part : MeasurableFinpartition Ω) : MeasurableSpace part.parts := ⊤

/-- Each singleton in the discrete space of partition atoms is measurable. -/
instance instMeasurableSingletonClassParts (part : MeasurableFinpartition Ω) :
    MeasurableSingletonClass part.parts where
  measurableSet_singleton _ := by
    trivial

private theorem biUnion_parts_eq_univ (part : MeasurableFinpartition Ω) :
    (⋃ s ∈ part.parts, ((s : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) = Set.univ := by
  rw [← Finset.sup_set_eq_biUnion]
  exact part.sup_parts_apply (f := fun s ↦ (s : Set Ω)) (fun _ _ ↦ rfl) rfl

-- The atom code unfolds to this private indexed partition for downstream reductions.
set_option backward.privateInPublic true in
private noncomputable def indexed (part : MeasurableFinpartition Ω) :
    IndexedPartition fun s : part.parts ↦
      ((s.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω) := by
  classical
  refine IndexedPartition.mk' _ ?_ ?_ ?_
  · intro s t hst
    have hdisj :
        Disjoint (s.1 : Subtype (MeasurableSet : Set Ω → Prop)) t.1 :=
      part.disjoint s.2 t.2 (by simpa using hst)
    exact (disjoint_subtype_iff (fun {_ _} hx hy ↦ hx.inter hy) MeasurableSet.empty).1 hdisj
  · intro s
    rw [Set.nonempty_iff_ne_empty]
    intro hs
    apply part.ne_bot s.2
    ext ω
    simp [hs]
  · intro ω
    have :
        ω ∈ ⋃ s ∈ part.parts, ((s : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω) := by
      rw [biUnion_parts_eq_univ part]
      simp
    simpa [Set.mem_iUnion] using this

set_option backward.privateInPublic true in
/-- The finite-valued measurable map sending each point to the partition atom containing it. -/
noncomputable def toSimpleFunc (part : MeasurableFinpartition Ω) :
    SimpleFunc Ω part.parts where
  toFun := (indexed part).index
  measurableSet_fiber' s := by
    rw [show (indexed part).index ⁻¹' {s} =
      ((s.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω) by
      ext ω
      change (indexed part).index ω = s ↔
        ω ∈ ((s.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)
      rw [← (indexed part).mem_iff_index_eq]]
    exact s.1.2
  finite_range' := Set.toFinite _

/-- The fiber of the atom code over `s` is the underlying measurable set of `s`. -/
theorem toSimpleFunc_preimage_singleton (part : MeasurableFinpartition Ω) (s : part.parts) :
    part.toSimpleFunc ⁻¹' {s} = (s.1 : Set Ω) := by
  ext ω
  change (indexed part).index ω = s ↔ ω ∈ (s.1 : Set Ω)
  exact (indexed part).mem_iff_index_eq.symm

/-- The finite measurable partition into the nonempty fibers of a simple function. -/
noncomputable def ofSimpleFunc {α : Type*} (f : SimpleFunc Ω α) : MeasurableFinpartition Ω := by
  classical
  let parts : Finset (Set Ω) := f.range.image fun a ↦ f ⁻¹' ({a} : Set α)
  have hparts : Setoid.IsPartition (parts : Set (Set Ω)) := by
    refine Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_
    · intro s hs t ht hst
      refine Set.disjoint_left.2 fun ω hωs hωt ↦ hst ?_
      change s ∈ f.range.image (fun a ↦ f ⁻¹' ({a} : Set α)) at hs
      change t ∈ f.range.image (fun a ↦ f ⁻¹' ({a} : Set α)) at ht
      rcases Finset.mem_image.mp hs with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp ht with ⟨b, hb, rfl⟩
      have hfa : f ω = a := by
        simpa using hωs
      have hfb : f ω = b := by
        simpa using hωt
      subst a
      subst b
      rfl
    · intro ω
      refine ⟨f ⁻¹' ({f ω} : Set α), ?_, by simp⟩
      change f ⁻¹' ({f ω} : Set α) ∈ f.range.image (fun a ↦ f ⁻¹' ({a} : Set α))
      exact Finset.mem_image.mpr ⟨f ω, f.mem_range_self ω, rfl⟩
    · change ∅ ∉ f.range.image (fun a ↦ f ⁻¹' ({a} : Set α))
      intro hempty
      rcases Finset.mem_image.mp hempty with ⟨a, ha, haeq⟩
      rcases f.mem_range.mp ha with ⟨ω, rfl⟩
      have : ω ∈ f ⁻¹' ({f ω} : Set α) := by
        simp
      simp [haeq] at this
  let P₀ : Finpartition (Set.univ : Set Ω) := hparts.finpartition
  exact P₀.toSubtype
    (fun {_ _} hx hy ↦ hx.union hy)
    (fun {_ _} hx hy ↦ hx.inter hy)
    MeasurableSet.empty
    MeasurableSet.univ
    (fun p hp ↦ by
      change p ∈ f.range.image (fun a ↦ f ⁻¹' ({a} : Set α)) at hp
      rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
      exact f.measurableSet_fiber a)

/-- A measurable set is an atom of the partition of `f` exactly when it is a fiber over a value
in the range of `f`. -/
theorem mem_parts_ofSimpleFunc_iff {α : Type*} (f : SimpleFunc Ω α)
    (s : Subtype (MeasurableSet : Set Ω → Prop)) :
    s ∈ (ofSimpleFunc f).parts ↔ ∃ a ∈ f.range, f ⁻¹' ({a} : Set α) = (s : Set Ω) := by
  classical
  rw [ofSimpleFunc, Finpartition.mem_toSubtype_iff]
  exact Finset.mem_image

private theorem measurable_blockCode (τ : Ω → Ω) (hτ : Measurable τ)
    (part : MeasurableFinpartition Ω) (n : ℕ+) :
    Measurable (fun ω : Ω ↦ fun i : Fin n ↦ (toSimpleFunc part) ((τ^[i]) ω)) := by
  refine Measurable.of_eval fun i ↦ ?_
  exact (toSimpleFunc part).measurable.comp (Measurable.iterate hτ i)

set_option backward.privateInPublic true in
/-- The length-`n` word records the first `n` atoms visited by an orbit. -/
noncomputable def blockCode (τ : Ω → Ω) (hτ : Measurable τ)
    (part : MeasurableFinpartition Ω) (n : ℕ+) :
    SimpleFunc Ω (Fin n → part.parts) where
  toFun := fun ω : Ω ↦ fun i : Fin n ↦ (toSimpleFunc part) ((τ^[i]) ω)
  measurableSet_fiber' s := by
    exact measurable_blockCode τ hτ part n (measurableSet_singleton s)
  finite_range' := Set.toFinite _

set_option backward.privateInPublic true in
/-- The length-`n` joined partition obtained by recording the first `n` iterates of `τ`. -/
noncomputable def block (τ : Ω → Ω) (hτ : Measurable τ)
    (part : MeasurableFinpartition Ω) (n : ℕ+) : MeasurableFinpartition Ω :=
  ofSimpleFunc (blockCode τ hτ part n)

/-- A finite measurable partition generates the ambient σ-algebra if
that σ-algebra is generated by all backward iterates of its atoms. -/
def IsGenerator {Ω : Type*} [MeasurableSpace Ω] (τ : Ω → Ω)
    (part : MeasurableFinpartition Ω) : Prop :=
  MeasurableSpace.generateFrom
      (⋃ n : ℕ,
        Set.range fun A : part.parts ↦
          (τ^[n]) ⁻¹' ((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) =
    ‹MeasurableSpace Ω›

/-- Membership in a partition atom is equivalent to selecting that atom
under the canonical coding. -/
theorem mem_atom_iff_toSimpleFunc_eq {Ω : Type*} [MeasurableSpace Ω]
    (part : MeasurableFinpartition Ω) {A : part.parts} {ω : Ω} :
    ω ∈ (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) ↔ part.toSimpleFunc ω = A := by
  have heq := Set.ext_iff.mp (toSimpleFunc_preimage_singleton part A) ω
  exact heq.symm

/-- The realized values of a simple function correspond to the atoms of its fiber partition. -/
noncomputable def ofSimpleFuncRangeEquivParts {Ω : Type*} [MeasurableSpace Ω]
    {α : Type*} (g : SimpleFunc Ω α) :
    Set.range g ≃ (ofSimpleFunc g).parts := by
  let fiber : Set.range g → (ofSimpleFunc g).parts := fun a ↦
    ⟨⟨g ⁻¹' {a.1}, g.measurableSet_fiber a.1⟩,
      (mem_parts_ofSimpleFunc_iff g _).2 ⟨a.1, g.mem_range.2 a.2, rfl⟩⟩
  refine Equiv.ofBijective fiber ⟨?_, ?_⟩
  · intro a b hab
    rcases a.2 with ⟨ω, hω⟩
    have hsets := congrArg (fun A : (ofSimpleFunc g).parts ↦ (A.1 : Set Ω)) hab
    have ha : ω ∈ ((fiber a).1 : Set Ω) := Set.mem_singleton_iff.mpr hω
    rw [hsets] at ha
    exact Subtype.ext (hω.symm.trans (Set.mem_singleton_iff.mp ha))
  · intro A
    obtain ⟨a, ha, hA⟩ := (mem_parts_ofSimpleFunc_iff g A.1).1 A.2
    exact ⟨⟨a, g.mem_range.1 ha⟩, Subtype.ext (Subtype.ext hA)⟩

/-- Each atom of `MeasurableFinpartition.ofSimpleFunc g` remembers the
unique value whose fiber it is. -/
noncomputable def ofSimpleFuncFiberValue {Ω : Type*} [MeasurableSpace Ω] {α : Type*}
    (g : SimpleFunc Ω α) (A : (MeasurableFinpartition.ofSimpleFunc g).parts) : α :=
  ((ofSimpleFuncRangeEquivParts g).symm A).1

/-- The underlying set of an `ofSimpleFunc` atom is exactly the fiber
over its remembered value. -/
theorem ofSimpleFuncFiberValue_spec {Ω : Type*} [MeasurableSpace Ω] {α : Type*}
    (g : SimpleFunc Ω α) (A : (MeasurableFinpartition.ofSimpleFunc g).parts) :
    g ⁻¹' ({ofSimpleFuncFiberValue g A} : Set α) =
      (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) := by
  exact congrArg (fun B : (ofSimpleFunc g).parts ↦ (B.1 : Set Ω))
    ((ofSimpleFuncRangeEquivParts g).apply_symm_apply A)

/-- The original simple function factors through the canonical atom code
of the partition built from its fibers. -/
theorem simpleFunc_eq_ofSimpleFuncFiberValue_comp_toSimpleFunc {Ω : Type*}
    [MeasurableSpace Ω] {α : Type*} (g : SimpleFunc Ω α) :
    g = fun ω ↦ ofSimpleFuncFiberValue g ((MeasurableFinpartition.ofSimpleFunc g).toSimpleFunc ω) := by
  funext ω
  have hmem := (mem_atom_iff_toSimpleFunc_eq (ofSimpleFunc g)).2
    (rfl : (ofSimpleFunc g).toSimpleFunc ω = (ofSimpleFunc g).toSimpleFunc ω)
  rw [← ofSimpleFuncFiberValue_spec] at hmem
  exact Set.mem_singleton_iff.mp hmem

/-- The remembered fiber values injectively label the atoms of
`MeasurableFinpartition.ofSimpleFunc g`. -/
theorem ofSimpleFuncFiberValue_injective {Ω : Type*} [MeasurableSpace Ω] {α : Type*}
    (g : SimpleFunc Ω α) :
    Function.Injective (ofSimpleFuncFiberValue g) := by
  intro A B hAB
  -- Proof comment: equal remembered values give equal singleton fibers, hence equal atoms.
  apply Subtype.ext
  apply Subtype.ext
  calc
    (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) =
        g ⁻¹' ({ofSimpleFuncFiberValue g A} : Set α) := by
          symm
          exact ofSimpleFuncFiberValue_spec g A
    _ = g ⁻¹' ({ofSimpleFuncFiberValue g B} : Set α) := by rw [hAB]
    _ = (((B.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) := by
          exact ofSimpleFuncFiberValue_spec g B

/-- The length-`n` block partition is the fiber partition of the code recording
the first `n` visited atoms. -/
theorem block_eq_ofSimpleFunc_blockCode {Ω : Type*} [MeasurableSpace Ω]
    {τ : Ω → Ω} (hτ : Measurable τ) (part : MeasurableFinpartition Ω) (n : ℕ+) :
    part.block τ hτ n = MeasurableFinpartition.ofSimpleFunc (blockCode τ hτ part n) := by
  -- Proof comment: both sides unfold to the same `ofSimpleFunc` presentation of the block code.
  rfl

/-- A finite-valued code that is constant on each atom of a partition
factors through the canonical partition code. -/
theorem exists_atomCode_factor_of_constantOnAtoms
    {Ω : Type*} [MeasurableSpace Ω] {α : Type*} (part : MeasurableFinpartition Ω)
    (g : SimpleFunc Ω α)
    (hmono :
      ∀ {A : part.parts} {ω ω' : Ω},
        ω ∈ (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) →
        ω' ∈ (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) →
        g ω = g ω') :
    ∃ Φ : part.parts → (MeasurableFinpartition.ofSimpleFunc g).parts,
      ((MeasurableFinpartition.ofSimpleFunc g).toSimpleFunc :
          Ω → (MeasurableFinpartition.ofSimpleFunc g).parts) =
        fun ω ↦ Φ (part.toSimpleFunc ω) := by
  classical
  have hreps :
      ∀ A : part.parts,
        ∃ ω : Ω, ω ∈ (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) := by
    intro A
    have hA_nonempty :
        ((((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) : Set Ω).Nonempty := by
      by_contra hA_nonempty
      apply part.ne_bot A.2
      ext ω
      simp [Set.not_nonempty_iff_eq_empty.mp hA_nonempty]
    exact hA_nonempty
  choose rep hrep using hreps
  let Φ : part.parts → (MeasurableFinpartition.ofSimpleFunc g).parts := fun A ↦
    ⟨⟨g ⁻¹' ({g (rep A)} : Set α), g.measurableSet_fiber (g (rep A))⟩,
      (mem_parts_ofSimpleFunc_iff g _).2 ⟨_, g.mem_range_self (rep A), rfl⟩⟩
  refine ⟨Φ, funext ?_⟩
  intro ω
  -- Proof comment: the selected atom contains `ω`, so monochromaticity identifies `g ω` with the
  -- representative value used to define `Φ`.
  apply (mem_atom_iff_toSimpleFunc_eq (MeasurableFinpartition.ofSimpleFunc g)).mp
  change g ω = g (rep (part.toSimpleFunc ω))
  exact hmono ((mem_atom_iff_toSimpleFunc_eq part).2 rfl) (hrep (part.toSimpleFunc ω))

/-- Equality of atoms in an `ofSimpleFunc` partition forces equality of
the underlying simple-function values. -/
private theorem eq_of_toSimpleFunc_eq_of_ofSimpleFunc
    {Ω : Type*} [MeasurableSpace Ω] {α : Type*} (g : SimpleFunc Ω α) {ω ω' : Ω}
    (h :
      (MeasurableFinpartition.ofSimpleFunc g).toSimpleFunc ω =
        (MeasurableFinpartition.ofSimpleFunc g).toSimpleFunc ω') :
    g ω = g ω' := by
  have hω := congrFun (simpleFunc_eq_ofSimpleFuncFiberValue_comp_toSimpleFunc g) ω
  have hω' := congrFun (simpleFunc_eq_ofSimpleFuncFiberValue_comp_toSimpleFunc g) ω'
  exact hω.trans ((congrArg (ofSimpleFuncFiberValue g) h).trans hω'.symm)

/-- Equal simple-function values give equal atoms in the partition built
from that simple function. -/
private theorem toSimpleFunc_eq_of_eq_of_ofSimpleFunc
    {Ω : Type*} [MeasurableSpace Ω] {α : Type*} (g : SimpleFunc Ω α) {ω ω' : Ω}
    (h : g ω = g ω') :
    (MeasurableFinpartition.ofSimpleFunc g).toSimpleFunc ω =
      (MeasurableFinpartition.ofSimpleFunc g).toSimpleFunc ω' := by
  apply ofSimpleFuncFiberValue_injective g
  have hω := congrFun (simpleFunc_eq_ofSimpleFuncFiberValue_comp_toSimpleFunc g) ω
  have hω' := congrFun (simpleFunc_eq_ofSimpleFuncFiberValue_comp_toSimpleFunc g) ω'
  exact hω.symm.trans (h.trans hω')

/-- Two points have the same finite word exactly when they lie in the same block atom. -/
theorem blockCode_eq_iff_toSimpleFunc_block_eq {Ω : Type*} [MeasurableSpace Ω]
    {τ : Ω → Ω} (hτ : Measurable τ) (part : MeasurableFinpartition Ω) (n : ℕ+)
    {ω ω' : Ω} :
    blockCode τ hτ part n ω = blockCode τ hτ part n ω' ↔
      (part.block τ hτ n).toSimpleFunc ω = (part.block τ hτ n).toSimpleFunc ω' := by
  rw [block_eq_ofSimpleFunc_blockCode]
  exact ⟨toSimpleFunc_eq_of_eq_of_ofSimpleFunc _, eq_of_toSimpleFunc_eq_of_ofSimpleFunc _⟩

/-- If a code factors through the `N`-block partition of `part`, then
its length-`n` block partition factors through the long block partition of length `N + n - 1`. -/
theorem exists_blockFactor_of_block
    {Ω : Type*} [MeasurableSpace Ω] {τ : Ω → Ω} (hτ : Measurable τ)
    (part : MeasurableFinpartition Ω) {α : Type*} (g : SimpleFunc Ω α)
    {N : ℕ+} {ψ : (part.block τ hτ N).parts → α}
    (hg : g = fun ω ↦ ψ ((part.block τ hτ N).toSimpleFunc ω)) (n : ℕ+) :
    ∃ Φ : (part.block τ hτ (N + n - 1)).parts →
        ((MeasurableFinpartition.ofSimpleFunc g).block τ hτ n).parts,
      (((MeasurableFinpartition.ofSimpleFunc g).block τ hτ n).toSimpleFunc :
          Ω → ((MeasurableFinpartition.ofSimpleFunc g).block τ hτ n).parts) =
        fun ω ↦ Φ ((part.block τ hτ (N + n - 1)).toSimpleFunc ω) := by
  have hmono :
      ∀ {A : (part.block τ hτ (N + n - 1)).parts} {ω ω' : Ω},
        ω ∈ (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) →
        ω' ∈ (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) →
        blockCode τ hτ (MeasurableFinpartition.ofSimpleFunc g) n ω =
          blockCode τ hτ (MeasurableFinpartition.ofSimpleFunc g) n ω' := by
    intro A ω ω' hω hω'
    have hsameLong :
        (part.block τ hτ (N + n - 1)).toSimpleFunc ω =
          (part.block τ hτ (N + n - 1)).toSimpleFunc ω' :=
      ((mem_atom_iff_toSimpleFunc_eq _).1 hω).trans
        ((mem_atom_iff_toSimpleFunc_eq _).1 hω').symm
    have hprefixLong :
        blockCode τ hτ part (N + n - 1) ω =
          blockCode τ hτ part (N + n - 1) ω' :=
      (blockCode_eq_iff_toSimpleFunc_block_eq hτ part (N + n - 1)).mpr hsameLong
    funext i
    have hNBlock :
        (part.block τ hτ N).toSimpleFunc ((τ^[i]) ω) =
          (part.block τ hτ N).toSimpleFunc ((τ^[i]) ω') := by
      have hcode :
          blockCode τ hτ part N ((τ^[i]) ω) =
            blockCode τ hτ part N ((τ^[i]) ω') := by
        funext j
        have hi_lt : (i : ℕ) < (n : ℕ) := i.2
        have hj_lt : (j : ℕ) < (N : ℕ) := j.2
        have hij_lt : (j : ℕ) + (i : ℕ) < ((N + n - 1 : ℕ+) : ℕ) := by
          pnat_to_nat
          omega
        have hcoord := congrFun hprefixLong
          (⟨(j : ℕ) + (i : ℕ), hij_lt⟩ : Fin (((N + n - 1 : ℕ+) : ℕ)))
        -- Proof comment: the long block already contains the length-`N` window beginning at the
        -- shift `i`, so equality of long prefix codes gives equality of shifted `N`-blocks.
        simpa [blockCode, Function.iterate_add_apply] using hcoord
      exact (blockCode_eq_iff_toSimpleFunc_block_eq hτ part N).mp hcode
    have hgω :
        g ((τ^[i]) ω) = ψ ((part.block τ hτ N).toSimpleFunc ((τ^[i]) ω)) := by
      simpa using congrArg (fun f : Ω → α ↦ f ((τ^[i]) ω)) hg
    have hgω' :
        g ((τ^[i]) ω') = ψ ((part.block τ hτ N).toSimpleFunc ((τ^[i]) ω')) := by
      simpa using congrArg (fun f : Ω → α ↦ f ((τ^[i]) ω')) hg
    have hgshift :
        g ((τ^[i]) ω) = g ((τ^[i]) ω') := by
      calc
        g ((τ^[i]) ω) = ψ ((part.block τ hτ N).toSimpleFunc ((τ^[i]) ω)) := hgω
        _ = ψ ((part.block τ hτ N).toSimpleFunc ((τ^[i]) ω')) := by
          exact congrArg ψ hNBlock
        _ = g ((τ^[i]) ω') := hgω'.symm
    -- Proof comment: once the shifted `g`-values agree, the corresponding `ofSimpleFunc` atom
    -- codes agree at coordinate `i`.
    exact toSimpleFunc_eq_of_eq_of_ofSimpleFunc g hgshift
  -- Proof comment: after proving monochromaticity on each long `part`-block atom, the canonical
  -- factorization through the long block partition follows from the generic monochromaticity API.
  change ∃ Φ : (part.block τ hτ (N + n - 1)).parts →
      (ofSimpleFunc (blockCode τ hτ (ofSimpleFunc g) n)).parts, _
  exact exists_atomCode_factor_of_constantOnAtoms
    (part.block τ hτ (N + n - 1)) (blockCode τ hτ (ofSimpleFunc g) n) hmono

end MeasurableFinpartition
