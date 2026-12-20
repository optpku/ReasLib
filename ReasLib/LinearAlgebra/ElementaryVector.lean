/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao,
  Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang,
  Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Notation.Support
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card

/-!
# Elementary vectors of a subspace

An elementary vector is a nonzero vector in a coordinate subspace whose support is
minimal under inclusion among the supports of nonzero vectors in the subspace.
Nonzero scaling preserves elementarity, and two elementary vectors with the same
support are nonzero scalar multiples of one another.

With finitely many coordinates there are finitely many possible supports, so one can
choose a finite set of elementary representatives up to scaling. The elementary
vectors also span the subspace, by cancelling a coordinate to reduce support.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 22.
-/

public section

namespace Submodule

variable {𝕜 ι : Type*} [Field 𝕜]

/-- A vector is elementary in a submodule if it is a nonzero member and no nonzero member
has strictly smaller coordinate support. -/
@[expose] def IsElementaryVector (L : Submodule 𝕜 (ι → 𝕜)) (z : ι → 𝕜) : Prop :=
  z ≠ 0 ∧ z ∈ L ∧ ¬∃ y : ι → 𝕜, y ≠ 0 ∧ y ∈ L ∧ Function.support y ⊂ Function.support z

/-- Multiplying an elementary vector by a nonzero scalar preserves elementarity. -/
lemma IsElementaryVector.smul {L : Submodule 𝕜 (ι → 𝕜)} {z : ι → 𝕜} {c : 𝕜}
    (hc : c ≠ 0) (hz : L.IsElementaryVector z) : L.IsElementaryVector (c • z) := by
  obtain ⟨hzNe, hzL, hzMin⟩ := hz
  have hSupport := Function.support_const_smul_of_ne_zero c z hc
  refine ⟨Function.support_nonempty_iff.mp ?_, L.smul_mem c hzL, ?_⟩
  · rw [hSupport]
    exact Function.support_nonempty_iff.mpr hzNe
  · rwa [hSupport]

/-- Negating an elementary vector preserves elementarity. -/
lemma IsElementaryVector.neg {L : Submodule 𝕜 (ι → 𝕜)} {z : ι → 𝕜}
    (hz : L.IsElementaryVector z) : L.IsElementaryVector (-z) := by
  simpa only [neg_one_smul] using IsElementaryVector.smul (neg_ne_zero.mpr one_ne_zero) hz

private lemma exists_ne_zero_coordinate
    {z : ι → 𝕜} (hz : z ≠ 0) : ∃ i : ι, z i ≠ 0 := by
  exact Function.support_nonempty_iff.mpr hz

private lemma coord_eq_zero_iff_of_support_eq
    {z z' : ι → 𝕜} (hsupp : Function.support z = Function.support z') (i : ι) :
    z i = 0 ↔ z' i = 0 := by
  constructor
  · intro hzi
    -- A nonzero coordinate of `z'` would place `i` in the common support, contradicting `z i = 0`.
    by_contra hz'i
    have hi' : i ∈ Function.support z' := by
      simpa [Function.support] using hz'i
    have hi : i ∈ Function.support z := by
      rw [hsupp]
      exact hi'
    have hzi_ne : z i ≠ 0 := by
      simpa [Function.support] using hi
    exact hzi_ne hzi
  · intro hz'i
    -- The same support comparison works in the reverse direction.
    by_contra hzi
    have hi : i ∈ Function.support z := by
      simpa [Function.support] using hzi
    have hi' : i ∈ Function.support z' := by
      rw [← hsupp]
      exact hi
    have hz'i_ne : z' i ≠ 0 := by
      simpa [Function.support] using hi'
    exact hz'i_ne hz'i

private lemma support_sub_smul_subset
    {y z : ι → 𝕜} (hsubset : Function.support y ⊆ Function.support z) (c : 𝕜) :
    Function.support (z - c • y) ⊆ Function.support z := by
  intro j hj
  change z j ≠ 0
  -- Outside `Function.support z`, the smaller-support vector `y` also vanishes.
  by_contra hzj
  have hyj : y j = 0 := by
    by_contra hyj
    have hjy : j ∈ Function.support y := by
      simpa [Function.support] using hyj
    have hjz : j ∈ Function.support z := hsubset hjy
    have hzj_ne : z j ≠ 0 := by
      simpa [Function.support] using hjz
    exact hzj_ne hzj
  have hwj : (z - c • y) j = 0 := by
    simp [Pi.smul_apply, hzj, hyj]
  change (z - c • y) j ≠ 0 at hj
  exact hj hwj

private lemma support_cancel_ssubset
    {y z : ι → 𝕜} {i : ι}
    (hsubset : Function.support y ⊆ Function.support z) (hyi : y i ≠ 0) :
    Function.support (z - (z i / y i) • y) ⊂ Function.support z := by
  refine ⟨support_sub_smul_subset hsubset (z i / y i), ?_⟩
  intro hreverse
  -- The pivot belongs to `Function.support z`, but the chosen scalar cancels it in the new vector.
  have hiz : i ∈ Function.support z := hsubset (by simpa [Function.support] using hyi)
  have hiw : i ∈ Function.support (z - (z i / y i) • y) := hreverse hiz
  have hwi : (z - (z i / y i) • y) i = 0 := by
    calc
      (z - (z i / y i) • y) i = z i - (z i / y i) * y i := by
        simp [Pi.smul_apply]
      _ = z i - z i := by
        rw [div_mul_cancel₀ _ hyi]
      _ = 0 := sub_self _
  have hwi_ne : (z - (z i / y i) • y) i ≠ 0 := by
    simpa [Function.support] using hiw
  exact hwi_ne hwi

/-- Two elementary vectors of a submodule with equal coordinate support are nonzero scalar
multiples of each other. -/
lemma IsElementaryVector.exists_smul_eq_of_support_eq
    (L : Submodule 𝕜 (ι → 𝕜)) {z z' : ι → 𝕜}
    (hz : IsElementaryVector L z) (hz' : IsElementaryVector L z')
    (hsupp : Function.support z = Function.support z') :
    ∃ c : 𝕜, c ≠ 0 ∧ z' = c • z := by
  rcases hz with ⟨hz_ne, hz_mem, hz_min⟩
  rcases hz' with ⟨hz'_ne, hz'_mem, hz'_min⟩
  rcases exists_ne_zero_coordinate hz_ne with ⟨i, hzi⟩
  -- The common-support hypothesis gives a pivot where both vectors are nonzero.
  have hz'i : z' i ≠ 0 := by
    intro hz'i0
    exact hzi ((coord_eq_zero_iff_of_support_eq hsupp i).mpr hz'i0)
  let c : 𝕜 := z' i / z i
  let y : ι → 𝕜 := z' - c • z
  -- The cancellation vector stays in the same subspace.
  have hy_mem : y ∈ L := by
    dsimp [y, c]
    exact L.sub_mem hz'_mem (L.smul_mem _ hz_mem)
  by_cases hy_zero : y = 0
  · -- If the cancellation vector vanishes, the desired proportionality is immediate.
    refine ⟨c, div_ne_zero hz'i hzi, ?_⟩
    dsimp [y] at hy_zero
    exact sub_eq_zero.mp hy_zero
  · -- Otherwise `y` is a nonzero vector in `L` with strictly smaller support, contradicting
    -- the elementary minimality of `z'`.
    have hy_support : Function.support y ⊂ Function.support z' :=
      support_cancel_ssubset hsupp.le hzi
    exact False.elim (hz'_min ⟨y, hy_zero, hy_mem, hy_support⟩)

private abbrev RealizedElementarySupport
    (L : Submodule 𝕜 (ι → 𝕜)) :=
  {s : Set ι | ∃ z : ι → 𝕜, IsElementaryVector L z ∧ Function.support z = s}

private lemma realizedElementarySupports_finite
    [Finite ι] (L : Submodule 𝕜 (ι → 𝕜)) :
    (Set.univ : Set (RealizedElementarySupport L)).Finite := by
  classical
  -- The realized supports form a subtype of the finite type `Set ι`.
  exact Set.finite_univ

private lemma elementarySupportRepresentative_spec
    (L : Submodule 𝕜 (ι → 𝕜)) (s : RealizedElementarySupport L) :
    ∃ z : ι → 𝕜, IsElementaryVector L z ∧ Function.support z = s.1 :=
  s.property

private lemma elementarySupportRepresentative
    (L : Submodule 𝕜 (ι → 𝕜)) :
    ∃ representative : RealizedElementarySupport L → (ι → 𝕜),
      ∀ s, IsElementaryVector L (representative s) ∧ Function.support (representative s) = s.1 :=
  Classical.axiomOfChoice (elementarySupportRepresentative_spec L)

private lemma exists_representative_support_eq
    (L : Submodule 𝕜 (ι → 𝕜)) (representative : RealizedElementarySupport L → (ι → 𝕜))
    (hsupport : ∀ s, Function.support (representative s) = s.1)
    {z : ι → 𝕜} (hz : IsElementaryVector L z) :
    ∃ s, Function.support (representative s) = Function.support z :=
  ⟨⟨Function.support z, ⟨z, hz, rfl⟩⟩, hsupport _⟩

/-- A submodule on a finite coordinate type has a finite set of elementary representatives
such that each elementary vector is a nonzero scalar multiple of a representative. -/
theorem exists_finite_elementaryRepresentatives
    [Finite ι] (L : Submodule 𝕜 (ι → 𝕜)) :
    ∃ S : Set (ι → 𝕜), S.Finite ∧
      (∀ y : ι → 𝕜, y ∈ S → IsElementaryVector L y) ∧
      ∀ z : ι → 𝕜, IsElementaryVector L z →
        ∃ y ∈ S, ∃ c : 𝕜, c ≠ 0 ∧ z = c • y := by
  obtain ⟨representative, hrepresentative⟩ := elementarySupportRepresentative L
  let S : Set (ι → 𝕜) := representative '' Set.univ
  refine ⟨S, (realizedElementarySupports_finite L).image representative, ?_, ?_⟩
  · rintro y ⟨s, -, rfl⟩
    exact (hrepresentative s).1
  · intro z hz
    obtain ⟨s, hsupp⟩ :=
      exists_representative_support_eq L representative (fun s => (hrepresentative s).2) hz
    obtain ⟨c, hc, hzc⟩ :=
      IsElementaryVector.exists_smul_eq_of_support_eq L (hrepresentative s).1 hz hsupp
    exact ⟨representative s, ⟨s, Set.mem_univ s, rfl⟩, c, hc, hzc⟩

private lemma eq_zero_of_support_ncard_eq_zero
    [Finite ι] {z : ι → 𝕜} (hzcard : (Function.support z).ncard = 0) :
    z = 0 := by
  exact Function.support_eq_empty_iff.mp ((Set.ncard_eq_zero (Set.toFinite _)).mp hzcard)

/-- Every vector in a submodule on a finite coordinate type lies in the span of its
elementary vectors. -/
lemma mem_span_elementaryVectors
    [Finite ι] (L : Submodule 𝕜 (ι → 𝕜)) {z : ι → 𝕜} (hz : z ∈ L) :
    z ∈ Submodule.span 𝕜 {y : ι → 𝕜 | IsElementaryVector L y} := by
  classical
  let E : Set (ι → 𝕜) := {y : ι → 𝕜 | IsElementaryVector L y}
  have hspan :
      ∀ n : ℕ, ∀ {x : ι → 𝕜}, x ∈ L → (Function.support x).ncard ≤ n →
        x ∈ Submodule.span 𝕜 E := by
    intro n
    induction n with
    | zero =>
      intro x hx hxcard
      -- The zero-cardinality support case forces `x = 0`.
      have hx_zero : x = 0 := by
        exact eq_zero_of_support_ncard_eq_zero (Nat.le_zero.mp hxcard)
      simpa [hx_zero] using Submodule.zero_mem (Submodule.span 𝕜 E)
    | succ n ih =>
      intro x hx hxcard
      -- Split first on whether the current vector already vanishes.
      by_cases hx_zero : x = 0
      · simpa [hx_zero] using Submodule.zero_mem (Submodule.span 𝕜 E)
      · by_cases hxElem : IsElementaryVector L x
        · -- Elementary vectors belong to the span by construction.
          exact Submodule.subset_span hxElem
        · have hy_exists : ∃ y : ι → 𝕜,
              y ≠ 0 ∧ y ∈ L ∧ Function.support y ⊂ Function.support x := by
            by_contra hno
            exact hxElem ⟨hx_zero, hx, hno⟩
          rcases hy_exists with ⟨y, hy_zero, hy_mem, hy_support⟩
          have hy_card_lt : (Function.support y).ncard < (Function.support x).ncard :=
            Set.ncard_lt_ncard hy_support
          have hy_card_le : (Function.support y).ncard ≤ n := by
            exact Nat.lt_succ_iff.mp (lt_of_lt_of_le hy_card_lt hxcard)
          have hy_span : y ∈ Submodule.span 𝕜 E := ih hy_mem hy_card_le
          rcases exists_ne_zero_coordinate hy_zero with ⟨i, hyi⟩
          let c : 𝕜 := x i / y i
          let w : ι → 𝕜 := x - c • y
          have hw_mem : w ∈ L := by
            -- Submodules are closed under subtraction and scalar multiplication.
            dsimp [w, c]
            exact L.sub_mem hx (L.smul_mem _ hy_mem)
          have hw_support : Function.support w ⊂ Function.support x := by
            -- Cancelling the pivot coordinate strictly shrinks the support.
            dsimp [w, c]
            exact support_cancel_ssubset hy_support.1 hyi
          have hw_card_lt : (Function.support w).ncard < (Function.support x).ncard :=
            Set.ncard_lt_ncard hw_support
          have hw_card_le : (Function.support w).ncard ≤ n := by
            exact Nat.lt_succ_iff.mp (lt_of_lt_of_le hw_card_lt hxcard)
          have hw_span : w ∈ Submodule.span 𝕜 E := ih hw_mem hw_card_le
          have hc_y_span : c • y ∈ Submodule.span 𝕜 E := by
            -- The span is closed under scalar multiplication.
            exact Submodule.smul_mem (Submodule.span 𝕜 E) c hy_span
          have hsum_span : w + c • y ∈ Submodule.span 𝕜 E := by
            -- The span is also closed under addition.
            exact Submodule.add_mem (Submodule.span 𝕜 E) hw_span hc_y_span
          have hx_decomp : x = w + c • y := by
            -- Unfold the cancellation remainder and simplify coordinatewise.
            ext j
            simp [w, c, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
          simpa [hx_decomp] using hsum_span
  -- Apply the bounded-support induction at the actual support size of `z`.
  exact hspan (Function.support z).ncard hz le_rfl

end Submodule
