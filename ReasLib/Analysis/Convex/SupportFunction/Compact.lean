/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Body
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

/-!
# Support functions of compact sets

The extended-real support function of a compact set is continuous. In
finite dimensions, a nonempty compact set has a nonempty compact set of
maximizers in each direction. The set of maximizers is convex when the
original set is convex.

For a convex body, the real projection of the support function equals
the attained supremum of the inner products in the given direction.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapters 3 and 7.
-/

public section

namespace SupportFunction

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a compact index set, the support function is continuous in its
argument. -/
lemma support_function_primal_continuous_of_isCompact
    {Q : Set E} (hQ_compact : IsCompact Q) :
    Continuous fun x : E ↦ support_function_primal Q x := by
  let φ : E → E → EReal := fun x g ↦ ↑(inner ℝ g x)
  have hφ : Continuous ↿φ := by
    -- The uncurried pairing map is continuous, and the `ℝ → EReal` coercion preserves that.
    exact continuous_coe_real_ereal.comp (continuous_snd.inner continuous_fst)
  -- The support function is the pointwise `sSup` of this continuous family over the compact set.
  exact hQ_compact.continuous_sSup hφ

/-- On a nonempty compact set, the active support face at `u` is
nonempty and compact. -/
lemma support_function_primal_active_face_nonempty_compact
    [FiniteDimensional ℝ E]
    {K : Set E} (hK_compact : IsCompact K) (hK_nonempty : K.Nonempty) {u : E} :
    ({g : E | g ∈ K ∧ inner ℝ g u = (support_function_primal K u).toReal}).Nonempty ∧
      IsCompact {g : E | g ∈ K ∧ inner ℝ g u = (support_function_primal K u).toReal} := by
  have hcont : ContinuousOn (fun z : E ↦ inner ℝ z u) K := by
    fun_prop
  obtain ⟨gMax, hgMax, hmax⟩ := hK_compact.exists_isMaxOn hK_nonempty hcont
  have hmaxE :
      IsMaxOn (fun z : E ↦ (((inner ℝ z u : ℝ)) : EReal)) K gMax := by
    intro z hz
    show (((inner ℝ z u : ℝ)) : EReal) ≤ (((inner ℝ gMax u : ℝ)) : EReal)
    exact_mod_cast hmax hz
  have hξ :
      support_function_primal K u = ((inner ℝ gMax u : ℝ) : EReal) :=
    support_function_eq_of_isGreatest_image _ ((innerₗ E).flip _)
      ⟨⟨_, hgMax, rfl⟩, by
        rintro _ ⟨z, hz, rfl⟩
        exact hmaxE hz⟩
  have hg_active : gMax ∈ {g : E | g ∈ K ∧ inner ℝ g u = (support_function_primal K u).toReal} := by
    -- A compact maximizer exposes the support value, so it belongs to the active face.
    refine ⟨hgMax, ?_⟩
    rw [hξ, EReal.toReal_coe]
  have hlevel_closed : IsClosed {g : E | inner ℝ g u = (support_function_primal K u).toReal} := by
    -- The active-face equality cuts out a closed affine hyperplane.
    exact isClosed_eq (by fun_prop) continuous_const
  have hface_compact :
      IsCompact (K ∩ {g : E | inner ℝ g u = (support_function_primal K u).toReal}) :=
    hK_compact.inter_right hlevel_closed
  constructor
  · exact ⟨gMax, hg_active⟩
  · simpa [Set.ofPred_and, Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using hface_compact

/-- For a convex set `K`, the level set where the pairing with `u` equals
the real projection of its primal support value is convex. -/
lemma support_function_primal_active_face_convex
    {K : Set E} (hK_convex : Convex ℝ K) {u : E} :
    Convex ℝ {g : E | g ∈ K ∧ inner ℝ g u = (support_function_primal K u).toReal} := by
  have hlin : IsLinearMap ℝ (fun g : E ↦ inner ℝ g u) := by
    refine ⟨?_, ?_⟩
    · intro x y
      simp [inner_add_left]
    · intro c x
      simp [inner_smul_left]
  have hhyperplane :
      Convex ℝ {g : E | inner ℝ g u = (support_function_primal K u).toReal} := by
    simpa using convex_hyperplane hlin (support_function_primal K u).toReal
  simpa [Set.ofPred_and, Set.inter_comm] using hK_convex.inter hhyperplane

end SupportFunction

end

@[expose] public section

namespace ConvexBody

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real-valued support function of `Q₂` is the `toReal` projection of its extended-real
primal support function. At `v`, this is the maximum of the pairing with `v` over `Q₂`. -/
noncomputable abbrev supportFunctionReal (Q2 : ConvexBody E) : E → ℝ :=
  fun v ↦ (SupportFunction.support_function_primal (Q2 : Set E) v).toReal

/-- The real support value of `Q₂` at `v` is the real projection of its primal support value. -/
@[simp] theorem supportFunctionReal_apply (Q2 : ConvexBody E) (v : E) :
    Q2.supportFunctionReal v = (SupportFunction.support_function_primal (Q2 : Set E) v).toReal :=
  rfl

/-- The linear functional `s ↦ ⟪s, x⟫` attains its maximum on the convex body `C`. -/
theorem exists_isMaxOn_inner (C : ConvexBody E) (x : E) :
    ∃ s ∈ (C : Set E), IsMaxOn (fun t : E ↦ inner ℝ t x) (C : Set E) s := by
  have hcont : Continuous (fun t : E ↦ inner ℝ t x) := continuous_id.inner continuous_const
  exact C.isCompact.exists_isMaxOn C.nonempty hcont.continuousOn

/-- The real support value of a convex body `C` at `x` is the supremum of the inner products
`⟪s, x⟫` over `s ∈ C`. -/
theorem supportFunctionReal_eq_sSup_inner (C : ConvexBody E) (x : E) :
    C.supportFunctionReal x = sSup ((fun s : E ↦ inner ℝ s x) '' (C : Set E)) := by
  obtain ⟨s, hsC, hsMax⟩ := C.exists_isMaxOn_inner x
  have hsGreatestReal :
      IsGreatest ((fun t : E ↦ inner ℝ t x) '' (C : Set E)) (inner ℝ s x) := by
    refine ⟨⟨s, hsC, rfl⟩, ?_⟩
    rintro _ ⟨t, htC, rfl⟩
    exact hsMax htC
  have hsSupReal :
      sSup ((fun t : E ↦ inner ℝ t x) '' (C : Set E)) = inner ℝ s x :=
    hsGreatestReal.csSup_eq
  have hsGreatestEReal :
      IsGreatest ((fun t : E ↦ (inner ℝ t x : EReal)) '' (C : Set E)) (inner ℝ s x : EReal) := by
    simpa only [Set.image_image] using
      (EReal.coe_strictMono.map_isGreatest).2 hsGreatestReal
  have hsSupEReal :
      sSup ((fun t : E ↦ (inner ℝ t x : EReal)) '' (C : Set E)) = (inner ℝ s x : EReal) :=
    hsGreatestEReal.csSup_eq
  calc
    C.supportFunctionReal x = (SupportFunction.support_function_primal (C : Set E) x).toReal :=
      C.supportFunctionReal_apply x
    _ = (sSup ((fun t : E ↦ (inner ℝ t x : EReal)) '' (C : Set E))).toReal := by
      rw [SupportFunction.support_function_primal_apply_eq_sSup]
    _ = inner ℝ s x := by
      rw [hsSupEReal, EReal.toReal_coe]
    _ = sSup ((fun t : E ↦ inner ℝ t x) '' (C : Set E)) := hsSupReal.symm


end ConvexBody

end
