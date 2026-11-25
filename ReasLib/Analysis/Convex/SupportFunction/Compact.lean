module

public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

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
  · simpa [Set.setOf_and, Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using hface_compact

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
  simpa [Set.setOf_and, Set.inter_comm] using hK_convex.inter hhyperplane

end SupportFunction

end
