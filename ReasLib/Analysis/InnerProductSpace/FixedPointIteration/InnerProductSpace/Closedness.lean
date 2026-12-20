/-
Copyright (c) 2025 Yifan Bai, Yantao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, fixed-point-iterations-in-lean, Yifan Bai, Yantao Li
Source: https://github.com/TTony2019/fixed-point-iterations-in-lean
-/
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
import Mathlib.Analysis.LocallyConvex.WeakSpace
import ReasLib.Analysis.Convex.WeakClosed
import ReasLib.Analysis.InnerProductSpace.Demiclosed
import ReasLib.Analysis.InnerProductSpace.FixedPointIteration.InnerProductSpace.WeakConverge
import ReasLib.Analysis.InnerProductSpace.FixedPointIteration.Nonexpansive.Definitions

/-!
# Weak closedness and demiclosedness

Norm-closed convex sets are weakly closed. The residual of a nonexpansive map
on a weakly sequentially closed domain is demiclosed.
-/

open WeakBilin Filter Topology Nonexpansive_operator Function

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set is weakly closed when its image in the weak topology is closed. -/
def IsWeaklyClosed (s : Set H) := IsClosed ((toWeakSpace ℝ H) '' s)

/-- A set is weakly sequentially closed when its image in the weak topology is sequentially
closed. -/
def IsWeaklySeqClosed (s : Set H) := IsSeqClosed ((toWeakSpace ℝ H) '' s)

/-- Passing to the weak topology leaves the underlying set of points unchanged. -/
lemma s_eq (s : Set H) : s = ((fun a ↦ (toWeakSpace ℝ H) a) '' s) := by
  exact Eq.symm (Set.EqOn.image_eq_self fun ⦃x⦄ ↦ congrFun rfl)

/-- Every weakly sequentially closed set is sequentially closed in the norm topology. -/
theorem convex_weakly_seq_closed [CompleteSpace H] (s : Set H) (hw : IsWeaklySeqClosed s) :
  IsSeqClosed s := by
  unfold IsWeaklySeqClosed at hw
  have hcont : Continuous (toWeakSpace ℝ H : H → WeakSpace ℝ H) :=
    (toWeakSpaceCLM ℝ H).continuous
  simpa only [Set.preimage_image_eq s (toWeakSpace ℝ H).injective] using
    hw.preimage hcont.seqContinuous

/-- The inverse of the canonical map from the real line into its weak space is continuous
from the weak topology to the norm topology. -/
theorem continuous_real_weakspace : Continuous (toWeakSpace ℝ ℝ).symm := by
  have heq (w : ℝ): (toWeakSpace ℝ ℝ).symm w = (topDualPairing ℝ ℝ).flip w 1 := by
    simp [topDualPairing_apply]; rfl
  have heq' : (toWeakSpace ℝ ℝ).symm.toFun = fun w => (topDualPairing ℝ ℝ).flip w 1 := by
    ext w; exact heq w
  change Continuous (toWeakSpace ℝ ℝ).symm.toFun; rw [heq']
  exact eval_continuous (topDualPairing ℝ ℝ).flip 1

/-- A norm-closed convex set in a real Hilbert space is weakly closed. -/
theorem closed_is_weakly_closed [CompleteSpace H] (s : Set H)
  (hs : Convex ℝ s) (hw : IsClosed s) : IsWeaklyClosed s :=
  (isClosed_iff_weak_image_isClosed_of_convex hs).mp hw

/-- Every weakly closed set is weakly sequentially closed. -/
theorem weakly_closed_seq_closed (s : Set H) (hs : IsWeaklyClosed s) :
   IsWeaklySeqClosed s := by
  simp only [IsWeaklyClosed] at hs
  simp only [IsWeaklySeqClosed]
  exact IsClosed.isSeqClosed hs

/-- A norm-closed convex set in a real Hilbert space is weakly sequentially closed. -/
theorem closed_is_weakly_seq_closed [CompleteSpace H] (s : Set H) (hs : Convex ℝ s)
  (hc : IsClosed s) : IsWeaklySeqClosed s :=
  weakly_closed_seq_closed s (closed_is_weakly_closed s hs hc)

/-- For a nonempty, weakly sequentially closed domain `D`, demiclosedness at `u` means
that if a sequence in `D` converges weakly to `l ∈ D` and its images under `T` converge in
norm to `u`, then `T l = u`. -/
def DemiclosedAt (D : Set H) (T : H → H) (u : H) : Prop :=
  (hD : D.Nonempty) → (hw : IsWeaklySeqClosed D) →
  ∀ (x : ℕ → H), (∀ n, x n ∈ D) → ∀ (l : H), l ∈ D → WeakConverge x l →
  Tendsto (fun n => T (x n)) atTop (𝓝 u) → T l = u

/-- A map is demiclosed on `D` if it is demiclosed there at every norm limit `u`. -/
def DemiclosedOn (T : H → H) (D : Set H) : Prop := ∀ u : H, _root_.DemiclosedAt D T u

/-- Browder's demiclosedness principle. If `T` is nonexpansive on `D` in a real Hilbert space,
then its residual `id - T` is demiclosed on `D`. -/
theorem browder_demiclosed_principle [CompleteSpace H] {D : Set H} {T : H → H}
  (hT_nonexp : NonexpansiveOn T D) : DemiclosedOn (id - T) D := by
  unfold DemiclosedOn _root_.DemiclosedAt
  intro u _ hD x hx p _ hw he
  unfold IsWeaklySeqClosed at hD
  unfold NonexpansiveOn at hT_nonexp
  unfold WeakConverge at hw
  simp only [Pi.sub_apply, id_eq] at he ⊢
  exact browder_demiclosedness_principle hD hT_nonexp hx hw he

/-- Let `T` be nonexpansive on a nonempty, norm-closed convex set `D` in a real Hilbert space.
If a sequence `x` in `D` converges weakly to `p ∈ D` and its residuals `x n - T (x n)`
converge in norm to zero, then `p` is a fixed point of `T`. -/
lemma weakLimit_mem_fixedPoints_of_strongly_tendsto_sub [CompleteSpace H]
  {D : Set H} (hD_closed : IsClosed D) (hDc : Convex ℝ D) (hDn : D.Nonempty)
  {T : H → H} (hT_nonexp : NonexpansiveOn T D) (x : ℕ → H) (hx : ∀ n, x n ∈ D)
  (p : H) (hp : p ∈ D) (hw : WeakConverge x p)
  (he : Tendsto (fun n => x n - T (x n)) atTop (𝓝 0)) : p ∈ Fix T := by
  have h_wk_seq_closed : IsWeaklySeqClosed D := by
    apply closed_is_weakly_seq_closed;
    · exact hDc
    · exact hD_closed
  have h_demiclosed := browder_demiclosed_principle hT_nonexp
  have h_p_minus_Tp_zero : p - T p = 0 := by
    apply h_demiclosed
    · exact hDn
    · exact h_wk_seq_closed
    · exact hx
    · exact hp
    · exact hw
    · exact he
  simp only [Fix]
  simp only [sub_eq_zero] at h_p_minus_Tp_zero
  exact id (Eq.symm h_p_minus_Tp_zero)
