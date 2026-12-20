/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.RealFamily
public import ReasLib.Analysis.Convex.Bifunction.RealDifferentiability
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-!
# Gradient convergence for real concave-convex bifunctions

On a product of open convex sets in finite-dimensional coordinate spaces,
a real concave-convex bifunction has a continuous split gradient on its
differentiability locus. The gradient is expressed using the Fréchet derivative
in concatenated coordinates.

If differentiable concave-convex bifunctions converge pointwise to a
differentiable concave-convex limit, their gradients converge along convergent
sequences of points in the product. In particular, they converge pointwise
and uniformly on each closed bounded subset of the product. Convergence of the
bifunctions to the prescribed limit on a dense subproduct suffices.
-/

public section

open scoped Topology Pointwise

namespace Bifunction

open Filter Set

private theorem tendsto_kernel_along_of_eventually_mem
    {m n : ℕ} {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {KSeq : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hC_open : IsOpen C) (hD_open : IsOpen D)
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hKSeq : ∀ i, IsRealConcaveConvexOn C D (KSeq i))
    (hpointwise : ∀ u ∈ C, ∀ v ∈ D, Tendsto (fun i => KSeq i u v) atTop (𝓝 (K u v)))
    {p : (Fin m → ℝ) × (Fin n → ℝ)} (hp : p ∈ C ×ˢ D)
    {pSeq : ℕ → (Fin m → ℝ) × (Fin n → ℝ)} (ht : Tendsto pSeq atTop (𝓝 p)) :
    Tendsto (fun i => KSeq i (pSeq i).1 (pSeq i).2) atTop (𝓝 (K p.1 p.2)) := by
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp ((hC_open.prod hD_open).mem_nhds hp)
  let S := Metric.closedBall p (r / 2)
  have hS : S ⊆ C ×ˢ D := by
    intro q hq
    exact hBall (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hq) (by linarith)))
  have hBounded : Function.PointwiseBoundedOn (fun i => Function.uncurry (KSeq i)) (C ×ˢ D) :=
    fun q hq => Metric.isBounded_range_of_tendsto _ (hpointwise q.1 hq.1 q.2 hq.2)
  obtain ⟨L, hL⟩ := equiLipschitzOn_pi_of_pointwiseBounded hC_open hD_open hC_conv hD_conv
    hKSeq hBounded S hS Metric.isClosed_closedBall (isCompact_closedBall _ _).isBounded
  have hpS : p ∈ S := Metric.mem_closedBall_self (by positivity)
  have hevent : ∀ᶠ i in atTop, pSeq i ∈ S :=
    ht.eventually (Metric.closedBall_mem_nhds p (by positivity))
  have hdist : Tendsto (fun i => dist (KSeq i (pSeq i).1 (pSeq i).2) (KSeq i p.1 p.2))
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (g := fun i => (L : ℝ) * dist (pSeq i) p)
    · filter_upwards [hevent] with i hi
      exact (hL i).dist_le_mul _ hi _ hpS
    · simpa using (tendsto_iff_dist_tendsto_zero.mp ht).const_mul (L : ℝ)
  have hDiff : Tendsto (fun i => KSeq i (pSeq i).1 (pSeq i).2 - KSeq i p.1 p.2)
      atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa [Real.dist_eq] using hdist)
  simpa using hDiff.add (hpointwise p.1 hp.1 p.2 hp.2)

private theorem tendsto_derivative_of_convexOn
    {f : ℝ → ℝ} {fSeq : ℕ → ℝ → ℝ} {a : ℝ} {aSeq : ℕ → ℝ}
    {S : Set ℝ} {SSeq : ℕ → Set ℝ} (hS : S ∈ 𝓝 (0 : ℝ))
    (hConv : ∀ i, ConvexOn ℝ (SSeq i) (fSeq i))
    (hMem : ∀ t ∈ S, ∀ᶠ i in atTop, t ∈ SSeq i)
    (hf : HasDerivAt f a 0) (hfSeq : ∀ i, HasDerivAt (fSeq i) (aSeq i) 0)
    (hVal : ∀ t ∈ S, Tendsto (fun i => fSeq i t) atTop (𝓝 (f t))) :
    Tendsto aSeq atTop (𝓝 a) := by
  have hZero : (0 : ℝ) ∈ S := mem_of_mem_nhds hS
  have hSecant (t : ℝ) (ht : t ∈ S) :
      Tendsto (fun i => slope (fSeq i) 0 t) atTop (𝓝 (slope f 0 t)) := by
    simpa only [slope_def_field, sub_zero] using ((hVal t ht).sub (hVal 0 hZero)).div_const t
  obtain ⟨hLeft, hRight⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hf
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    have hNear : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ S ∧ t < 0 ∧ b < slope f 0 t := by
      filter_upwards [nhdsWithin_le_nhds hS, self_mem_nhdsWithin,
        (tendsto_order.mp hLeft).1 b hb] with t ht htneg htbound
      exact ⟨ht, htneg, htbound⟩
    obtain ⟨t, ht, htneg, htbound⟩ := hNear.exists
    filter_upwards [hMem t ht, hMem 0 hZero, (tendsto_order.mp (hSecant t ht)).1 b htbound]
      with i hit hi0 hbi
    refine hbi.trans_le ?_
    rw [slope_comm]
    exact (hConv i).slope_le_of_hasDerivAt hit hi0 htneg (hfSeq i)
  · intro b hb
    have hNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ S ∧ 0 < t ∧ slope f 0 t < b := by
      filter_upwards [nhdsWithin_le_nhds hS, self_mem_nhdsWithin,
        (tendsto_order.mp hRight).2 b hb] with t ht htpos htbound
      exact ⟨ht, htpos, htbound⟩
    obtain ⟨t, ht, htpos, htbound⟩ := hNear.exists
    filter_upwards [hMem t ht, hMem 0 hZero, (tendsto_order.mp (hSecant t ht)).2 b htbound]
      with i hit hi0 hib
    exact ((hConv i).le_slope_of_hasDerivAt hi0 hit htpos (hfSeq i)).trans_lt hib

private theorem hasDerivAt_packedRealKernel_line
    {m n : ℕ} {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hK : DifferentiableAt ℝ (packedRealKernel K) (Fin.append u v))
    (a : Fin m → ℝ) (b : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => K (t • a + u) (t • b + v))
      (fderiv ℝ (packedRealKernel K) (Fin.append u v) (Fin.append a b)) 0 := by
  have hLine : HasDerivAt (fun t : ℝ => t • Fin.append a b + Fin.append u v)
      (Fin.append a b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Fin.append a b)).add_const (Fin.append u v)
  have hDeriv := hK.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hLine (by simp)
  have hComp : packedRealKernel K ∘ (fun t : ℝ => t • Fin.append a b + Fin.append u v) =
      (fun t : ℝ => K (t • a + u) (t • b + v)) := by
    funext t
    simp only [Function.comp_def, packedRealKernel, Pi.add_apply, Pi.smul_apply,
      Fin.append_left, Fin.append_right]
    rfl
  rw [hComp] at hDeriv
  exact hDeriv

private theorem coe_lineMap_add
    {E : Type*} [AddCommGroup E] [Module ℝ E] (x a : E) :
    (AffineMap.lineMap x (a + x) : ℝ → E) = fun t => t • a + x := by
  funext t
  simp [AffineMap.lineMap_apply_module']

private theorem tendsto_packedRealGradientAt_along_of_differentiableAt
    {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {KSeq : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hC_open : IsOpen C) (hD_open : IsOpen D)
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hKSeq : ∀ i, IsRealConcaveConvexOn C D (KSeq i))
    (hpointwise :
      ∀ u ∈ C, ∀ v ∈ D,
        Filter.Tendsto (fun i : ℕ => KSeq i u v) Filter.atTop (nhds (K u v)))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : u ∈ C) (hv : v ∈ D)
    (uSeq : ℕ → Fin m → ℝ) (vSeq : ℕ → Fin n → ℝ)
    (huSeq : ∀ i : ℕ, uSeq i ∈ C) (hvSeq : ∀ i : ℕ, vSeq i ∈ D)
    (huSeq_tendsto : Filter.Tendsto uSeq Filter.atTop (nhds u))
    (hvSeq_tendsto : Filter.Tendsto vSeq Filter.atTop (nhds v))
    (hK_diff : DifferentiableAt ℝ (packedRealKernel K) (Fin.append u v))
    (hKSeq_diff : ∀ i, DifferentiableAt ℝ (packedRealKernel (KSeq i))
      (Fin.append (uSeq i) (vSeq i))) :
    Filter.Tendsto
      (fun i : ℕ => packedRealGradientAt (KSeq i) (uSeq i) (vSeq i))
      Filter.atTop
      (nhds (packedRealGradientAt K u v)) := by
  classical
  have hValues (a : Fin m → ℝ) (b : Fin n → ℝ) (t : ℝ)
      (ht : (t • a + u, t • b + v) ∈ C ×ˢ D) :
      Tendsto (fun i => KSeq i (t • a + uSeq i) (t • b + vSeq i)) atTop
        (𝓝 (K (t • a + u) (t • b + v))) :=
    tendsto_kernel_along_of_eventually_mem hC_open hD_open hC_conv hD_conv hKSeq hpointwise ht
      ((tendsto_const_nhds.add huSeq_tendsto).prodMk_nhds
        (tendsto_const_nhds.add hvSeq_tendsto))
  refine ((tendsto_pi_nhds.mpr ?_).prodMk_nhds (tendsto_pi_nhds.mpr ?_))
  · intro j
    let a : Fin m → ℝ := Pi.single j 1
    have hBasis : Fin.append a (0 : Fin n → ℝ) = Pi.single (Fin.castAdd n j) 1 := by
      ext k
      cases k using Fin.addCases with
      | left k => simp [a, Pi.single_apply]
      | right k =>
        have hne : Fin.natAdd m k ≠ Fin.castAdd n j := by
          intro h
          have : m + k.val = j.val := congrArg Fin.val h
          omega
        simp [hne]
    have hDeriv {L : (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {x y}
        (h : DifferentiableAt ℝ (packedRealKernel L) (Fin.append x y)) :
        HasDerivAt (fun t : ℝ => -(L (t • a + x) y)) (-(packedRealGradientAt L x y).1 j) 0 := by
      have hNeg := (hasDerivAt_packedRealKernel_line h a 0).neg
      change HasDerivAt (fun t : ℝ => -(L (t • a + x) (t • (0 : Fin n → ℝ) + y))) _ _ at hNeg
      simpa only [smul_zero, zero_add, hBasis, packedRealGradientAt] using hNeg
    have hT := tendsto_derivative_of_convexOn
      (S := (fun t : ℝ => t • a + u) ⁻¹' C)
      (SSeq := fun i => (fun t : ℝ => t • a + uSeq i) ⁻¹' C)
      ((hC_open.preimage (continuous_id.smul continuous_const |>.add continuous_const)).mem_nhds
        (show (0 : ℝ) • a + u ∈ C by simpa using hu))
      (fun i => by
        simpa only [coe_lineMap_add, Function.comp_def, Pi.neg_apply] using (((hKSeq i).1 _ (hvSeq i)).neg.comp_affineMap
          (g := AffineMap.lineMap (uSeq i) (a + uSeq i))))
      (fun t ht => (tendsto_const_nhds.add huSeq_tendsto).eventually (hC_open.mem_nhds ht))
      (hDeriv hK_diff) (fun i => hDeriv (hKSeq_diff i))
      (fun t ht => by simpa using (hValues a 0 t ⟨ht, by simpa using hv⟩).neg)
    change Tendsto (fun i => (packedRealGradientAt (KSeq i) (uSeq i) (vSeq i)).1 j)
      atTop (𝓝 ((packedRealGradientAt K u v).1 j))
    simpa only [neg_neg] using hT.neg
  · intro j
    let b : Fin n → ℝ := Pi.single j 1
    have hBasis : Fin.append (0 : Fin m → ℝ) b = Pi.single (Fin.natAdd m j) 1 := by
      ext k
      cases k using Fin.addCases with
      | left k =>
        have hne : Fin.castAdd n k ≠ Fin.natAdd m j := by
          intro h
          have : k.val = m + j.val := congrArg Fin.val h
          omega
        simp [hne]
      | right k => simp [b, Pi.single_apply, Fin.natAdd_inj]
    have hDeriv {L : (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {x y}
        (h : DifferentiableAt ℝ (packedRealKernel L) (Fin.append x y)) :
        HasDerivAt (fun t : ℝ => L x (t • b + y)) ((packedRealGradientAt L x y).2 j) 0 := by
      simpa [hBasis, packedRealGradientAt] using hasDerivAt_packedRealKernel_line h 0 b
    exact tendsto_derivative_of_convexOn
      (S := (fun t : ℝ => t • b + v) ⁻¹' D)
      (SSeq := fun i => (fun t : ℝ => t • b + vSeq i) ⁻¹' D)
      ((hD_open.preimage (continuous_id.smul continuous_const |>.add continuous_const)).mem_nhds
        (show (0 : ℝ) • b + v ∈ D by simpa using hv))
      (fun i => by
        simpa only [coe_lineMap_add, Function.comp_def, Pi.neg_apply] using (((hKSeq i).2 _ (huSeq i)).comp_affineMap
          (g := AffineMap.lineMap (vSeq i) (b + vSeq i))))
      (fun t ht => (tendsto_const_nhds.add hvSeq_tendsto).eventually (hD_open.mem_nhds ht))
      (hDeriv hK_diff) (fun i => hDeriv (hKSeq_diff i))
      (fun t ht => by simpa using hValues 0 b t ⟨by simpa using hu, ht⟩)

/-- The split Fréchet gradient of a real concave-convex kernel on an open convex rectangle
is continuous on the subtype where the packed kernel is differentiable. -/
theorem continuous_packedRealGradientAt_on_differentiabilityLocus
    {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hC_open : IsOpen C) (hD_open : IsOpen D)
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hK : IsRealConcaveConvexOn C D K) :
    let E : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
      {p | p ∈ C ×ˢ D ∧ DifferentiableAt ℝ (packedRealKernel K) (Fin.append p.1 p.2)}
    Continuous (fun p : {p // p ∈ E} => packedRealGradientAt K p.1.1 p.1.2) := by
  intro E
  rw [continuous_iff_seqContinuous]
  intro pSeq p hp
  have hTrack := (continuous_subtype_val.tendsto p).comp hp
  exact tendsto_packedRealGradientAt_along_of_differentiableAt (KSeq := fun _ => K)
    hC_open hD_open hC_conv hD_conv (fun _ => hK) (fun _ _ _ _ => tendsto_const_nhds)
    p.2.1.1 p.2.1.2 (fun i => (pSeq i).1.1) (fun i => (pSeq i).1.2)
    (fun i => (pSeq i).2.1.1) (fun i => (pSeq i).2.1.2)
    ((continuous_fst.tendsto p.1).comp hTrack)
    ((continuous_snd.tendsto p.1).comp hTrack) p.2.2 (fun i => (pSeq i).2.2)

/-- The split gradient of a real concave-convex kernel differentiable throughout an open
convex rectangle is continuous on the rectangle. -/
private theorem continuousOn_packedRealGradientAt
    {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hC_open : IsOpen C) (hD_open : IsOpen D)
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hK : IsRealConcaveConvexOn C D K)
    (hK_diff :
      ∀ u ∈ C, ∀ v ∈ D,
        DifferentiableAt ℝ (packedRealKernel K) (Fin.append u v)) :
    ContinuousOn
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) => packedRealGradientAt K p.1 p.2)
      (C ×ˢ D) := by
  let E : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
    {p | p ∈ C ×ˢ D ∧ DifferentiableAt ℝ (packedRealKernel K) (Fin.append p.1 p.2)}
  have hCont : Continuous (fun p : {p // p ∈ E} => packedRealGradientAt K p.1.1 p.1.2) :=
    continuous_packedRealGradientAt_on_differentiabilityLocus hC_open hD_open hC_conv hD_conv hK
  rw [continuousOn_iff_continuous_domRestrict]
  let liftToE : {p // p ∈ C ×ˢ D} → {p // p ∈ E} := fun q =>
    ⟨q.1, q.2, hK_diff q.1.1 q.2.1 q.1.2 q.2.2⟩
  have hLiftToE : Continuous liftToE := by
    -- The domain inclusion into `E` is continuous because it only adds the differentiability proof.
    exact
      Continuous.subtype_mk continuous_subtype_val
        (fun q => ⟨q.2, hK_diff q.1.1 q.2.1 q.1.2 q.2.2⟩)
  -- Compose the `E`-continuity from Theorem 35.9 with the inclusion `C × D ↪ E`.
  exact hCont.comp hLiftToE

/-- Pointwise convergence of differentiable concave-convex kernels on an open convex rectangle
implies convergence of their split gradients along convergent tracks inside the rectangle. -/
theorem tendsto_packedRealGradientAt_along
    {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {KSeq : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hC_open : IsOpen C) (hD_open : IsOpen D)
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hK : IsRealConcaveConvexOn C D K)
    (hK_diff :
      ∀ u ∈ C, ∀ v ∈ D,
        DifferentiableAt ℝ (packedRealKernel K) (Fin.append u v))
    (hKSeq : ∀ i, IsRealConcaveConvexOn C D (KSeq i))
    (hKSeq_diff :
      ∀ i, ∀ u ∈ C, ∀ v ∈ D,
        DifferentiableAt ℝ (packedRealKernel (KSeq i)) (Fin.append u v))
    (hpointwise :
      ∀ u ∈ C, ∀ v ∈ D,
        Filter.Tendsto (fun i : ℕ => KSeq i u v) Filter.atTop (nhds (K u v)))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : u ∈ C) (hv : v ∈ D)
    (uSeq : ℕ → Fin m → ℝ) (vSeq : ℕ → Fin n → ℝ)
    (huSeq : ∀ i : ℕ, uSeq i ∈ C) (hvSeq : ∀ i : ℕ, vSeq i ∈ D)
    (huSeq_tendsto : Filter.Tendsto uSeq Filter.atTop (nhds u))
    (hvSeq_tendsto : Filter.Tendsto vSeq Filter.atTop (nhds v)) :
    Filter.Tendsto
      (fun i : ℕ => packedRealGradientAt (KSeq i) (uSeq i) (vSeq i))
      Filter.atTop
      (nhds (packedRealGradientAt K u v)) := by
  exact tendsto_packedRealGradientAt_along_of_differentiableAt
    hC_open hD_open hC_conv hD_conv hKSeq hpointwise hu hv uSeq vSeq
    huSeq hvSeq huSeq_tendsto hvSeq_tendsto (hK_diff u hu v hv)
    (fun i => hKSeq_diff i (uSeq i) (huSeq i) (vSeq i) (hvSeq i))

/-- Pointwise convergence of differentiable concave-convex kernels on an open convex rectangle
implies convergence of their split gradients at each point of the rectangle. -/
private theorem pointwise_tendsto_packedRealGradientAt
    {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {KSeq : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hC_open : IsOpen C) (hD_open : IsOpen D)
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hK : IsRealConcaveConvexOn C D K)
    (hK_diff :
      ∀ u ∈ C, ∀ v ∈ D,
        DifferentiableAt ℝ (packedRealKernel K) (Fin.append u v))
    (hKSeq : ∀ i, IsRealConcaveConvexOn C D (KSeq i))
    (hKSeq_diff :
      ∀ i, ∀ u ∈ C, ∀ v ∈ D,
        DifferentiableAt ℝ (packedRealKernel (KSeq i)) (Fin.append u v))
    (hpointwise :
      ∀ u ∈ C, ∀ v ∈ D,
        Filter.Tendsto (fun i : ℕ => KSeq i u v) Filter.atTop (nhds (K u v)))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : u ∈ C) (hv : v ∈ D) :
    Filter.Tendsto
      (fun i : ℕ => packedRealGradientAt (KSeq i) u v)
      Filter.atTop
      (nhds (packedRealGradientAt K u v)) := by
  -- Freeze the moving-point lemma to the constant tracks `uSeq i = u` and `vSeq i = v`.
  simpa using
    tendsto_packedRealGradientAt_along
      (C := C) (D := D) (K := K) (KSeq := KSeq)
      hC_open hD_open hC_conv hD_conv hK hK_diff hKSeq hKSeq_diff hpointwise
      hu hv (fun _ : ℕ => u) (fun _ : ℕ => v) (fun _ => hu) (fun _ => hv)
      tendsto_const_nhds tendsto_const_nhds

/-- For differentiable real concave-convex kernels on an open convex rectangle, pointwise
convergence to a differentiable concave-convex kernel implies pointwise convergence of split
gradients throughout the rectangle and uniform convergence on each closed bounded subset. -/
theorem tendsto_packedRealGradientAt_and_uniformlyOn
    {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {KSeq : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hC_open : IsOpen C) (hD_open : IsOpen D)
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hK : IsRealConcaveConvexOn C D K)
    (hK_diff :
      ∀ u ∈ C, ∀ v ∈ D,
        DifferentiableAt ℝ (packedRealKernel K) (Fin.append u v))
    (hKSeq : ∀ i, IsRealConcaveConvexOn C D (KSeq i))
    (hKSeq_diff :
      ∀ i, ∀ u ∈ C, ∀ v ∈ D,
        DifferentiableAt ℝ (packedRealKernel (KSeq i)) (Fin.append u v))
    (hpointwise :
      ∀ u ∈ C, ∀ v ∈ D,
        Filter.Tendsto (fun i : ℕ => KSeq i u v) Filter.atTop (nhds (K u v))) :
    (∀ u ∈ C, ∀ v ∈ D,
      Filter.Tendsto
        (fun i : ℕ => packedRealGradientAt (KSeq i) u v)
        Filter.atTop
        (nhds (packedRealGradientAt K u v))) ∧
    ∀ S : Set ((Fin m → ℝ) × (Fin n → ℝ)),
      S ⊆ C ×ˢ D → IsClosed S → Bornology.IsBounded S →
        TendstoUniformlyOn
          (fun i p => packedRealGradientAt (KSeq i) p.1 p.2)
          (fun p => packedRealGradientAt K p.1 p.2)
          Filter.atTop S := by
  classical
  constructor
  · intro u hu v hv
    -- The pointwise convergence is the constant-sequence case of the moving-point asymptotic theorem.
    exact
      pointwise_tendsto_packedRealGradientAt
        (C := C) (D := D) (K := K) (KSeq := KSeq)
        hC_open hD_open hC_conv hD_conv hK hK_diff hKSeq hKSeq_diff hpointwise hu hv
  · intro S hSsub hSclosed hSbdd
    let G : ((Fin m → ℝ) × (Fin n → ℝ)) → ((Fin m → ℝ) × (Fin n → ℝ)) :=
      fun p => packedRealGradientAt K p.1 p.2
    let GSeq : ℕ → ((Fin m → ℝ) × (Fin n → ℝ)) → ((Fin m → ℝ) × (Fin n → ℝ)) :=
      fun i p => packedRealGradientAt (KSeq i) p.1 p.2
    have hGcont : ContinuousOn G (C ×ˢ D) := by
      -- The limit gradient map is continuous on the whole open rectangle.
      simpa [G] using
        continuousOn_packedRealGradientAt
          (C := C) (D := D) (K := K) hC_open hD_open hC_conv hD_conv hK hK_diff
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    by_contra hUniform
    have hfreq :
        ∃ᶠ i : ℕ in Filter.atTop,
          ∃ p ∈ S, ε ≤ dist (G p) (GSeq i p) := by
      simpa [G, GSeq, Filter.Frequently, not_forall, not_lt, dist_comm] using hUniform
    rcases Filter.extraction_of_frequently_atTop hfreq with ⟨φ, hφmono, hφbad⟩
    choose p hpS hpbad using hφbad
    have hScomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hSclosed hSbdd
    rcases hScomp.tendsto_subseq (x := p) hpS with ⟨z, hzS, ψ, hψmono, hψtend⟩
    let θ : ℕ → ℕ := φ ∘ ψ
    have hθmono : StrictMono θ := hφmono.comp hψmono
    have hθtend : Filter.Tendsto θ Filter.atTop Filter.atTop := hθmono.tendsto_atTop
    have hpSubseq_tendsto :
        Filter.Tendsto (fun k : ℕ => p (ψ k)) Filter.atTop (nhds z) := by
      exact hψtend
    have huSubseq :
        ∀ k : ℕ, (fun k : ℕ => (p (ψ k)).1) k ∈ C := by
      intro k
      exact (hSsub (hpS (ψ k))).1
    have hvSubseq :
        ∀ k : ℕ, (fun k : ℕ => (p (ψ k)).2) k ∈ D := by
      intro k
      exact (hSsub (hpS (ψ k))).2
    have huSubseq_tendsto :
        Filter.Tendsto (fun k : ℕ => (p (ψ k)).1) Filter.atTop (nhds z.1) := by
      exact (continuous_fst.tendsto z).comp hpSubseq_tendsto
    have hvSubseq_tendsto :
        Filter.Tendsto (fun k : ℕ => (p (ψ k)).2) Filter.atTop (nhds z.2) := by
      exact (continuous_snd.tendsto z).comp hpSubseq_tendsto
    have hpointwiseSub :
        ∀ u ∈ C, ∀ v ∈ D,
          Filter.Tendsto (fun k : ℕ => KSeq (θ k) u v) Filter.atTop (nhds (K u v)) := by
      intro u hu v hv
      exact (hpointwise u hu v hv).comp hθtend
    have hMovingGrad :
        Filter.Tendsto
          (fun k : ℕ => GSeq (θ k) (p (ψ k)))
          Filter.atTop
          (nhds (G z)) := by
      -- Apply the moving-point gradient convergence lemma to the extracted bad subsequence.
      simpa [G, GSeq, θ] using
        tendsto_packedRealGradientAt_along
          (C := C) (D := D) (K := K) (KSeq := fun k => KSeq (θ k))
          hC_open hD_open hC_conv hD_conv hK hK_diff
          (fun k => hKSeq (θ k))
          (fun k u hu v hv => hKSeq_diff (θ k) u hu v hv)
          hpointwiseSub
          (hSsub hzS).1 (hSsub hzS).2
          (fun k : ℕ => (p (ψ k)).1) (fun k : ℕ => (p (ψ k)).2)
          huSubseq hvSubseq huSubseq_tendsto hvSubseq_tendsto
    have hpWithin :
        Filter.Tendsto (fun k : ℕ => p (ψ k)) Filter.atTop (nhdsWithin z (C ×ˢ D)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        (fun k : ℕ => p (ψ k)) hpSubseq_tendsto
        (Filter.Eventually.of_forall fun k => hSsub (hpS (ψ k)))
    have hLimitGrad :
        Filter.Tendsto (fun k : ℕ => G (p (ψ k))) Filter.atTop (nhds (G z)) := by
      -- Continuity of the limit gradient turns convergence of the base points into convergence of
      -- the corresponding limit gradients.
      exact (hGcont z (hSsub hzS)).tendsto.comp hpWithin
    have hdist_tend :
        Filter.Tendsto
          (fun k : ℕ => dist (GSeq (θ k) (p (ψ k))) (G (p (ψ k))))
          Filter.atTop
          (nhds 0) := by
      simpa [dist_self] using hMovingGrad.dist hLimitGrad
    have hEventuallySmall :
        ∀ᶠ k : ℕ in Filter.atTop, dist (GSeq (θ k) (p (ψ k))) (G (p (ψ k))) < ε := by
      have hDistToZero :
          ∀ᶠ k : ℕ in Filter.atTop,
            dist (dist (GSeq (θ k) (p (ψ k))) (G (p (ψ k)))) 0 < ε := by
        exact (Metric.tendsto_nhds.1 hdist_tend) ε hε
      filter_upwards [hDistToZero] with k hk
      simpa [Real.dist_eq, abs_of_nonneg (dist_nonneg)] using hk
    have hEventuallyLarge :
        ∀ᶠ k : ℕ in Filter.atTop,
          ε ≤ dist (GSeq (θ k) (p (ψ k))) (G (p (ψ k))) := by
      refine Filter.Eventually.of_forall ?_
      intro k
      simpa [G, GSeq, θ, dist_comm] using hpbad (ψ k)
    have hContr : ∀ᶠ k : ℕ in Filter.atTop, False := by
      filter_upwards [hEventuallyLarge, hEventuallySmall] with k hkLarge hkSmall
      exact (not_lt_of_ge hkLarge) hkSmall
    rcases Filter.eventually_atTop.1 hContr with ⟨N, hN⟩
    exact hN N le_rfl

/-- For differentiable concave-convex kernels on a nonempty open convex rectangle, convergence
to a prescribed differentiable concave-convex kernel on a dense product gives kernel convergence
throughout the rectangle. The split gradients converge pointwise there and uniformly on each
closed bounded subset. -/
theorem tendsto_packedRealGradientAt_of_tendstoOn_denseProduct
    {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {KSeq : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hNonempty : (C ×ˢ D).Nonempty)
    (hC_open : IsOpen C) (hD_open : IsOpen D)
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hK : IsRealConcaveConvexOn C D K)
    (hK_diff :
      ∀ u ∈ C, ∀ v ∈ D,
        DifferentiableAt ℝ (packedRealKernel K) (Fin.append u v))
    (hKSeq : ∀ i, IsRealConcaveConvexOn C D (KSeq i))
    (hKSeq_diff :
      ∀ i, ∀ u ∈ C, ∀ v ∈ D,
        DifferentiableAt ℝ (packedRealKernel (KSeq i)) (Fin.append u v))
    (hDense :
      ∃ C' : Set (Fin m → ℝ),
        ∃ D' : Set (Fin n → ℝ),
          C' ⊆ C ∧
          D' ⊆ D ∧
          C ⊆ closure C' ∧
          D ⊆ closure D' ∧
          ∀ u ∈ C', ∀ v ∈ D',
            Filter.Tendsto (fun i : ℕ => KSeq i u v) Filter.atTop (nhds (K u v))) :
    (∀ u ∈ C, ∀ v ∈ D,
      Filter.Tendsto (fun i : ℕ => KSeq i u v) Filter.atTop (nhds (K u v))) ∧
    (∀ u ∈ C, ∀ v ∈ D,
      Filter.Tendsto
        (fun i : ℕ => packedRealGradientAt (KSeq i) u v)
        Filter.atTop
        (nhds (packedRealGradientAt K u v))) ∧
    ∀ S : Set ((Fin m → ℝ) × (Fin n → ℝ)),
      S ⊆ C ×ˢ D → IsClosed S → Bornology.IsBounded S →
        TendstoUniformlyOn
          (fun i p => packedRealGradientAt (KSeq i) p.1 p.2)
          (fun p => packedRealGradientAt K p.1 p.2)
          Filter.atTop S := by
  -- First upgrade convergence from the dense witness product to all of `C × D`.
  have hPointwise :
      ∀ u ∈ C, ∀ v ∈ D,
        Filter.Tendsto (fun i : ℕ => KSeq i u v) Filter.atTop (nhds (K u v)) :=
    pointwiseTendstoOn_of_tendstoOn_denseProduct
      (C := C) (D := D) (K := K) (KSeq := KSeq)
      hC_open hD_open hC_conv hD_conv hK hKSeq hDense
  -- Apply gradient stability with pointwise convergence on the full rectangle.
  rcases
      tendsto_packedRealGradientAt_and_uniformlyOn
        (C := C) (D := D) (K := K) (KSeq := KSeq)
        hC_open hD_open hC_conv hD_conv hK hK_diff hKSeq hKSeq_diff hPointwise with
    ⟨hGradientPointwise, hGradientUniform⟩
  exact ⟨hPointwise, hGradientPointwise, hGradientUniform⟩

end Bifunction
