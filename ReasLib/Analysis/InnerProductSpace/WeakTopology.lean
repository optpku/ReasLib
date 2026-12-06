/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, fixed-point-iterations-in-lean, Yantao Li
-/

module

public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Data.List.TFAE
import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Defs.Sequences
public import Mathlib.Topology.Metrizable.Basic
import ReasLib.Analysis.InnerProductSpace.Orthonormal
import ReasLib.Analysis.InnerProductSpace.WeakConvergence
public import ReasLib.Topology.Algebra.Module.WeakSpace

/-!
# Weak topology and compactness in Hilbert spaces

Continuity into a weak Hilbert space can be tested by inner products with
fixed vectors. For real Hilbert spaces, metrizability of the full weak
topology is equivalent to finite dimensionality, norm compactness of the
closed unit ball, and equality of the weak and norm topologies. In infinite
dimension an orthonormal sequence exhibits the failure of weak sequential
closedness of the unit sphere.

The Riesz map identifies the weak space with its weak dual and transfers
compactness to the closed unit ball. The weak topology on this ball is
metrizable exactly when the Hilbert space is norm separable. A subset is
weakly compact exactly when it is weakly closed and norm bounded.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapter 2.
-/

public section

open scoped InnerProductSpace

universe u v w

namespace WeakSpace

/-- For a fixed vector `y` in a real or complex Hilbert space, the scalar map
`x ↦ ⟪x, y⟫` is continuous in the weak topology. -/
-- Conjugation turns evaluation of the Fréchet–Riesz functional for y into
-- the inner product with y in the second argument.
private lemma continuous_inner_right
    {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (y : E) :
    Continuous fun x : WeakSpace 𝕜 E ↦ inner 𝕜 ((toWeakSpace 𝕜 E).symm x) y := by
  have hEval :
      Continuous fun x : WeakSpace 𝕜 E ↦
        InnerProductSpace.toDual 𝕜 E y ((toWeakSpace 𝕜 E).symm x) := by
    change Continuous fun x : WeakBilin ((topDualPairing 𝕜 E).flip) ↦
      InnerProductSpace.toDual 𝕜 E y (show E from x)
    simpa only [LinearMap.flip_apply, topDualPairing_apply] using
      WeakBilin.eval_continuous ((topDualPairing 𝕜 E).flip) (InnerProductSpace.toDual 𝕜 E y)
  have hconj :
      Continuous fun x : WeakSpace 𝕜 E ↦
        starRingEnd 𝕜 (InnerProductSpace.toDual 𝕜 E y ((toWeakSpace 𝕜 E).symm x)) :=
    RCLike.continuous_conj.comp hEval
  simpa only [InnerProductSpace.toDual_apply_apply, inner_conj_symm] using hconj

/-- A map from a topological space into a real or complex Hilbert space with its weak
topology is continuous if and only if taking the inner product of its value with each
fixed vector in the second argument gives a continuous scalar map. -/
-- Fréchet–Riesz represents every continuous linear functional as the conjugate
-- of an inner product with a fixed second argument.
theorem continuous_iff_forall_inner_right
    {𝕜 : Type u} {E : Type v} {α : Type w} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [TopologicalSpace α] {f : α → WeakSpace 𝕜 E} :
    Continuous f ↔
      ∀ y : E, Continuous fun a ↦ inner 𝕜 ((toWeakSpace 𝕜 E).symm (f a)) y := by
  constructor
  · intro hf y
    exact (continuous_inner_right y).comp hf
  · intro h
    rw [continuous_iff_forall_dual_apply]
    intro l
    let y : E := (InnerProductSpace.toDual 𝕜 E).symm (WeakDual.toStrongDual l)
    have hy :
        Continuous fun a ↦ inner 𝕜 ((toWeakSpace 𝕜 E).symm (f a)) y :=
      h y
    have hconj :
        Continuous fun a ↦ starRingEnd 𝕜 (inner 𝕜 ((toWeakSpace 𝕜 E).symm (f a)) y) :=
      RCLike.continuous_conj.comp hy
    simpa only [y, WeakDual.toStrongDual_apply, InnerProductSpace.toDual_symm_apply,
      inner_conj_symm] using hconj


section

open Filter TopologicalSpace

/-- On a finite-dimensional real Hilbert space, the canonical map from the weak topology
to the norm topology is continuous. -/
-- The continuous basis functionals give weakly continuous coordinates, and the inverse
-- coordinate map reconstructs vectors continuously in the norm topology.
private lemma weak_symm_continuous_of_finiteDimensional
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [hfd : FiniteDimensional ℝ H] :
    Continuous ((toWeakSpace ℝ H).symm : WeakSpace ℝ H → H) := by
  let b := Module.Basis.ofVectorSpace ℝ H
  -- Each basis coordinate is a continuous linear functional, hence weakly continuous.
  have hcoords : Continuous fun x : WeakSpace ℝ H ↦ b.equivFun ((toWeakSpace ℝ H).symm x) := by
    rw [continuous_pi_iff]
    intro i
    let l : StrongDual ℝ H :=
      ⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩
    change Continuous fun x : WeakBilin ((topDualPairing ℝ H).flip) ↦ l (show H from x)
    simpa only [LinearMap.flip_apply, topDualPairing_apply] using
      (WeakBilin.eval_continuous ((topDualPairing ℝ H).flip) l)
  -- The inverse coordinate map on the finite product is continuous.
  have hsymm : Continuous b.equivFun.symm := b.equivFunL.symm.continuous
  -- Composing the weakly continuous coordinate map with the inverse basis map recovers the
  -- identity from `WeakSpace ℝ H` to `H`.
  have hcomp :
      (fun x : WeakSpace ℝ H ↦ b.equivFun.symm (b.equivFun ((toWeakSpace ℝ H).symm x))) =
        ((toWeakSpace ℝ H).symm : WeakSpace ℝ H → H) := by
    funext x
    exact b.equivFun.symm_apply_apply _
  rw [← hcomp]
  exact hsymm.comp hcoords

/-- The weak topology of a real Hilbert space is metrizable if the canonical map to the
norm topology is continuous, making the canonical equivalence a homeomorphism. -/
private lemma metrizable_of_weak_symm_continuous
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (h : Continuous ((toWeakSpace ℝ H).symm : WeakSpace ℝ H → H)) :
    MetrizableSpace (WeakSpace ℝ H) := by
  let e : WeakSpace ℝ H ≃ₜ H :=
    { toEquiv := (toWeakSpace ℝ H).symm.toEquiv
      continuous_toFun := h
      continuous_invFun := (toWeakSpaceCLM ℝ H).continuous }
  exact e.isEmbedding.metrizableSpace

/-- A continuous functional lies in the span of a finite family if and only if its underlying
linear map lies in the algebraic span of the corresponding linear maps. -/
private lemma strongDual_span_map_toLinearMap
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (s : Finset (StrongDual ℝ H)) (φ : StrongDual ℝ H) :
    φ.toLinearMap ∈ Submodule.span ℝ
        (Set.range fun i : ↥(s : Set (StrongDual ℝ H)) ↦
          (i : StrongDual ℝ H).toLinearMap) ↔
      φ ∈ Submodule.span ℝ (s : Set (StrongDual ℝ H)) := by
  -- Reindex the span generated by the subtype family as the image of the finite set under the
  -- coercion `StrongDual → LinearMap`.
  have hrange :
      Set.range (fun i : ↥(s : Set (StrongDual ℝ H)) ↦ (i : StrongDual ℝ H).toLinearMap) =
        (((↑) : StrongDual ℝ H → H →ₗ[ℝ] ℝ) '' (s : Set (StrongDual ℝ H))) := by
    ext ψ
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [hrange]
  exact Submodule.apply_mem_span_image_iff_mem_span
    (f := (ContinuousLinearMap.coeLM ℝ : StrongDual ℝ H →ₗ[ℝ] H →ₗ[ℝ] ℝ))
    (x := φ) ContinuousLinearMap.coe_injective

/-- If a basic weak neighborhood defined by finitely many continuous functionals is mapped into
the open unit ball by a continuous functional, that functional lies in their span. -/
private lemma finite_span_of_weak_basic_neighborhood_control
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (s : Finset (StrongDual ℝ H)) (ε : ℝ) (hε : 0 < ε) (φ : StrongDual ℝ H)
    (hU : ((s.sup ((topDualPairing ℝ H).flip.toSeminormFamily)).ball 0 ε) ⊆
      φ ⁻¹' Metric.ball (0 : ℝ) 1) :
    φ ∈ Submodule.span ℝ (s : Set (StrongDual ℝ H)) := by
  apply (strongDual_span_map_toLinearMap s φ).mp
  apply mem_span_of_iInf_ker_le_ker
  intro x hx
  change φ x = 0
  by_contra hxφ
  -- Every scalar multiple of a vector in the common kernel lies in the neighborhood.
  have hmem : (φ x)⁻¹ • x ∈ (s.sup ((topDualPairing ℝ H).flip.toSeminormFamily)).ball 0 ε := by
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hε fun ψ hψ ↦ ?_
    have hxψ : ψ x = 0 :=
      (Submodule.mem_iInf _).mp hx ⟨ψ, hψ⟩
    change ‖ψ ((φ x)⁻¹ • x)‖ < ε
    simpa only [map_smul, hxψ, smul_zero, norm_zero] using hε
  have hball := hU hmem
  change φ ((φ x)⁻¹ • x) ∈ Metric.ball (0 : ℝ) 1 at hball
  simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hxφ, Metric.mem_ball] at hball

/-- The finite spans associated with an antitone sequence of basic weak neighborhoods forming
a basis at zero cover the strong dual. -/
-- Weak continuity puts each functional's preimage of the unit ball among the neighborhoods
-- of zero, so a basis neighborhood places the functional in its finite span.
private lemma strongDual_covered_by_countable_basis_spans
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (s : ℕ → Finset (StrongDual ℝ H)) (ε : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n)
    (hbasis : (nhds (0 : WeakSpace ℝ H)).HasAntitoneBasis
      fun n ↦ ((s n).sup ((topDualPairing ℝ H).flip.toSeminormFamily)).ball 0 (ε n)) :
    ⋃ n, (Submodule.span ℝ (s n : Set (StrongDual ℝ H)) : Set (StrongDual ℝ H)) = Set.univ := by
  ext φ
  constructor
  · intro _
    simp
  · -- Weak continuity of the evaluation map lets us trap `φ` inside one basic neighborhood.
    intro _
    have hcont : Continuous fun x : WeakSpace ℝ H ↦ φ x := by
      change Continuous fun x : WeakBilin ((topDualPairing ℝ H).flip) ↦ φ (show H from x)
      simpa only [LinearMap.flip_apply, topDualPairing_apply] using
        (WeakBilin.eval_continuous ((topDualPairing ℝ H).flip) φ)
    have hpre : φ ⁻¹' Metric.ball (0 : ℝ) 1 ∈ nhds (0 : WeakSpace ℝ H) := by
      have hball : Metric.ball (0 : ℝ) 1 ∈ nhds (φ (0 : H)) := by
        simpa only [map_zero] using Metric.ball_mem_nhds (0 : ℝ) zero_lt_one
      exact hcont.continuousAt.preimage_mem_nhds hball
    rcases hbasis.mem_iff.mp hpre with ⟨n, hn⟩
    have hφ :
        φ ∈ (Submodule.span ℝ (s n : Set (StrongDual ℝ H)) : Set (StrongDual ℝ H)) :=
      finite_span_of_weak_basic_neighborhood_control (s n) (ε n) (hε n) φ hn
    exact Set.mem_iUnion.mpr
      ⟨n, (show φ ∈ (Submodule.span ℝ (s n : Set (StrongDual ℝ H)) : Set (StrongDual ℝ H))
        from hφ)⟩

/-- A complete real inner product space is finite-dimensional if its full weak topology
is metrizable. -/
theorem finiteDimensional_of_metrizableSpace
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hmetr : MetrizableSpace (WeakSpace ℝ H)) :
    FiniteDimensional ℝ H := by
  have hfirst := @PseudoMetrizableSpace.firstCountableTopology (WeakSpace ℝ H) _
    hmetr.toPseudoMetrizableSpace
  have hcount := @FirstCountableTopology.nhds_generated_countable (WeakSpace ℝ H) _ hfirst 0
  have hbasis := (LinearMap.weakBilin_withSeminorms ((topDualPairing ℝ H).flip)).hasBasis_zero_ball
  obtain ⟨u, hu_pos, hu_basis⟩ := hbasis.exists_antitone_subbasis (h := hcount)
  let s : ℕ → Finset (StrongDual ℝ H) := fun n ↦ (u n).1
  let ε : ℕ → ℝ := fun n ↦ (u n).2
  have hcover := strongDual_covered_by_countable_basis_spans s ε hu_pos hu_basis
  have hclosed (n : ℕ) :
      IsClosed (Submodule.span ℝ (s n : Set (StrongDual ℝ H)) : Set (StrongDual ℝ H)) :=
    @Submodule.closed_of_finiteDimensional ℝ (StrongDual ℝ H) _ _ _ _ _ _ _ _
      (Submodule.span ℝ (s n : Set (StrongDual ℝ H))) (FiniteDimensional.span_finset ℝ (s n))
  -- The norm-complete strong dual is Baire, so one finite span has nonempty interior
  -- and hence is the whole dual.
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  let p := Submodule.span ℝ (s n : Set (StrongDual ℝ H))
  have htop : p = ⊤ := Submodule.eq_top_of_nonempty_interior' _ hn
  have hsurj : Function.Surjective p.subtype := by
    intro φ
    refine ⟨⟨φ, ?_⟩, rfl⟩
    simp [htop]
  have hdual := @FiniteDimensional.of_surjective ℝ p _ _ _ (StrongDual ℝ H) _ _
    p.subtype hsurj (FiniteDimensional.span_finset ℝ (s n))
  -- The real Fréchet–Riesz map transfers finite dimensionality back to the original space.
  exact @FiniteDimensional.of_injective ℝ H _ _ _ (StrongDual ℝ H) _ _
    (InnerProductSpace.toDual ℝ H).toLinearEquiv.toLinearMap
    (InnerProductSpace.toDual ℝ H).injective hdual

/-- For a complete real inner product space, finite dimensionality, norm compactness of the
closed unit ball, continuity of the canonical map from the weak topology to the norm topology,
and metrizability of the full weak topology are equivalent. -/
theorem finiteDimensional_tfae_compact_closedUnitBall
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    List.TFAE
      [FiniteDimensional ℝ H,
        IsCompact (Metric.closedBall (0 : H) 1),
        Continuous ((toWeakSpace ℝ H).symm : WeakSpace ℝ H → H),
        MetrizableSpace (WeakSpace ℝ H)] := by
  apply List.tfae_of_cycle
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨?_, ?_, metrizable_of_weak_symm_continuous⟩
    · intro hfd
      exact @isCompact_closedBall H _ (@FiniteDimensional.proper_real H _ _ hfd) 0 1
    · intro hball
      -- Compactness of the norm-closed unit ball gives finite dimensionality by Riesz's lemma.
      exact weak_symm_continuous_of_finiteDimensional
        (hfd := FiniteDimensional.of_isCompact_closedBall ℝ zero_lt_one hball)
  · exact finiteDimensional_of_metrizableSpace

open scoped Topology

/-- Every term of a real orthonormal sequence belongs to the image of the unit sphere
in the weak topology. -/
private lemma orthonormal_sequence_mem_weak_unitSphere
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : ℕ → H) (he : Orthonormal ℝ e) :
    ∀ n, toWeakSpace ℝ H (e n) ∈
      ((toWeakSpace ℝ H) '' Metric.sphere (0 : H) 1 : Set (WeakSpace ℝ H)) := by
  intro n
  refine ⟨e n, ?_, rfl⟩
  -- Each term of an orthonormal family has norm one.
  simpa only [Metric.mem_sphere, dist_zero_right] using he.norm_eq_one n

/-- The origin is outside the image of the norm unit sphere in the weak topology
of a real Hilbert space. -/
private lemma zero_not_mem_weak_unitSphere
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    (0 : WeakSpace ℝ H) ∉
      ((toWeakSpace ℝ H) '' Metric.sphere (0 : H) 1 : Set (WeakSpace ℝ H)) := by
  rintro ⟨x, hx, hx0⟩
  have hzero : x = 0 := (toWeakSpace ℝ H).injective (hx0.trans (map_zero _).symm)
  subst x
  -- The origin has norm zero.
  simp at hx

/-- In an infinite-dimensional real Hilbert space, the image of the norm unit sphere
in the weak topology is not sequentially closed. -/
theorem not_isSeqClosed_image_unitSphere
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (h_infinite : ¬ FiniteDimensional ℝ H) :
    ¬ IsSeqClosed ((toWeakSpace ℝ H) '' Metric.sphere (0 : H) 1 : Set (WeakSpace ℝ H)) := by
  -- An orthonormal sequence lies on the unit sphere and converges weakly to zero.
  intro h_seqClosed
  obtain ⟨e, he⟩ := exists_orthonormal_sequence_of_not_finiteDimensional h_infinite
  have hmem := orthonormal_sequence_mem_weak_unitSphere e he
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ H (e n)) atTop (𝓝 (0 : WeakSpace ℝ H)) := by
    simpa only [map_zero] using weakSeqTendsto_iff.mp (Orthonormal.weakSeqTendsto_zero he)
  -- Sequential closedness would put the weak limit back on the unit sphere.
  exact zero_not_mem_weak_unitSphere (h_seqClosed hmem hweak)

/-- In an infinite-dimensional real Hilbert space, the unit sphere is closed in the norm
topology and its image in the weak topology is not sequentially closed. -/
theorem isClosed_unitSphere_and_not_isSeqClosed_image
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (h_infinite : ¬ FiniteDimensional ℝ H) :
    IsClosed (Metric.sphere (0 : H) 1) ∧
      ¬ IsSeqClosed ((toWeakSpace ℝ H) '' Metric.sphere (0 : H) 1 : Set (WeakSpace ℝ H)) :=
  ⟨Metric.isClosed_sphere, not_isSeqClosed_image_unitSphere h_infinite⟩

end

end WeakSpace

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The inverse Fréchet–Riesz map from the weak dual back to `H`
equipped with the weak topology. -/
private noncomputable def rieszFromWeakDual : WeakDual ℝ H → WeakSpace ℝ H :=
  fun φ ↦ toWeakSpace ℝ H ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual φ))

/-- The Fréchet–Riesz map from `H` with the weak topology to the
weak dual. -/
private noncomputable def weakSpaceToWeakDual : WeakSpace ℝ H → WeakDual ℝ H :=
  fun x ↦ StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H ((toWeakSpace ℝ H).symm x))

/-- The inverse Fréchet–Riesz map is continuous from the weak-star dual to the weak topology. -/
private theorem rieszFromWeakDual_continuous :
    Continuous (rieszFromWeakDual : WeakDual ℝ H → WeakSpace ℝ H) := by
  -- Continuity into the weak topology is checked against continuous linear functionals.
  rw [WeakSpace.continuous_iff_forall_dual_apply]
  intro l
  let z : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual l)
  -- The coordinate for `l` is evaluation at its Riesz representer.
  have hz (φ : WeakDual ℝ H) :
      l ((toWeakSpace ℝ H).symm (rieszFromWeakDual φ)) = φ z := by
    let x : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual φ)
    change l x = φ z
    calc
      l x = inner ℝ z x := by
        rw [← WeakDual.toStrongDual_apply l x]
        exact InnerProductSpace.toDual_symm_apply.symm
      _ = inner ℝ x z := real_inner_comm _ _
      _ = φ z := by
        rw [← WeakDual.toStrongDual_apply φ z]
        exact InnerProductSpace.toDual_symm_apply
  simpa only [hz] using WeakDual.eval_continuous z

/-- The Fréchet–Riesz map is continuous from the weak topology to the weak-star dual. -/
private theorem weakSpaceToWeakDual_continuous :
    Continuous (weakSpaceToWeakDual : WeakSpace ℝ H → WeakDual ℝ H) := by
  -- Continuity into the weak dual is checked coordinatewise by evaluation at vectors.
  apply WeakDual.continuous_of_continuous_eval
  intro y
  have hEval : Continuous fun x : WeakSpace ℝ H ↦
      InnerProductSpace.toDual ℝ H y ((toWeakSpace ℝ H).symm x) := by
    change Continuous fun x : WeakBilin ((topDualPairing ℝ H).flip) ↦
      InnerProductSpace.toDual ℝ H y (show H from x)
    simpa only [LinearMap.flip_apply, topDualPairing_apply] using
      WeakBilin.eval_continuous ((topDualPairing ℝ H).flip) (InnerProductSpace.toDual ℝ H y)
  simpa only [weakSpaceToWeakDual, StrongDual.toWeakDual_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_comm y] using hEval

/-- Composing the inverse Riesz map with the forward one
recovers the original weak vector. -/
private theorem rieszFromWeakDual_weakSpaceToWeakDual (x : WeakSpace ℝ H) :
    rieszFromWeakDual (weakSpaceToWeakDual x) = x := by
  -- This is the standard `symm_apply_apply` identity for the Riesz equivalence.
  change toWeakSpace ℝ H
      ((InnerProductSpace.toDual ℝ H).symm
        (InnerProductSpace.toDual ℝ H ((toWeakSpace ℝ H).symm x))) = x
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact LinearEquiv.apply_symm_apply (toWeakSpace ℝ H) x

/-- Composing the forward Riesz map with the inverse one
recovers the original weak dual point. -/
private theorem weakSpaceToWeakDual_rieszFromWeakDual (φ : WeakDual ℝ H) :
    weakSpaceToWeakDual (rieszFromWeakDual φ) = φ := by
  change StrongDual.toWeakDual
      ((InnerProductSpace.toDual ℝ H)
        ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual φ))) = φ
  rw [LinearIsometryEquiv.apply_symm_apply, WeakDual.toWeakDual_toStrongDual]

/-- The real Fréchet–Riesz map is a linear equivalence from a Hilbert space with its weak
topology to its continuous dual with the weak-star topology. -/
@[expose] noncomputable def weakToWeakDual : WeakSpace ℝ H ≃ₗ[ℝ] WeakDual ℝ H :=
  ((toWeakSpace ℝ H).symm.trans (InnerProductSpace.toDual ℝ H).toLinearEquiv).trans
    StrongDual.toWeakDual

/-- The Fréchet–Riesz equivalence identifies the weak topology on a real Hilbert space
with the weak-star topology on its continuous dual. -/
@[expose] noncomputable def weakSpaceHomeomorphWeakDual : WeakSpace ℝ H ≃ₜ WeakDual ℝ H :=
  { toEquiv :=
      { toFun := fun x ↦
          StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H ((toWeakSpace ℝ H).symm x))
        invFun := fun φ ↦
          toWeakSpace ℝ H ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual φ))
        left_inv := by exact rieszFromWeakDual_weakSpaceToWeakDual
        right_inv := by exact weakSpaceToWeakDual_rieszFromWeakDual }
    continuous_toFun := by exact weakSpaceToWeakDual_continuous
    continuous_invFun := by exact rieszFromWeakDual_continuous }

/-- The weak-to-weak-star homeomorphism sends a vector to its Fréchet–Riesz functional. -/
@[simp]
theorem weakSpaceHomeomorphWeakDual_apply (x : WeakSpace ℝ H) :
    weakSpaceHomeomorphWeakDual x =
      StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H ((toWeakSpace ℝ H).symm x)) :=
  rfl

/-- The inverse weak-to-weak-star homeomorphism sends a functional to its Riesz representer. -/
@[simp]
theorem weakSpaceHomeomorphWeakDual_symm_apply (φ : WeakDual ℝ H) :
    weakSpaceHomeomorphWeakDual.symm φ =
      toWeakSpace ℝ H ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual φ)) :=
  rfl

/-- The Riesz homeomorphism sends a norm-closed ball to the weak-star preimage of the
norm-closed ball centered at its Riesz image with the same radius. -/
lemma weakHom_image_eq {x : H} {r : ℝ} :
    weakSpaceHomeomorphWeakDual '' (Metric.closedBall x r : Set H) =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (InnerProductSpace.toDual ℝ H x) r := by
  have hmem (v : WeakSpace ℝ H) :
      weakSpaceHomeomorphWeakDual v ∈
          WeakDual.toStrongDual ⁻¹' Metric.closedBall (InnerProductSpace.toDual ℝ H x) r ↔
        v ∈ (Metric.closedBall x r : Set H) := by
    rw [Set.mem_preimage, weakSpaceHomeomorphWeakDual_apply,
      StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall,
      (InnerProductSpace.toDual ℝ H).dist_map]
    rfl
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (hmem v).2 hv
  · intro hy
    obtain ⟨v, rfl⟩ := weakSpaceHomeomorphWeakDual.surjective y
    exact ⟨v, (hmem v).1 hy, rfl⟩

private lemma rieszFromWeakDual_image_closedBall :
    rieszFromWeakDual ''
        (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) 1) =
      ((toWeakSpace ℝ H) '' Metric.closedBall (0 : H) 1 : Set (WeakSpace ℝ H)) := by
  ext x
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨(InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual φ), ?_, ?_⟩
    · -- The inverse Riesz map preserves norms, so membership in the dual closed ball transports
      -- to membership in the Hilbert-space closed ball.
      simpa [Metric.mem_closedBall, dist_eq_norm, ((InnerProductSpace.toDual ℝ H).symm).norm_map]
        using hφ
    · rfl
  · rintro ⟨y, hy, rfl⟩
    refine ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H y), ?_, ?_⟩
    · -- The forward Riesz map is also an isometry, so vectors in the Hilbert-space unit ball map
      -- into the dual closed unit ball.
      have hy' : ‖InnerProductSpace.toDual ℝ H y‖ ≤ 1 := by
        simpa [(InnerProductSpace.toDual ℝ H).norm_map, Metric.mem_closedBall, dist_eq_norm]
          using hy
      change WeakDual.toStrongDual (StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H y)) ∈
        Metric.closedBall (0 : StrongDual ℝ H) 1
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
      change ‖InnerProductSpace.toDual ℝ H y‖ ≤ 1
      exact hy'
    · change (InnerProductSpace.toDual ℝ H).symm ((InnerProductSpace.toDual ℝ H) y) = y
      simp

/-- The norm-closed unit ball of a real Hilbert space is compact for the weak topology.
This is the Banach--Alaoglu--Bourbaki compactness statement in the Hilbert-space setting. -/
-- Proof sketch: transport the weak topology on `H` to the weak-* topology on the continuous dual
-- via the Fréchet-Riesz isometric equivalence `InnerProductSpace.toDual ℝ H`, identify the image of
-- the unit ball with the weak-* closed unit ball in the dual, and apply
-- `WeakDual.isCompact_closedBall`.
theorem isCompact_unitBall_weakSpace :
    IsCompact ((toWeakSpace ℝ H) '' Metric.closedBall (0 : H) 1 : Set (WeakSpace ℝ H)) := by
  let dualBall : Set (WeakDual ℝ H) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) 1
  -- Banach-Alaoglu gives weak-* compactness of the dual closed unit ball.
  have hcompact : IsCompact dualBall :=
    WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) 1
  -- The inverse Riesz map sends that compact set onto the weak unit ball in `H`.
  have himage : IsCompact (rieszFromWeakDual '' dualBall) :=
    hcompact.image rieszFromWeakDual_continuous
  change IsCompact (rieszFromWeakDual ''
    (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) 1)) at himage
  rwa [rieszFromWeakDual_image_closedBall] at himage

end

section

open TopologicalSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The norm-closed unit ball of a real inner product space with the weak subspace topology. -/
abbrev weakClosedUnitBall (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  {x : WeakSpace ℝ H // ‖(toWeakSpace ℝ H).symm x‖ ≤ 1}

/-- Every point of the weak closed unit ball has underlying norm at most one. -/
theorem weakClosedUnitBall_norm_le_one (x : weakClosedUnitBall H) :
    ‖(toWeakSpace ℝ H).symm x‖ ≤ 1 :=
  x.2

variable [CompleteSpace H]

/-- The inner product with a fixed second argument is continuous in the weak topology
of a real Hilbert space. -/
theorem weakSpace_continuous_inner_right (y : H) :
    Continuous fun x : WeakSpace ℝ H ↦ inner ℝ ((toWeakSpace ℝ H).symm x) y :=
  WeakSpace.continuous_inner_right y

/-- The norm-closed unit ball of a real Hilbert space is compact in the weak subspace topology. -/
instance instCompactSpaceWeakClosedUnitBall : CompactSpace (weakClosedUnitBall H) := by
  have hball :
      ((toWeakSpace ℝ H) '' Metric.closedBall (0 : H) 1 : Set (WeakSpace ℝ H)) =
        {x | ‖(toWeakSpace ℝ H).symm x‖ ≤ 1} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    · intro hx
      exact ⟨(toWeakSpace ℝ H).symm x, by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx, (toWeakSpace ℝ H).apply_symm_apply x⟩
  have hc : IsCompact {x : WeakSpace ℝ H | ‖(toWeakSpace ℝ H).symm x‖ ≤ 1} := by
    rw [← hball]
    exact isCompact_unitBall_weakSpace
  exact isCompact_iff_compactSpace.mp hc

/-- The norm-closed unit ball of the continuous dual with the weak-star subspace topology. -/
private abbrev weakDualClosedUnitBall (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  {φ : WeakDual ℝ H // WeakDual.toStrongDual φ ∈ Metric.closedBall (0 : StrongDual ℝ H) 1}

/-- The Fréchet–Riesz map sends the weak closed unit ball into the weak-star closed unit ball. -/
private theorem weakClosedUnitBall_toWeakDual_mem (x : weakClosedUnitBall H) :
    WeakDual.toStrongDual (weakSpaceHomeomorphWeakDual (x : WeakSpace ℝ H)) ∈
      Metric.closedBall (0 : StrongDual ℝ H) 1 := by
  rw [weakSpaceHomeomorphWeakDual_apply, Metric.mem_closedBall, dist_eq_norm, sub_zero]
  change ‖InnerProductSpace.toDual ℝ H ((toWeakSpace ℝ H).symm x)‖ ≤ 1
  rw [(InnerProductSpace.toDual ℝ H).norm_map]
  exact weakClosedUnitBall_norm_le_one x

/-- The inverse Fréchet–Riesz map sends the weak-star closed unit ball into the weak closed unit
ball. -/
private theorem weakDualClosedUnitBall_toWeakClosedUnitBall_mem (φ : weakDualClosedUnitBall H) :
    ‖(toWeakSpace ℝ H).symm (weakSpaceHomeomorphWeakDual.symm (φ : WeakDual ℝ H))‖ ≤ 1 := by
  simpa only [weakSpaceHomeomorphWeakDual_symm_apply, LinearEquiv.symm_apply_apply,
    ((InnerProductSpace.toDual ℝ H).symm).norm_map, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    using φ.2

/-- The Fréchet–Riesz homeomorphism restricts to a homeomorphism between the weak and weak-star
closed unit balls. Its forward and inverse maps are the ambient maps on the corresponding
subtypes. -/
private noncomputable def weakClosedUnitBall_homeomorph_weakDual_closedBall :
    weakClosedUnitBall H ≃ₜ weakDualClosedUnitBall H :=
  weakSpaceHomeomorphWeakDual.subtype fun x ↦ by
    constructor
    · intro hx
      exact weakClosedUnitBall_toWeakDual_mem ⟨x, hx⟩
    · intro hx
      simpa only [Homeomorph.symm_apply_apply] using
        weakDualClosedUnitBall_toWeakClosedUnitBall_mem ⟨weakSpaceHomeomorphWeakDual x, hx⟩

/-- The vector `x` determines the continuous function `u ↦ inner ℝ u x` on the weak closed
unit ball, where `u` is viewed as a vector in the original Hilbert space. -/
@[expose] noncomputable def evalOnWeakClosedUnitBall (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] : H → C(weakClosedUnitBall H, ℝ) :=
  fun x ↦
    { toFun := fun u ↦ inner ℝ ((toWeakSpace ℝ H).symm u) x
      continuous_toFun := (weakSpace_continuous_inner_right x).comp continuous_subtype_val }

/-- Evaluation at a point of the weak closed unit ball is the inner product with that point
in the first argument. -/
@[simp]
theorem evalOnWeakClosedUnitBall_apply (x : H) (u : weakClosedUnitBall H) :
    evalOnWeakClosedUnitBall H x u = inner ℝ ((toWeakSpace ℝ H).symm u) x :=
  rfl

/-- Evaluation on the weak closed unit ball respects subtraction in its vector argument. -/
private theorem evalOnWeakClosedUnitBall_sub (x y : H) :
    evalOnWeakClosedUnitBall H (x - y) =
      evalOnWeakClosedUnitBall H x - evalOnWeakClosedUnitBall H y := by
  ext u
  simp [inner_sub_right]

/-- The supremum norm of the evaluation function on the weak closed unit ball is the norm
of the vector being evaluated. -/
theorem evalOnWeakClosedUnitBall_norm_eq (x : H) : ‖evalOnWeakClosedUnitBall H x‖ = ‖x‖ := by
  apply le_antisymm
  · -- Cauchy–Schwarz and the unit-ball constraint give the upper bound.
    rw [ContinuousMap.norm_le (evalOnWeakClosedUnitBall H x) (norm_nonneg x)]
    intro u
    calc
      ‖evalOnWeakClosedUnitBall H x u‖
          = |inner ℝ ((toWeakSpace ℝ H).symm u) x| := rfl
      _ ≤ ‖(toWeakSpace ℝ H).symm u‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (weakClosedUnitBall_norm_le_one u) (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  · -- Evaluation at the normalized vector attains the upper bound.
    let u : weakClosedUnitBall H := ⟨toWeakSpace ℝ H (NormedSpace.normalize x), by
      rw [LinearEquiv.symm_apply_apply]
      by_cases hx : x = 0
      · simp [hx, NormedSpace.normalize]
      · exact le_of_eq (NormedSpace.norm_normalize hx)⟩
    have hu : evalOnWeakClosedUnitBall H x u = ‖x‖ := by
      rw [evalOnWeakClosedUnitBall_apply]
      change inner ℝ ((toWeakSpace ℝ H).symm (toWeakSpace ℝ H (NormedSpace.normalize x))) x = ‖x‖
      rw [LinearEquiv.symm_apply_apply, real_inner_comm]
      rw [NormedSpace.normalize, real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two,
        ← mul_assoc, inv_mul_mul_self]
    simpa [hu] using ContinuousMap.norm_coe_le_norm (evalOnWeakClosedUnitBall H x) u

/-- Evaluation embeds a real Hilbert space isometrically into the continuous functions on its
weak closed unit ball. -/
private theorem evalOnWeakClosedUnitBall_isometry : Isometry (evalOnWeakClosedUnitBall H) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← evalOnWeakClosedUnitBall_sub, evalOnWeakClosedUnitBall_norm_eq]

/-- The weak topology on the norm-closed unit ball of a real Hilbert space is metrizable if
and only if the Hilbert space is separable in its norm topology. -/
theorem weakClosedUnitBall_metrizable_iff_separable :
    MetrizableSpace (weakClosedUnitBall H) ↔ SeparableSpace H := by
  constructor
  · intro hmetr
    -- The compact metrizable ball is second countable, so its continuous-map space is too.
    have forward [MetrizableSpace (weakClosedUnitBall H)] : SeparableSpace H :=
      evalOnWeakClosedUnitBall_isometry.isEmbedding.separableSpace
    exact @forward hmetr
  · intro hsep
    -- The compact weak-star dual ball of a separable space is metrizable. Transfer that
    -- topology along the restricted Fréchet–Riesz homeomorphism.
    let K : Set (WeakDual ℝ H) :=
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) 1
    have hK : IsCompact K := WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) 1
    have hmetr : MetrizableSpace (weakDualClosedUnitBall H) :=
      @WeakDual.metrizable_of_isCompact ℝ H _ _ _ hsep K hK
    exact @Topology.IsEmbedding.metrizableSpace (weakClosedUnitBall H) (weakDualClosedUnitBall H)
      _ _ hmetr _ weakClosedUnitBall_homeomorph_weakDual_closedBall.isEmbedding

end

section

open scoped Pointwise

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗]

/-- The metric closed unit ball centered at `0` is the norm unit ball. -/
private lemma closedBall_zero_one_eq :
    (Metric.closedBall (0 : 𝓗) 1 : Set 𝓗) = {x : 𝓗 | ‖x‖ ≤ 1} := by
  ext x
  exact mem_closedBall_zero_iff

variable [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]

/-- For a weakly compact subset of a real Hilbert space, each scalar evaluation of the
associated Riesz functionals is uniformly bounded. -/
private lemma pointwise_bounded_riesz_family_of_isCompact
    {C : Set 𝓗} (hC : IsCompact ((toWeakSpace ℝ 𝓗) '' C)) :
    ∀ u : 𝓗, ∃ M : ℝ, ∀ x ∈ C, ‖(InnerProductSpace.toDual ℝ 𝓗 x) u‖ ≤ M := by
  intro u
  let evalAt : WeakSpace ℝ 𝓗 → ℝ :=
    fun z ↦ inner ℝ ((toWeakSpace ℝ 𝓗).symm z) u
  have heval : Continuous evalAt := weakSpace_continuous_inner_right u
  obtain ⟨M, hM⟩ := (hC.image heval).isBounded.exists_norm_le
  refine ⟨M, ?_⟩
  intro x hx
  have hxImage : evalAt (toWeakSpace ℝ 𝓗 x) ∈ evalAt '' ((toWeakSpace ℝ 𝓗) '' C) := by
    exact ⟨toWeakSpace ℝ 𝓗 x, ⟨x, hx, rfl⟩, rfl⟩
  have hbound : ‖evalAt (toWeakSpace ℝ 𝓗 x)‖ ≤ M := hM _ hxImage
  simpa only [evalAt, LinearEquiv.symm_apply_apply, InnerProductSpace.toDual_apply_apply]
    using hbound

/-- A weakly compact subset of a real Hilbert space is norm-bounded. -/
private lemma isBounded_of_isCompact_weakImage
    {C : Set 𝓗} (hC : IsCompact ((toWeakSpace ℝ 𝓗) '' C)) :
    Bornology.IsBounded C := by
  let T : C → 𝓗 →L[ℝ] ℝ := fun x ↦ InnerProductSpace.toDual ℝ 𝓗 x.1
  have hpointwise : ∀ u : 𝓗, ∃ M : ℝ, ∀ x : C, ‖T x u‖ ≤ M := by
    intro u
    rcases pointwise_bounded_riesz_family_of_isCompact hC u with ⟨M, hM⟩
    exact ⟨M, fun x ↦ hM x x.2⟩
  obtain ⟨M, hM⟩ := banach_steinhaus hpointwise
  rw [isBounded_iff_forall_norm_le]
  refine ⟨M, ?_⟩
  intro x hx
  have hTx : ‖InnerProductSpace.toDual ℝ 𝓗 x‖ ≤ M := by
    simpa [T] using hM ⟨x, hx⟩
  rw [(InnerProductSpace.toDual ℝ 𝓗).norm_map x] at hTx
  exact hTx

/-- The weak image of every real scalar multiple of the norm-closed unit ball of a real
Hilbert space is compact. -/
lemma isCompact_weakImage_smul_unit_ball (a : ℝ) :
    IsCompact ((toWeakSpace ℝ 𝓗) '' (a • {x : 𝓗 | ‖x‖ ≤ 1})) := by
  have hunit :
      IsCompact ((toWeakSpace ℝ 𝓗) '' {x : 𝓗 | ‖x‖ ≤ 1} : Set (WeakSpace ℝ 𝓗)) :=
    by
      simpa [closedBall_zero_one_eq] using
        (isCompact_unitBall_weakSpace :
          IsCompact
            ((toWeakSpace ℝ 𝓗) '' Metric.closedBall (0 : 𝓗) 1 : Set (WeakSpace ℝ 𝓗)))
  have hsmul :
      IsCompact
        (a • ((toWeakSpace ℝ 𝓗) '' {x : 𝓗 | ‖x‖ ≤ 1} : Set (WeakSpace ℝ 𝓗))) :=
    IsCompact.smul a hunit
  -- The canonical weak embedding is linear, so it commutes with scalar multiplication on sets.
  rw [Set.image_smul_comm (toWeakSpace ℝ 𝓗) a _ ((toWeakSpace ℝ 𝓗).map_smul a)]
  exact hsmul

/-- A norm-closed ball with nonnegative radius in a real Hilbert space is compact
in the weak topology. -/
theorem WeakSpace.isCompact_image_closedBall {x : 𝓗} {r : ℝ} (hr : 0 ≤ r) :
    IsCompact ((toWeakSpace ℝ 𝓗) '' Metric.closedBall x r) := by
  -- Translate the compact weak image of the scaled unit ball by the center.
  have hscaled := isCompact_weakImage_smul_unit_ball (𝓗 := 𝓗) r
  have htranslate :=
    hscaled.image
      (show Continuous (fun w : WeakSpace ℝ 𝓗 ↦ toWeakSpace ℝ 𝓗 x + w) from
        continuous_const.add continuous_id)
  -- A closed ball is the translate of the scaled unit ball.
  rw [← affinity_unitClosedBall hr x, closedBall_zero_one_eq]
  convert htranslate using 1
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases Set.mem_vadd_set.mp hy with ⟨v, hv, rfl⟩
    exact ⟨toWeakSpace ℝ 𝓗 v, ⟨v, hv, rfl⟩, by simp only [vadd_eq_add, map_add]⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨x +ᵥ v, Set.mem_vadd_set.mpr ⟨v, hv, rfl⟩, by simp only [vadd_eq_add, map_add]⟩

/-- A subset of a real Hilbert space is weakly compact if and only if it is weakly
closed and norm-bounded. Here weak compactness and weak closedness are expressed by viewing the set
inside `WeakSpace ℝ 𝓗`. -/
-- Proof sketch: for the forward implication, compact subsets of the weak topology are weakly
-- closed because `WeakSpace ℝ 𝓗` is Hausdorff, and compactness of all scalar evaluation images
-- gives pointwise boundedness, which the uniform boundedness principle upgrades to norm
-- boundedness. For the converse, place the bounded set inside a closed ball, use weak compactness
-- of that closed ball in a Hilbert space, and then apply closedness in the weak topology.
theorem weaklyCompact_iff_weaklyClosed_and_bounded {C : Set 𝓗} :
    IsCompact ((toWeakSpace ℝ 𝓗) '' C) ↔
      IsClosed ((toWeakSpace ℝ 𝓗) '' C) ∧ Bornology.IsBounded C := by
  constructor
  · intro hC
    -- Compact subsets of the weak topology are closed, and Banach-Steinhaus upgrades the
    -- coordinatewise compactness bounds to a uniform norm bound.
    exact ⟨hC.isClosed, isBounded_of_isCompact_weakImage hC⟩
  · rintro ⟨hclosed, hbounded⟩
    rcases (NormedSpace.isBounded_iff_subset_smul_closedBall ℝ).1 hbounded with ⟨a, ha⟩
    have hsubset :
        C ⊆ a • {x : 𝓗 | ‖x‖ ≤ 1} := by
      simpa [closedBall_zero_one_eq] using ha
    have hcompactAmbient :
        IsCompact ((toWeakSpace ℝ 𝓗) '' (a • {x : 𝓗 | ‖x‖ ≤ 1})) :=
      isCompact_weakImage_smul_unit_ball a
    -- The weakly closed set sits inside a weakly compact scaled unit ball, hence is weakly
    -- compact as a closed subset.
    refine IsCompact.of_isClosed_subset hcompactAmbient hclosed ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hsubset hx, rfl⟩

end
