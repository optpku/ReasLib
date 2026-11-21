module

public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.List.TFAE
import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Metrizable.Basic
public import ReasLib.Topology.Algebra.Module.WeakSpace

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

end

end WeakSpace
