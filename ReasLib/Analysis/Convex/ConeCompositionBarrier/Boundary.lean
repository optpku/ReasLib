/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.BarrierClosure
public import ReasLib.Analysis.Convex.FirstOrder

/-!
# Boundary growth for an intersection of two barrier domains

If the projected point approaches the boundary of the first domain, the
second term may have no limit. Its affine support still prevents cancellation.
-/

public section

open Set Filter Topology

namespace ConvexAnalysis

variable {A X B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {p : A →L[ℝ] X} {g : A → B} {F : X → ℝ} {Φ : B → ℝ} {c : ℝ}
    {U : Set X} {V : Set B} {D : Set A}

/-- Boundary growth of the sum on the simultaneous domain. The second map
only needs to be continuous over the first open domain. -/
theorem tendsto_atTop_composite_barrier
    (ho : IsOpen U) (hv : IsOpen V) (he : D = (p ⁻¹' U) ∩ (g ⁻¹' V))
    (hF : ClosedConvexFunction (fenchelPrimalExtension U F))
    (hΦ : ClosedConvexFunction (fenchelPrimalExtension V Φ))
    (hc : 0 < c) (hf : ContinuousOn F U) (hg : ContinuousOn g (p ⁻¹' U))
    (hcv : ConvexOn ℝ D (Φ ∘ g)) (hd : ∀ x ∈ D, DifferentiableAt ℝ (Φ ∘ g) x)
    {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → A} {z : A}
    (hx : ∀ᶠ j in l, x j ∈ D) (ht : Tendsto x l (𝓝 z)) (hz : z ∉ D) :
    Tendsto (fun j => Φ (g (x j)) + c * F (p (x j))) l atTop := by
  subst D
  have hp := (p.continuous.tendsto z).comp ht
  have hm : ∀ᶠ j in l, p (x j) ∈ U := hx.mono fun _ h => h.1
  by_cases hu : p z ∈ U
  · have htg : Tendsto (fun j => g (x j)) l (𝓝 (g z)) :=
      (hg.continuousAt ((ho.preimage p.continuous).mem_nhds hu)).tendsto.comp ht
    have hn : ∀ᶠ j in l, g (x j) ∈ V := hx.mono fun _ h => h.2
    have hz' : g z ∈ frontier V :=
      ⟨mem_closure_of_tendsto htg hn, fun h => hz ⟨hu, show g z ∈ V from interior_subset h⟩⟩
    have htF := (hf.continuousAt (ho.mem_nhds hu)).tendsto.comp hp
    exact (hΦ.tendsto_atTop_of_frontier hv hn htg hz').atTop_add (htF.const_mul c)
  have hz' : p z ∈ frontier U :=
    ⟨mem_closure_of_tendsto hp hm, fun h => hu (interior_subset h)⟩
  have htF := (hF.tendsto_atTop_of_frontier ho hm hp hz').const_mul_atTop hc
  obtain ⟨j,hj⟩ := hx.exists
  let f := Φ ∘ g
  let L := fderiv ℝ f (x j)
  have hb : Tendsto (fun k => f (x j) + L (x k - x j)) l (𝓝 (f (x j) + L (z - x j))) :=
    tendsto_const_nhds.add ((L.continuous.tendsto _).comp (ht.sub tendsto_const_nhds))
  refine tendsto_atTop_mono' l ?_ (hb.add_atTop htF)
  filter_upwards [hx] with k hk
  exact add_le_add (hcv.firstOrder_of_hasFDerivAt (hd _ hj).hasFDerivAt hj hk) le_rfl

end ConvexAnalysis
