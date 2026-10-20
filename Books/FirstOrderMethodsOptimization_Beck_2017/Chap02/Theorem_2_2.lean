module

public import ReasLib.Data.EReal.Function
public import ReasLib.Topology.Semicontinuity.EReal

@[expose] public section

open Set

universe u

#check (_root_.realEpigraph : ∀ {X : Type u}, (X → EReal) → Set (X × ℝ))

#check (_root_.mem_realEpigraph :
  ∀ {X : Type u} {f : X → EReal} {x : X} {y : ℝ},
    (x, y) ∈ realEpigraph f ↔ f x ≤ (y : EReal))

#check (_root_.realEpigraph_eq_preimage_epigraph :
  ∀ {X : Type u} (f : X → EReal),
    realEpigraph f =
      (fun p : X × ℝ ↦ (p.1, (p.2 : EReal))) ⁻¹' {p : X × EReal | f p.1 ≤ p.2})

#check (_root_.preimage_Iic_bot_eq_iInter_realSublevelSets :
  ∀ {X : Type u} (f : X → EReal),
    f ⁻¹' Iic (⊥ : EReal) = ⋂ a : ℝ, f ⁻¹' Iic (a : EReal))

#check (_root_.isClosed_erealSublevelSet_of_isClosed_realSublevelSets :
  ∀ {X : Type u} [TopologicalSpace X] {f : X → EReal},
    (∀ a : ℝ, IsClosed (f ⁻¹' Iic (a : EReal))) →
      ∀ b : EReal, IsClosed (f ⁻¹' Iic b))

#check (_root_.isClosed_realSublevelSet_of_isClosed_realEpigraph :
  ∀ {X : Type u} [TopologicalSpace X] {f : X → EReal},
    IsClosed (realEpigraph f) → ∀ a : ℝ, IsClosed (f ⁻¹' Iic (a : EReal)))

#check (_root_.lowerSemicontinuous_iff_isClosed_real_epigraph :
  ∀ {X : Type u} [TopologicalSpace X] (f : X → EReal),
    LowerSemicontinuous f ↔ IsClosed (realEpigraph f))

#check (_root_.LowerSemicontinuous.isClosed_real_epigraph :
  ∀ {X : Type u} [TopologicalSpace X] (f : X → EReal),
    LowerSemicontinuous f → IsClosed (realEpigraph f))

#check (_root_.isClosed_real_epigraph_iff_lowerSemicontinuous :
  ∀ {X : Type u} [TopologicalSpace X] (f : X → EReal),
    IsClosed (realEpigraph f) → LowerSemicontinuous f)

#check (_root_.lowerSemicontinuous_iff_isClosed_real_sublevelSets :
  ∀ {X : Type u} [TopologicalSpace X] (f : X → EReal),
    LowerSemicontinuous f ↔ ∀ a : ℝ, IsClosed (f ⁻¹' Iic (a : EReal)))

section

variable {X : Type u} [TopologicalSpace X]

/-- A lower semicontinuous extended-real-valued function has closed real sublevel sets. -/
theorem LowerSemicontinuous.isClosed_real_sublevelSet {f : X → EReal}
    (hf : LowerSemicontinuous f) (a : ℝ) :
    IsClosed (f ⁻¹' Iic (a : EReal)) :=
  hf.isClosed_preimage (a : EReal)

end

/- Theorem 2.2: for an extended-real-valued function, lower semicontinuity, closedness of the
real epigraph, and closedness of all real sublevel sets are equivalent. -/
#check (_root_.ereal_lowerSemicontinuous_tfae :
  ∀ {X : Type u} [TopologicalSpace X] (f : X → EReal),
    List.TFAE
      [LowerSemicontinuous f,
        IsClosed (realEpigraph f),
        ∀ a : ℝ, IsClosed (f ⁻¹' Iic (a : EReal))])
