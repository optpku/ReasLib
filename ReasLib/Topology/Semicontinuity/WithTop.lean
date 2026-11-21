module

public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Topology.Semicontinuity.Basic

open Set

namespace WithTop

variable {α β : Type*} [TopologicalSpace α] [LinearOrder β]

/-- A function into `WithTop β` is lower semicontinuous if and only if its sublevel sets
at every threshold in the base linear order `β` are closed. -/
public theorem lowerSemicontinuous_iff_isClosed_coe_sublevel_sets (f : α → WithTop β) :
    LowerSemicontinuous f ↔ ∀ r : β, IsClosed (f ⁻¹' Iic (r : WithTop β)) := by
  constructor
  · intro hf r
    exact hf.isClosed_preimage (r : WithTop β)
  · intro h
    refine lowerSemicontinuous_iff_isClosed_preimage.2 ?_
    intro y
    rcases eq_or_ne y ⊤ with rfl | hy
    · simp
    · rcases WithTop.ne_top_iff_exists.mp hy with ⟨r, rfl⟩
      exact h r

variable [TopologicalSpace β] [OrderTopology β]

/-- For a linear order `β` with its order topology, a function into `WithTop β` is lower
semicontinuous if and only if its epigraph at heights in `β` is closed in `α × β`. -/
public theorem lowerSemicontinuous_iff_isClosed_coe_epigraph (f : α → WithTop β) :
    LowerSemicontinuous f ↔ IsClosed {p : α × β | f p.1 ≤ (p.2 : WithTop β)} := by
  constructor
  · intro hf
    have hcont : Continuous (fun p : α × β ↦ (p.1, (p.2 : WithTop β))) :=
      continuous_fst.prodMk (WithTop.continuous_coe.comp continuous_snd)
    exact hf.isClosed_epigraph.preimage hcont
  · intro h
    refine (lowerSemicontinuous_iff_isClosed_coe_sublevel_sets f).2 ?_
    intro r
    have hcont : Continuous (fun x : α ↦ (x, r)) :=
      continuous_id.prodMk continuous_const
    exact h.preimage hcont

/-- For a function into `WithTop β`, where `β` has its linear order topology, the epigraph
in `α × β` is closed if and only if all sublevel sets at thresholds in `β` are closed. -/
public theorem isClosed_coe_epigraph_iff_isClosed_coe_sublevel_sets (f : α → WithTop β) :
    IsClosed {p : α × β | f p.1 ≤ (p.2 : WithTop β)} ↔
      ∀ r : β, IsClosed (f ⁻¹' Iic (r : WithTop β)) :=
  (lowerSemicontinuous_iff_isClosed_coe_epigraph f).symm.trans
    (lowerSemicontinuous_iff_isClosed_coe_sublevel_sets f)

/-- For a function into `WithTop β`, where `β` has its linear order topology, lower
semicontinuity, closedness of the epigraph in `α × β`, and closedness of every sublevel
set at a threshold in `β` are equivalent. -/
public theorem lowerSemicontinuous_tfae (f : α → WithTop β) :
    List.TFAE [
      LowerSemicontinuous f,
      IsClosed {p : α × β | f p.1 ≤ (p.2 : WithTop β)},
      ∀ r : β, IsClosed (f ⁻¹' Iic (r : WithTop β))
    ] := by
  refine List.tfae_of_forall (LowerSemicontinuous f) _ ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact Iff.rfl
  · exact (lowerSemicontinuous_iff_isClosed_coe_epigraph f).symm
  · exact (lowerSemicontinuous_iff_isClosed_coe_sublevel_sets f).symm

end WithTop
