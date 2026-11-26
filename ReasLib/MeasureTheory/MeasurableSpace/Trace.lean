module

public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import ReasLib.Data.Set.Trace

open Set MeasureTheory

namespace MeasurableSpace

/-- The trace on `A` of the measurable sets of `m` is the family of measurable sets for the
subtype measurable space induced by `m.comap Subtype.val`. -/
public theorem traceOn_measurableSet_eq_comap {Ω : Type*} (m : MeasurableSpace Ω) (A : Set Ω) :
    traceOn {s | MeasurableSet[m] s} A =
      {s | MeasurableSet[m.comap (Subtype.val : A → Ω)] s} := by
  ext s
  change s ∈ traceOn {t | MeasurableSet[m] t} A ↔ MeasurableSet[m.comap Subtype.val] s
  rw [mem_traceOn_iff, measurableSet_comap]
  exact exists_congr fun t ↦ and_congr_right fun _ ↦ eq_comm

end MeasurableSpace
