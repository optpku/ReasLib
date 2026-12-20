/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import ReasLib.Data.Set.Trace

/-!
# Trace sigma-algebras

The measurable sets of a subtype are precisely the traces of the ambient
measurable sets. Taking the trace along the subtype inclusion therefore gives
the same sigma-algebra as pulling back the ambient measurable space.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 1.
-/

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
