module

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import ReasLib.Analysis.Matrix.Frobenius

/-!
# Matrix trace

The trace distributes over a two-term linear combination of finite square matrices.
The entrywise trace pairing identities are reexported from `ReasLib.Analysis.Matrix.Frobenius`.
-/

public section

universe u v

namespace Matrix

/-- The trace of a two-term linear combination of finite square matrices over a semiring
is the same linear combination of their traces. -/
theorem trace_smul_add_smul
    {n : Type u} [Fintype n] {R : Type v} [Semiring R]
    (α β : R) (A B : Matrix n n R) :
    trace (α • A + β • B) = α • trace A + β • trace B := by
  rw [trace_add, trace_smul, trace_smul]

end Matrix
