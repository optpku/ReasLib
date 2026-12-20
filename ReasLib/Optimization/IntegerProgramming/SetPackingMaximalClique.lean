/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.SetPackingStableSet
public import ReasLib.Optimization.IntegerProgramming.MaximalCliqueConstraints

/-!
# Set packing and maximal clique constraints

For the intersection graph of a Boolean matrix, the stable-set family is described by
the maximal clique constraints. Consequently, the matrix's set-packing family equals
the stable-set family exactly when it equals the maximal clique constraint family.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.4.2.
-/

public section

namespace Matrix

/-- For a Boolean matrix, equality of its set-packing family with the stable-set family
of its intersection graph is equivalent to equality with that graph's maximal-clique
constraint family. -/
theorem setPackingFamily_eq_stableSetFamily_iff_eq_maximalCliqueConstraintFamily
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    A.setPackingFamily = (Matrix.intersectionGraph A).stableSetFamily ↔
      A.setPackingFamily =
        (Matrix.intersectionGraph A).maximalCliqueConstraintFamily := by
  rw [SimpleGraph.stableSetFamily_eq_maximalCliqueConstraintFamily]

end Matrix
