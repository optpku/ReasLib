module

public import ReasLib.Optimization.IntegerProgramming.SetPackingStableSet
public import ReasLib.Optimization.IntegerProgramming.MaximalCliqueConstraints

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
