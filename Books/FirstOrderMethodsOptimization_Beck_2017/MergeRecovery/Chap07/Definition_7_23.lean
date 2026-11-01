import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_30
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_23
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_8
import Mathlib.Analysis.Matrix.Spectrum
import ReasLib.MergeRecovery.PrivateAccess

open Matrix

noncomputable section

section

variable {n : ℕ}

local notation "𝕊" => symmetricMatrices n

/- The ordered eigenvalue map on the symmetric matrix space `𝕊^n`, sending `X` to the decreasingly
ordered list of its real eigenvalues indexed by `Fin n`. -/
private noncomputable def source0_descendingDiagonalMatrix (x : Fin n → ℝ) : 𝕊 :=
  ⟨Matrix.diagonal (x↓), (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_23.0.diagonal_mem_symmetricMatrices") x⟩

end
