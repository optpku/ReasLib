import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_32
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_776a8ac016a9f1e81662bb50



-- Declarations for this item will be appended below by the statement pipeline.

universe u v

/- Definition 1.32: The set of all `n × n` orthogonal real matrices is represented in mathlib by
`Matrix.orthogonalGroup`; for matrices indexed by `Fin n`, this is `Matrix.orthogonalGroup (Fin n) ℝ`. -/
recall Matrix.orthogonalGroup

/-  Membership in the orthogonal group is equivalent to satisfying both transpose-inverse equations. -/
-- Proof sketch: combine `Matrix.mem_orthogonalGroup_iff` and
-- `Matrix.mem_orthogonalGroup_iff'`, which separately identify membership with the two matrix
-- inverse identities.

theorem recovered_0
    {n : Type u} [Fintype n] [DecidableEq n] {R : Type v} [CommRing R] {A : Matrix n n R} :
    A ∈ Matrix.orthogonalGroup n R ↔
      A * A.transpose = 1 ∧ A.transpose * A = 1 := by
  first
  | exact _root_.mem_orthogonalGroup_iff_mul_transpose_eq_one_and_transpose_mul_eq_one
  | solve | apply _root_.mem_orthogonalGroup_iff_mul_transpose_eq_one_and_transpose_mul_eq_one <;> assumption

#print axioms recovered_0



end Recovery_F_776a8ac016a9f1e81662bb50
