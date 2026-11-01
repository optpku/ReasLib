import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Matrix.Action
import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Real
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import ReasLib.Analysis.FunctionSymmetry.SymmetricFunction

universe u

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/- Definition 7.1: a proper extended-real-valued function on `ι → ℝ` is symmetric with respect to
a family `𝒜` of orthogonal matrices if it is invariant under the action of every element of `𝒜`. -/
#check (IsSymmetricFunction :
  Set (Matrix.orthogonalGroup ι ℝ) → ((ι → ℝ) → EReal) → Prop)

#check (IsSymmetricFunction.zero_instance :
  ∀ 𝒜 : Set (Matrix.orthogonalGroup ι ℝ),
    IsSymmetricFunction 𝒜 (fun _ : ι → ℝ ↦ (0 : EReal)))

end
