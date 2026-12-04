module

public import ReasLib.Analysis.Convex.Conjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

namespace ERealFunction

variable {X : Type*} [AddCommMonoid X] [Module ℝ X]

/-- The concave Fenchel conjugate is the infimum of the dual pairing minus the
function value. It is defined even for functions without a concavity assumption. -/
noncomputable def concaveConjugate (g : X → EReal) (p : Module.Dual ℝ X) : EReal :=
  sInf (Set.range fun x => (p x : EReal) + -g x)

/-- At the zero dual vector the concave conjugate is the negative supremum. -/
@[simp] theorem concaveConjugate_zero (g : X → EReal) :
    concaveConjugate g 0 = -(⨆ x, g x) := by
  simp only [concaveConjugate, LinearMap.zero_apply, EReal.coe_zero, zero_add, sInf_range]
  exact (EReal.negOrderIso.map_iSup g).symm

end ERealFunction

namespace ERealConvex

/-- The concave conjugate at a finite coordinate vector, using its dot-product functional. -/
noncomputable abbrev concaveConjugate {n : ℕ} (g : (Fin n → ℝ) → EReal) (p : Fin n → ℝ) :
    EReal :=
  ERealFunction.concaveConjugate g ((dotProductBilin ℝ ℝ).flip p)

/-- At the coordinate origin the concave conjugate is minus the supremum. -/
@[simp] theorem concaveConjugate_zero {n : ℕ} (g : (Fin n → ℝ) → EReal) :
    concaveConjugate g 0 = -(⨆ x, g x) := by
  simp only [concaveConjugate, map_zero, ERealFunction.concaveConjugate_zero]

end ERealConvex
