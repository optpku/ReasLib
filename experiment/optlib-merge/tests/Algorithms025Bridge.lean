import ReasLib.Optimization.Algorithms.ADMM.Convex
import «experiment».«optlib-merge».tests.ADMMPublicRecovery
import Lean
open Lean Elab Term Meta
private def privateRef (suffix : String) : TermElabM Expr := do
  let foundTargets := (← getEnv).constants.toList.filter (fun (n,_) => n.toString.endsWith suffix)
  unless foundTargets.length == 1 do throwError "Expected one private formal target: {suffix}"
  mkConstWithFreshMVarLevels foundTargets.head!.1
elab "FormalOrbit" : term => privateRef ".ADMM.ConvexOrbit"
elab "formalOfOrbit" : term => privateRef ".ADMM.contextOfOrbit"
elab "FormalKKTPoint" : term => privateRef ".ADMM.KKTPoint"
elab "formalKktIff" : term => privateRef ".ADMM.kkt_iff"
elab "formalLscFirst" : term => privateRef ".ADMM.ConvexOrbit.lscf₁"
elab "formalLscSecond" : term => privateRef ".ADMM.ConvexOrbit.lscf₂"
elab "formal_f₁" : term => privateRef ".ADMM.ConvexOrbit.f₁"
elab "formal_f₂" : term => privateRef ".ADMM.ConvexOrbit.f₂"
elab "formal_A₁" : term => privateRef ".ADMM.ConvexOrbit.A₁"
elab "formal_A₂" : term => privateRef ".ADMM.ConvexOrbit.A₂"
elab "formal_b" : term => privateRef ".ADMM.ConvexOrbit.b"
elab "formal_x₁" : term => privateRef ".ADMM.ConvexOrbit.x₁"
elab "formal_x₂" : term => privateRef ".ADMM.ConvexOrbit.x₂"
elab "formal_y" : term => privateRef ".ADMM.ConvexOrbit.y"
elab "formal_ρ" : term => privateRef ".ADMM.ConvexOrbit.ρ"
elab "formal_τ" : term => privateRef ".ADMM.ConvexOrbit.τ"
elab "point_x₁" : term => privateRef ".ADMM.KKTPoint.x₁"
elab "point_x₂" : term => privateRef ".ADMM.KKTPoint.x₂"
elab "point_y" : term => privateRef ".ADMM.KKTPoint.y"
elab "formalPointMk" : term => privateRef ".ADMM.KKTPoint.mk"
noncomputable section
open Set InnerProductSpace
namespace OptlibRecovery.Algorithms025
variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
/-- The original stronger record supplies the smaller canonical proof context.
No converse, extra existence assumption or equality of unrelated choices is used. -/
def orbitAdapter (old : OptlibRecovery.ADMMScheme.ADMM E₁ E₂ F) : FormalOrbit E₁ E₂ F :=
  formalOfOrbit (OptlibRecovery.ADMMPublic.isOrbit (admm := old)) old.cf₁ old.cf₂ old.hrho old.htau
example (old : OptlibRecovery.ADMMScheme.ADMM E₁ E₂ F) :
    (formal_f₁ (orbitAdapter old)) = old.f₁ ∧ (formal_f₂ (orbitAdapter old)) = old.f₂ ∧
    (formal_A₁ (orbitAdapter old)) = old.A₁ ∧ (formal_A₂ (orbitAdapter old)) = old.A₂ ∧
    (formal_b (orbitAdapter old)) = old.b ∧ (formal_x₁ (orbitAdapter old)) = old.x₁ ∧
    (formal_x₂ (orbitAdapter old)) = old.x₂ ∧ (formal_y (orbitAdapter old)) = old.y ∧
    (formal_ρ (orbitAdapter old)) = old.ρ ∧ (formal_τ (orbitAdapter old)) = old.τ := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
example (old : OptlibRecovery.ADMMScheme.ADMM E₁ E₂ F) : LowerSemicontinuous old.f₁ :=
  formalLscFirst (orbitAdapter old)
example (old : OptlibRecovery.ADMMScheme.ADMM E₁ E₂ F) : LowerSemicontinuous old.f₂ :=
  formalLscSecond (orbitAdapter old)
def pointAdapter (old : OptlibRecovery.ADMMScheme.ADMM E₁ E₂ F)
    (sol : OptlibRecovery.ADMMScheme.Existance_of_kkt old) : FormalKKTPoint (orbitAdapter old) :=
  formalPointMk sol.x₁ sol.x₂ sol.y ((formalKktIff (orbitAdapter old) sol.x₁ sol.x₂ sol.y).mpr
    ((OptlibRecovery.ADMMPublic.kkt_iff (admm := old) sol.x₁ sol.x₂ sol.y).mp sol.h))
example (old : OptlibRecovery.ADMMScheme.ADMM E₁ E₂ F)
    (sol : OptlibRecovery.ADMMScheme.Existance_of_kkt old) :
    (point_x₁ (pointAdapter old sol))=sol.x₁ ∧ (point_x₂ (pointAdapter old sol))=sol.x₂ ∧
      (point_y (pointAdapter old sol))=sol.y := ⟨rfl,rfl,rfl⟩
end OptlibRecovery.Algorithms025
