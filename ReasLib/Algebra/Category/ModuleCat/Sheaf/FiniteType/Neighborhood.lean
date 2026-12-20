/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
import ReasLib.Algebra.Category.ModuleCat.Sheaf.OverSections
public import ReasLib.Topology.Sheaves.Abelian.Over
import Mathlib.Tactic.CrossRefAttribute

/-!
# Neighborhood properties of finite-type module sheaves

These statements live on a topological space equipped with an arbitrary sheaf of rings. Finite
type turns stalkwise surjectivity into a neighborhood epimorphism and stalkwise vanishing into
neighborhood vanishing. Applied to a kernel, the same vanishing criterion gives neighborhood
monomorphisms and, together with a finite-type target, neighborhood isomorphisms. The
commutative-ring specialization is only retained where its differently bundled stalk object
requires a bridge.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace SheafOfModules.IsFiniteType

/-- Direct image preserves finite limits because evaluation computes it by restriction of scalars. -/
private theorem restrictionPreservesFiniteLimits
    {C D : Type u} [Category.{u} C] [Category.{u} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {T : C ⥤ D} [T.IsContinuous J K]
    {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
    (ψ : S ⟶ (T.sheafPushforwardContinuous RingCat.{u} J K).obj R) :
    PreservesFiniteLimits (SheafOfModules.pushforward.{u} ψ) := by
  letI : PreservesFiniteLimits (SheafOfModules.pushforward.{u} ψ ⋙
      SheafOfModules.forget S) := by
    constructor
    intro A _ _
    constructor
    intro B
    constructor
    intro c hc
    refine ⟨PresheafOfModules.evaluationJointlyReflectsLimits _ _ (fun V => ?_)⟩
    let evaluationAtV := SheafOfModules.evaluation.{u} R (op (T.obj V.unop))
    letI : PreservesLimitsOfShape A evaluationAtV :=
      SheafOfModules.evaluationPreservesLimitsOfShape.{u} A R (op (T.obj V.unop))
    letI : Small.{u} ((B ⋙ evaluationAtV) ⋙ CategoryTheory.forget _).sections :=
      small_self _
    have hEvaluation := isLimitOfPreserves evaluationAtV hc
    have hRestriction :=
      (ModuleCat.preservesLimit_restrictScalars (ψ.hom.app V).hom (B ⋙ evaluationAtV)).preserves
        hEvaluation
    exact hRestriction.some
  exact preservesFiniteLimits_of_reflects_of_preserves _ (SheafOfModules.forget S)

variable {X : TopCat.{u}} {R : X.Sheaf RingCat.{u}}
variable {G F : SheafOfModules.{u} R}

end SheafOfModules.IsFiniteType

namespace SheafOfModules.Hom

variable {X : TopCat.{u}} {R : X.Sheaf RingCat.{u}}
variable {G F : SheafOfModules.{u} R}

end SheafOfModules.Hom
