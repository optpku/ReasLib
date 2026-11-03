/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Pullback
public import ReasLib.AlgebraicTopology.Cech.Nerve.LowDegree
public import ReasLib.AlgebraicGeometry.SimplicialScheme.CechNerve
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Nerve

/-!
# Target simplicial morphism of a groupoid scheme

A groupoid scheme `G` over `S` determines a morphism `t_•` from the Čech nerve of `s` to the
associated simplicial scheme, sending `(r₀, …, rₙ)` to `(r₀ ∘ r₁⁻¹, …, rₙ₋₁ ∘ rₙ⁻¹)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

variable {S : Scheme.{u}} (G : GroupoidScheme S)

/-- The first arrow and the inverse of the second arrow of a common-source pair are composable. -/
private theorem rightDivisionCondition :
    pullback.fst G.s G.s ≫ G.s = (pullback.snd G.s G.s ≫ G.i) ≫ G.t := by
  simpa only [Category.assoc, G.inverse_target] using (pullback.condition (f := G.s) (g := G.s))

/-- For two arrows with a common source, compose the first with the inverse of the second. -/
def rightDivision : pullback G.s G.s ⟶ G.R :=
  G.compose (pullback.fst G.s G.s) (pullback.snd G.s G.s ≫ G.i) (by exact rightDivisionCondition G)

/-- The source of a right quotient is the target of the second arrow. -/
theorem rightDivision_source : G.rightDivision ≫ G.s = pullback.snd G.s G.s ≫ G.t := by
  simp [rightDivision, compose, Category.assoc, G.comp_source, pullback.lift_snd_assoc,
    G.inverse_source]

/-- The target of a right quotient is the target of the first arrow. -/
theorem rightDivision_target : G.rightDivision ≫ G.t = pullback.fst G.s G.s ≫ G.t := by
  simp [rightDivision, compose, Category.assoc, G.comp_target, pullback.lift_fst_assoc]

/-- Degree `n` of the Čech nerve of `s`, as a scheme over `S` via the base projection through `U`. -/
def sourceCechOver (n : SimplexCategoryᵒᵖ) : Over S :=
  Over.mk (Arrow.cechNerve.base (Arrow.mk G.s.left) n ≫ G.U.hom)

/-- The structure morphism of `sourceCechOver` is the Čech-nerve base projection followed by `U ⟶ S`. -/
theorem sourceCechOver_hom (n : SimplexCategoryᵒᵖ) :
    (sourceCechOver G n).hom = Arrow.cechNerve.base (Arrow.mk G.s.left) n ≫ G.U.hom :=
  rfl

/-- Each Čech-nerve vertex projection of `s` is a morphism over `S`. -/
private theorem sourceCechπOver_w (n : SimplexCategoryᵒᵖ) (i : Fin (n.unop.len + 1)) :
    Arrow.cechNerve.π (Arrow.mk G.s.left) n i ≫ G.R.hom = (sourceCechOver G n).hom := by
  have h : Arrow.cechNerve.π (Arrow.mk G.s.left) n i ≫ G.s.left =
      Arrow.cechNerve.base (Arrow.mk G.s.left) n := by
    apply WidePullback.π_arrow
  calc
    _ = Arrow.cechNerve.π (Arrow.mk G.s.left) n i ≫ (G.s.left ≫ G.U.hom) :=
      congrArg (fun f => Arrow.cechNerve.π (Arrow.mk G.s.left) n i ≫ f) (Over.w G.s).symm
    _ = (Arrow.cechNerve.π (Arrow.mk G.s.left) n i ≫ G.s.left) ≫ G.U.hom :=
      (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun f => f ≫ G.U.hom) h

/-- The vertex projection `π i : (R/U)_n ⟶ R` as a morphism of schemes over `S`. -/
def sourceCechπOver (n : SimplexCategoryᵒᵖ) (i : Fin (n.unop.len + 1)) :
    sourceCechOver G n ⟶ G.R :=
  Over.homMk (Arrow.cechNerve.π (Arrow.mk G.s.left) n i) (by exact sourceCechπOver_w G n i)

/-- The underlying scheme morphism of `sourceCechπOver` is the Čech-nerve vertex projection. -/
theorem sourceCechπOver_left (n : SimplexCategoryᵒᵖ) (i : Fin (n.unop.len + 1)) :
    (sourceCechπOver G n i).left = Arrow.cechNerve.π (Arrow.mk G.s.left) n i :=
  rfl

/-- Consecutive Čech projections become composable after inverting the later one. -/
private theorem sourceCechRightDivisionCondition (n : SimplexCategoryᵒᵖ) (i : Fin n.unop.len) :
    sourceCechπOver G n i.castSucc ≫ G.s =
      (sourceCechπOver G n i.succ ≫ G.i) ≫ G.t := by
  rw [Category.assoc, G.inverse_target]
  apply Over.OverMorphism.ext
  exact (WidePullback.π_arrow (fun _ => G.s.left) i.castSucc).trans
    (WidePullback.π_arrow (fun _ => G.s.left) i.succ).symm

/-- The source formula component `rᵢ ∘ rᵢ₊₁⁻¹` on a Čech degree. -/
def sourceCechRightDivision (n : SimplexCategoryᵒᵖ) (i : Fin n.unop.len) :
    sourceCechOver G n ⟶ G.R :=
  G.compose (sourceCechπOver G n i.castSucc) (sourceCechπOver G n i.succ ≫ G.i)
    (by exact sourceCechRightDivisionCondition G n i)

/-- The source of `rᵢ ∘ rᵢ₊₁⁻¹` is the target of `rᵢ₊₁`. -/
theorem sourceCechRightDivision_source (n : SimplexCategoryᵒᵖ) (i : Fin n.unop.len) :
    sourceCechRightDivision G n i ≫ G.s = sourceCechπOver G n i.succ ≫ G.t := by
  simp [sourceCechRightDivision, compose, Category.assoc, G.comp_source,
    pullback.lift_snd_assoc, G.inverse_source]

/-- The target of `rᵢ ∘ rᵢ₊₁⁻¹` is the target of `rᵢ`. -/
theorem sourceCechRightDivision_target (n : SimplexCategoryᵒᵖ) (i : Fin n.unop.len) :
    sourceCechRightDivision G n i ≫ G.t = sourceCechπOver G n i.castSucc ≫ G.t := by
  simp [sourceCechRightDivision, compose, Category.assoc, G.comp_target, pullback.lift_fst_assoc]

end AlgebraicGeometry.GroupoidScheme
