/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Stabilizer.Action
public import ReasLib.CategoryTheory.Monoidal.Cartesian.PseudoTorsor

/-!
# The stabilizer action on the relation of a groupoid scheme

The stabilizer, base-changed to the product of the object scheme with itself, acts on the
arrow relation by groupoid composition. This action is a pseudo-torsor.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj MonoidalLeftAction

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme.RelationAction

variable {S : Scheme.{u}} (Q : GroupoidScheme S)

set_option backward.isDefEq.respectTransparency false in
private theorem point_target {Z : Over (Q.U ⨯ Q.U)} (x : Z ⟶ Q.toPreRelation) :
    x.left ≫ Q.t = Z.hom ≫ prod.fst := by
  simpa only [Category.assoc,
    show Q.toPreRelation.hom ≫ prod.fst = Q.t from prod.lift_fst Q.t Q.s]
    using congrArg (fun f => f ≫ (prod.fst : Q.U ⨯ Q.U ⟶ Q.U)) (Over.w x)

set_option backward.isDefEq.respectTransparency false in
private theorem point_source {Z : Over (Q.U ⨯ Q.U)} (x : Z ⟶ Q.toPreRelation) :
    x.left ≫ Q.s = Z.hom ≫ prod.snd := by
  simpa only [Category.assoc,
    show Q.toPreRelation.hom ≫ prod.snd = Q.s from prod.lift_snd Q.t Q.s]
    using congrArg (fun f => f ≫ (prod.snd : Q.U ⨯ Q.U ⟶ Q.U)) (Over.w x)

set_option backward.isDefEq.respectTransparency false in
private theorem compose_cancel_inv {T : Over S} (a b : T ⟶ Q.R)
    (h : a ≫ Q.s = b ≫ Q.t) :
    Q.compose (Q.compose a b h) (b ≫ Q.i)
      (by simp [GroupoidScheme.compose, Category.assoc, Q.comp_source, Q.inverse_target]) = a := by
  unfold GroupoidScheme.compose
  rw [Q.associativity a b (b ≫ Q.i) h
    (by simp [Category.assoc, Q.inverse_target]) _
    (by simpa [Category.assoc, Q.comp_target] using h)]
  trans pullback.lift a ((a ≫ Q.s) ≫ Q.e)
    (by simp [Category.assoc, Q.identity_target]) ≫ Q.c
  · congr 1
    apply pullback.hom_ext
    · simp
    · simp only [pullback.lift_snd]
      exact (Q.inverse_comp b _).trans (congrArg (fun f => f ≫ Q.e) h.symm)
  · exact Q.right_identity a _

set_option backward.isDefEq.respectTransparency false in
private theorem compose_inv_cancel {T : Over S} (a b : T ⟶ Q.R)
    (h : a ≫ Q.s = b ≫ Q.s) :
    Q.compose (Q.compose a (b ≫ Q.i) (by simpa [Category.assoc, Q.inverse_target] using h)) b
      (by simp [GroupoidScheme.compose, Category.assoc, Q.comp_source, Q.inverse_source]) = a := by
  unfold GroupoidScheme.compose
  rw [Q.associativity a (b ≫ Q.i) b
    (by simpa [Category.assoc, Q.inverse_target] using h)
    (by simp [Category.assoc, Q.inverse_source]) _
    (by simpa [Category.assoc, Q.comp_target, Q.inverse_target] using h)]
  trans pullback.lift a ((a ≫ Q.s) ≫ Q.e)
    (by simp [Category.assoc, Q.identity_target]) ≫ Q.c
  · congr 1
    apply pullback.hom_ext
    · simp
    · simp only [pullback.lift_snd]
      exact (Q.comp_inverse b _).trans (congrArg (fun f => f ≫ Q.e) h.symm)
  · exact Q.right_identity a _

end AlgebraicGeometry.GroupoidScheme.RelationAction
