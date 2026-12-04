/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ze Yuan, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# Wedges of pointed topological spaces

A pointed space is represented by a map from the terminal space in `TopCat`. This file shows
that the coproduct of a family of pointed spaces, when it exists, is a wide pushout in `TopCat`
of the basepoint maps. Thus continuous maps from the summands to a space that agree at the
basepoints uniquely determine a continuous map from the wedge.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 2, Section 8.
-/

public section

open CategoryTheory Limits

universe u v

variable {ι : Type v}

/-- The wedge coproduct cocone in `Under (⊤_ TopCat)` induces the
expected wide-pushout colimit cocone on the underlying spaces. -/
@[expose] noncomputable def wedge_wide_pushout_is_colimit
    (X : ι → Under (⊤_ TopCat.{u})) [HasCoproduct X] :
    IsColimit
      (WidePushoutShape.mkCocone
        (F := WidePushoutShape.wideSpan
          (⊤_ TopCat.{u})
          (fun i ↦ (X i).right)
          (fun i ↦ (X i).hom))
        ((∐ X).hom)
        (fun i ↦ (Sigma.ι X i).right)
        (fun i ↦ by
          exact (Sigma.ι X i).w)) := by
  refine IsColimit.ofExistsUnique fun s ↦ ?_
  let p : ∀ i, X i ⟶ Under.mk (s.ι.app none) := fun i ↦
    Under.homMk (s.ι.app (some i)) (s.w (WidePushoutShape.Hom.init i))
  refine ⟨(Sigma.desc p).right, ?_, ?_⟩
  · intro j
    cases j with
    | none =>
        -- The descended map is a morphism in `Under`, so it preserves the common basepoint leg.
        exact (Sigma.desc p).w
    | some i =>
        -- On each summand, the descended map agrees with the specified cocone leg by coproduct
        -- universal property in `Under`.
        change (Sigma.ι X i ≫ Sigma.desc p).right = (p i).right
        exact congrArg (fun f => f.right) (Sigma.ι_comp_desc p i)
  · intro m hm
    let δ : ∀ k : Fin 2, ∐ X ⟶ Under.mk (s.ι.app none)
      | 0 => Under.homMk m (hm none)
      | 1 => Under.homMk (Sigma.desc p).right (Sigma.desc p).w
    have hδ :
        δ 0 = δ 1 := by
      apply Sigma.hom_ext
      intro i
      ext x
      have hleft : (Sigma.ι X i ≫ δ 0).right = s.ι.app (some i) := by
        have hcomp : (Sigma.ι X i ≫ δ 0).right = (Sigma.ι X i).right ≫ m := by
          rfl
        have hfac : (Sigma.ι X i).right ≫ m = s.ι.app (some i) := by
          simpa using! hm (some i)
        exact hcomp.trans hfac
      have hright : (Sigma.ι X i ≫ δ 1).right = s.ι.app (some i) := by
        have hcomp : (Sigma.ι X i ≫ δ 1).right = (Sigma.ι X i).right ≫ (Sigma.desc p).right := by
          rfl
        have hfac : (Sigma.ι X i).right ≫ (Sigma.desc p).right = s.ι.app (some i) := by
          change (Sigma.ι X i ≫ Sigma.desc p).right = (p i).right
          exact congrArg (fun f => f.right) (Sigma.ι_comp_desc p i)
        exact hcomp.trans hfac
      have hEq : (Sigma.ι X i ≫ δ 0).right = (Sigma.ι X i ≫ δ 1).right :=
        hleft.trans hright.symm
      exact congrArg (fun f => f x) hEq
    simpa [δ] using! congrArg (fun f => f.right) hδ
