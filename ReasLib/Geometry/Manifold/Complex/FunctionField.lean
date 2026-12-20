/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Geometry.Manifold.Complex.CompactRiemannSurface
public import ReasLib.Geometry.Manifold.Complex.MeromorphicFunctionField
public import ReasLib.Geometry.Manifold.Complex.MeromorphicFunctionField.Pullback
public import ReasLib.FieldTheory.Extension.Category
public import ReasLib.FieldTheory.Transcendence.OneVariable
public import Mathlib.CategoryTheory.Equivalence

@[expose] public section

/-!
# Function Fields of Compact Riemann Surfaces

This module connects the meromorphic function field of a compact Riemann surface to the generic
transcendence-degree-one API in `FieldExtension`.
-/

open scoped IntermediateField Manifold MeromorphicFunctionField
open IntermediateField
open IntermediateField.AdjoinSimple
open CategoryTheory Opposite

universe u

namespace CompactRiemannSurface

namespace FunctionField

/-- A nonconstant meromorphic function on a compact Riemann surface is transcendental over
`ℂ`. -/
theorem transcendentalOfNotMemRange
    {X : CompactRiemannSurface.{u}} {f : ℂ(X)}
    (hf : f ∉ Set.range (algebraMap ℂ (ℂ(X)))) :
    Transcendental ℂ f := by
  change ¬ IsAlgebraic ℂ f
  intro hf_alg
  have hbot : (ℂ⟮f⟯ : IntermediateField ℂ (ℂ(X))) = ⊥ := by
    -- Local instance justification (proof-local temporary data): the algebraic simple extension
    -- is used with the algebraically closed constant field only in this contradiction.
    letI : Algebra.IsAlgebraic ℂ ℂ⟮f⟯ := isAlgebraic_adjoin_simple hf_alg.isIntegral
    simpa using eq_bot_of_isAlgClosed_of_isAlgebraic (ℂ⟮f⟯ : IntermediateField ℂ (ℂ(X)))
  exact hf <| mem_bot.mp <| adjoin_simple_eq_bot_iff.mp hbot

/-- A degree-one function field has a nonconstant meromorphic generator over which it is
algebraic. -/
lemma existsGeneratorOfTrdegEqOne
    {X : CompactRiemannSurface.{u}} (htrdeg : Algebra.trdeg ℂ (ℂ(X)) = 1) :
    ∃ f : ℂ(X), f ∉ Set.range (algebraMap ℂ (ℂ(X))) ∧
      Algebra.IsAlgebraic ℂ⟮f⟯ (ℂ(X)) := by
  obtain ⟨f, hf_nonconst⟩ :=
    FieldExtension.existsNotMemRangeAlgebraMapOfTrdegEqOne htrdeg
  exact ⟨f, hf_nonconst,
    FieldExtension.isAlgebraicAdjoinSimpleOfTranscendentalOfTrdegEqOne
      (transcendentalOfNotMemRange hf_nonconst) htrdeg⟩

/-- A nonconstant meromorphic generator algebraically cofinal in a function field forces that
function field to have transcendence degree one. -/
lemma trdegEqOneOfExistsGenerator
    {X : CompactRiemannSurface.{u}}
    (hgen : ∃ f : ℂ(X), f ∉ Set.range (algebraMap ℂ (ℂ(X))) ∧
      Algebra.IsAlgebraic ℂ⟮f⟯ (ℂ(X))) :
    Algebra.trdeg ℂ (ℂ(X)) = 1 := by
  obtain ⟨f, hf_nonconst, hf_alg⟩ := hgen
  have hf_trans : Transcendental ℂ f :=
    transcendentalOfNotMemRange hf_nonconst
  simpa using
    FieldExtension.trdegEqOneOfTranscendentalIsAlgebraicOverAdjoinSimple
      (K := ℂ(X)) hf_trans hf_alg

end FunctionField

end CompactRiemannSurface
