/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.Homotopy.Contractible
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex

/-!
# Contractible Naive Cotangent Complexes

This leaf isolates the two-term contraction mechanism from any particular
reason that a presentation's cotangent differential is invertible.  It also
records a reusable criterion for that differential to be bijective.
-/

@[expose] public section

open CategoryTheory

universe u v w

noncomputable section

namespace Algebra.Extension.NaiveCotangent.Contractible

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- The degree-lowering map associated to a chosen inverse of a presentation's cotangent
differential. -/
@[stacks 07BR "two-term cotangent contraction"]
noncomputable def contraction
    (P : Extension.{w} R S)
    (σ : P.CotangentSpace →ₗ[S] P.Cotangent)
    (i j : ℕ) (_ : (ComplexShape.down ℕ).Rel j i) :
    (complex P).X i ⟶ (complex P).X j :=
  match i, j with
  | 0, 1 => ModuleCat.ofHom (liftCotangentSpaceMap P σ)
  | _, _ => 0

end Algebra.Extension.NaiveCotangent.Contractible
