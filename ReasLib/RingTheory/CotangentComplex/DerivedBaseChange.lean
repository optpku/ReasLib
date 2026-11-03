/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.Functoriality
public import ReasLib.AlgebraicGeometry.RingedSite.Cotangent.DerivedBaseChange

/-!
# Derived base change of cotangent complexes

A commutative square of rings gives a canonical comparison from derived scalar
extension of the cotangent complex to the cotangent complex over the new base.
This comparison is invertible when the square induces a derived-tensor
quasi-isomorphism.
-/

@[expose] public section

open CategoryTheory
open RingedSite.Cotangent.Functoriality

universe u

noncomputable section

namespace Algebra.CotangentComplex

variable {A B A' B' : CommRingCat.{u}}
variable {α : A ⟶ B} {ρ : A ⟶ A'} {β : A' ⟶ B'} {φ : B ⟶ B'}

end Algebra.CotangentComplex
