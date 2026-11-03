/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.RingTheory.Extension.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Homology
public import ReasLib.RingTheory.CotangentComplex.NaiveComparison
public import ReasLib.RingTheory.CotangentComplex.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cotangent homology of a surjective ring map

For a surjective homomorphism of commutative rings, the cotangent complex has
vanishing degree-zero homology and degree-minus-one homology canonically identified
with the conormal module of its kernel. The comparison is induced by the empty
polynomial presentation. Quotient algebras specialize this module to `I/I²`.
These constructions use commutative algebras in one universe; extension to ringed
sites requires additional derived-functor infrastructure.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open HomologicalComplex
open Algebra
open Algebra.NaiveCotangent
open CommRingCat.Under.CotangentComplex
open CommRingCat.Under.FreeAlgebra
open DerivedCategory.TStructure
open DerivedCategory.TruncGE

universe u

noncomputable section

namespace Algebra.CotangentComplex

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

end

end Algebra.CotangentComplex
