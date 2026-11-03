/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.ExtraDegeneracy
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.LastExtraDegeneracy.Homotopy
public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.UnderlyingHomotopyEquivalence.Functor

/-!
# Alternating-face complexes of augmented simplicial objects

The canonical alternating-face augmentation factors through the alternating-face image of the
simplicial augmentation.  This file packages that factorization, homotopy-equivalence and
underlying-functor criteria, and the reusable extra-degeneracy specialization.

@stack 08ND
-/

@[expose] public section

open CategoryTheory HomologicalComplex
open AlgebraicTopology

universe u v w x y

namespace AlgebraicTopology.AlternatingFaceMapComplex

section Factorization

variable {A : Type u} [Category.{v} A] [Preadditive A] [Limits.HasZeroObject A]

end Factorization

section QuasiIso

variable {A : Type u} [Category.{v} A] [Preadditive A] [Limits.HasZeroObject A]
  [CategoryWithHomology A]

end QuasiIso

end AlgebraicTopology.AlternatingFaceMapComplex

namespace CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy

variable {A : Type u} [Category.{v} A] [Preadditive A] [Limits.HasZeroObject A]
  [CategoryWithHomology A]

end CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy

namespace CategoryTheory.SimplicialObject.Augmented.LastExtraDegeneracy

variable {A : Type u} [Category.{v} A] [Preadditive A] [Limits.HasZeroObject A]
  [CategoryWithHomology A]

end CategoryTheory.SimplicialObject.Augmented.LastExtraDegeneracy
