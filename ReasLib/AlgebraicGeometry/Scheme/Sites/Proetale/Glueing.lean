/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.SmallToBig
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Glueing sheaves on small pro-étale sites

A sheaf on the big pro-étale site of a scheme determines a sheaf on the small
pro-étale site of every scheme over the base. This module packages the
compatible systems obtained in this way and their componentwise morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt.SmallGlueing

variable {S : Scheme.{u}}

namespace Object

end Object

namespace Hom

end Hom

namespace Object

end Object

end AlgebraicGeometry.Scheme.ProEt.SmallGlueing
