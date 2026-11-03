/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteType
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
import StacksCheckRecall

/-!
# Lemma 17.9.3

Finite-type closure is an API of sheaves of modules on an arbitrary site, not
an artifact of the ringed-space presentation used in the source.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

/- Lemma 17.9.3 (01B7) (1): the image of a morphism from a finite-type sheaf of modules is finite
type. This is the generic `SheafOfModules` image-closure theorem. -/

/- Lemma 17.9.3 (01B7) (2): the middle term of a short exact sequence is finite type when its
outer terms are finite type. This is the generic `SheafOfModules` extension-closure theorem. -/

