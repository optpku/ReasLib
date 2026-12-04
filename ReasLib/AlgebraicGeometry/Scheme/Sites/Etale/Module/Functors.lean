/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.RingedTopos
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small
public import ReasLib.CategoryTheory.Sites.AlmostCocontinuous.Exactness
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-!
# Functors on étale sheaves of modules

This module collects the small and big étale sites, base change on the
small site, and the morphism of ringed topoi relating the two sites. It also
re-exports continuous pushforward of sheaves of modules and the exactness
framework for almost cocontinuous functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.Etale.Small
open AlgebraicGeometry.Scheme.Etale.SmallToBig
open AlgebraicGeometry.StandardTopology.Big

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Etale.Module

variable {S T : Scheme.{u}}

end AlgebraicGeometry.Scheme.Etale.Module

end
