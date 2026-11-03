/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small
import StacksCheckRecall

open CategoryTheory
open AlgebraicGeometry

universe u

variable (S : Scheme.{u})

/- Definition 34.4.15: the inverse image for identity-base small-to-big étale
relocalization is the restriction functor from sheaves on the big étale site of `S` to sheaves
on the small étale site of `S`; its value on `𝓕` is denoted `𝓕|_{S_ét}`. -/

