/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module.SpacePushforward
import StacksCheckRecall

/-!
# 96.10.3.1

Restriction of the CFG étale pushforward of a sheaf on `S_F` to the small
étale site of `G` is canonically identified with the small étale pushforward
of the restricted sheaf.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Sheaf.InternalModule
universe u

/- 96.10.3.1 The identification compareBigSmall f ℱ is the canonical isomorphism
(f_* ℱ)|_{G_étale} = f_small,* (ℱ|_{F_étale}) of sheaves on G_étale, obtained by
comparing restriction along smallEtaleToGroupoids with sheafPushforwardType f.
When ℱ is an 𝒪-module the same identification is an isomorphism of 𝒪_G-modules. -/

