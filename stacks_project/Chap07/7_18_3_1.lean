/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.Sites.Cofiltered.ColimitPullback

universe u

@[expose] public section

/- 7.18.3.1: in Situation 7.18.1, with u_i : C_i ⟶ C the cocone functor of
Lemma 7.18.2, for U_i in C_i and a sheaf F on C_i, the sheaf-pullback section
f_i⁻¹ F (u_i(U_i)) equals the filtered colimit of f_a⁻¹ F (u_a(U_i)) over
arrows a : j ⟶ i.

This is invertibility of ColimitPullback.comparison :
colimit (sectionDiagram S F X) ⟶
((stageCoconeFunctor i).sheafPullback (Type u) (stageTopology i)
colimitTopology).obj F evaluated at u_i(X). -/

