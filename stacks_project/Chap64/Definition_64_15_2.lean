/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Trace.GroupAlgebra
import StacksCheckRecall

universe u v w

open scoped MonoidAlgebra Ring

/- Definition 64.15.2: for an endomorphism f of a finite projective left Λ[G]-module P,
the G-trace is Tr_Λ^G(f; P) := ε(Tr_{Λ[G]}(f; P)) in Λ♮, where ε : (Λ[G])♮ → Λ♮ is
induced by the identity-coefficient map. -/

