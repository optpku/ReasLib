/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.FormalBranches.Multiplicity
import StacksCheckRecall

/-!
# Multiplicity of a formal branch

The multiplicity of a formal branch of an algebraic stack through a finite-type
field-valued point is the multiplicity of the corresponding irreducible component
of the spectrum of any versal ring at that point.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

/- Definition 107.4.3: the multiplicity of a formal branch is computed from any
marked versal representative. -/

