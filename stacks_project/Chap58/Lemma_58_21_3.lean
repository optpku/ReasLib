/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.RegularLocal
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open scoped ENat

universe u

/- Source erratum for clause (2): a finite normal algebra can have components
supported at the closed point. For example, A → A × ResidueField A restricts to
the identity over the punctured spectrum but is not étale over Spec A. Thus the
unrestricted algebraic clause needs correction: Module.IsTorsionFree A B excludes
these components, as in the project's normal punctured-cover API. The corrected
clause below includes this hypothesis explicitly. -/

/- Lemma 58.21.3 (1): purity holds for a regular local ring of Krull dimension at
least two: every finite étale cover of its punctured spectrum extends over Spec A. -/

/- Lemma 58.21.3 (2): the corrected finite-normal algebra criterion, with the
torsion-free hypothesis excluding components supported at the closed point. -/

