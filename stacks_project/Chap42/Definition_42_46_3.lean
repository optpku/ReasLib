/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.EnvelopeDescent

open CategoryTheory AlgebraicGeometry

universe u

/- Definition 42.46.3 (1): the Chern classes of a derived module are defined when an envelope
makes its derived pullback admit a locally bounded, termwise finite locally free representative. -/

/- Definition 42.46.3 (2): for a perfect derived module with defined Chern classes, `c(E)` is
the integral total Chern-class family characterized by restriction to every eligible envelope. -/

/- Definition 42.46.3 (3): for a perfect derived module with defined Chern classes, `ch(E)` is
the rational Chern-character family characterized by restriction to every eligible envelope. -/

/- Definition 42.46.3 (4): for a perfect derived module with defined Chern classes, `P_p(E)` is
the degree-`p` Newton class in the selected integral Newton-class family. -/

