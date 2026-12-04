/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Pushout.AdmissibleSpan
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.StructureSheaf

/-!
# Admissible spans and the structure sheaf of a pushout

This module collects the theory of admissible spans of schemes and the sectionwise
pullback condition on a commutative square. The condition expresses the ring of sections
on each open of the proposed pushout as the fiber product of the section rings on its
inverse images in the span.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Pushout.IsAdmissibleSpan

end AlgebraicGeometry.Scheme.Pushout.IsAdmissibleSpan
