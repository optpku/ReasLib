/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Topology.Valuation
import StacksCheckRecall

@[expose] public section

/- Lemma 26.20.4 (1): a scheme specialization is realized by the generic and closed points of the
spectrum of a valuation ring. -/

/- Lemma 26.20.4 (2): the realization can use a prescribed extension of the residue field of the
general point as its fraction field. -/

#check _root_.Specializes.ValuationRealization
#check _root_.Specializes.ValuationRealization.cast

#check _root_.Specializes.ValuationRealization.residueFieldMap
#check _root_.Specializes.ValuationRealization.genericSq
#check _root_.Specializes.ValuationRealization.genericMap

