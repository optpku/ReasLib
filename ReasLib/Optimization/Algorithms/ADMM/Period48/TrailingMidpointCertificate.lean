/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.Period48.MidpointCertificate
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRow48
public import ReasLib.Optimization.Algorithms.ADMM.Period48.MidpointRow49
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row50
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row51
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row52
public import ReasLib.Optimization.Algorithms.ADMM.Period48.MidpointRows.Row53
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row54
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRow55
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row56
public import ReasLib.Optimization.Algorithms.ADMM.Period48.MidpointRows.Row57
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row58
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row59
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row60
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row61
public import ReasLib.Optimization.Algorithms.ADMM.Period48.MidpointRows.Row62
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row63
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row64
public import ReasLib.Optimization.Algorithms.ADMM.Period48.MidpointRows.Row65
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row66
public import ReasLib.Optimization.Algorithms.ADMM.Period48.MidpointRows.Row67
public import ReasLib.Optimization.Algorithms.ADMM.Period48.MidpointRows.Row68
public import ReasLib.Optimization.Algorithms.ADMM.Period48.MidpointRows.Row69
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row70
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row71
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row72
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row73
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row74
public import ReasLib.Optimization.Algorithms.ADMM.Period48.MidpointRows.Row75
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row76
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row77
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row78
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row79
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row80
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row81
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row82
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row83
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row84
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row85
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row86
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row87
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row88
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row89
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row90
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row91
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row92
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row93
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row94
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingRows.Row95

/-!
# Verification of the recorded elimination midpoint

After 48 fraction-free steps on `2K - I₉₆`, the row certificates verify
the three trailing groups of 16 rows against the recorded midpoint matrix.
The rows whose entries have already stopped changing are verified separately.
Together these identities give equality of the full matrices, allowing the
remaining elimination to start from the recorded midpoint.
-/

public section

namespace ConsensusADMM.Period48.FractionFree

/-- After forty-eight fraction-free steps from pivot zero, rows 48 through 63 of the elimination matrix agree with the recorded midpoint. -/
theorem stageMidBlockFourth_checked :
    List.ofFn (fun k : Fin 16 => fun j : Fin 96 =>
        (runFromAt 0 j0 48).1 ⟨k.val + 48, by omega⟩ j) =
      List.ofFn (fun k : Fin 16 => fun j : Fin 96 =>
        stageMid ⟨k.val + 48, by omega⟩ j) := by
  apply List.ofFn_inj.mpr
  funext k
  fin_cases k
  · exact _root_.ConsensusADMM.Period48.FractionFree.stageMid_row48_eq
  · exact _root_.ConsensusADMM.Period48.FractionFree.stageMidRow49_checked
  · exact _root_.ConsensusADMM.Period48.FractionFree.TrailingCertificates.Row50.row_checked
  · exact _root_.ConsensusADMM.Period48.FractionFree.midpoint_row51
  · exact _root_.ConsensusADMM.Period48.FractionFree.midpoint_row52
  · exact _root_.ConsensusADMM.Period48.FractionFree.stageMidRow53_checked
  · exact _root_.ConsensusADMM.Period48.FractionFree.midpoint_row54
  · exact _root_.ConsensusADMM.Period48.FractionFree.stageMid_row55_checked
  · exact _root_.ConsensusADMM.Period48.FractionFree.TrailingCertificates.Row56.row_checked
  · exact _root_.ConsensusADMM.Period48.FractionFree.stageMidRow57_checked
  · exact _root_.ConsensusADMM.Period48.FractionFree.midpoint_row58
  · exact _root_.ConsensusADMM.Period48.FractionFree.TrailingCertificates.Row59.row_checked
  · exact _root_.ConsensusADMM.Period48.FractionFree.midpoint_row60
  · exact _root_.ConsensusADMM.Period48.FractionFree.midpoint_row61
  · exact _root_.ConsensusADMM.Period48.FractionFree.stageMidRow62_checked
  · exact _root_.ConsensusADMM.Period48.FractionFree.midpoint_row63

/-- The literal row certificates show that after forty-eight fraction-free steps from
offset zero on `j0`, rows 64 through 79 agree with the recorded midpoint `stageMid`. -/
theorem stageMidBlockFifth_checked :
    List.ofFn (fun k : Fin 16 => fun j : Fin 96 =>
        (runFromAt 0 j0 48).1 ⟨k.val + 64, by omega⟩ j) =
      List.ofFn (fun k : Fin 16 => fun j : Fin 96 =>
        stageMid ⟨k.val + 64, by omega⟩ j) := by
  apply List.ofFn_inj.mpr
  funext k
  fin_cases k
  · exact _root_.ConsensusADMM.Period48.FractionFree.midpoint_row64
  · exact _root_.ConsensusADMM.Period48.FractionFree.TrailingCertificates.Row65.row_checked
  · exact _root_.ConsensusADMM.Period48.FractionFree.midpoint_row66
  · exact _root_.ConsensusADMM.Period48.FractionFree.stageMidRow67_checked
  · exact _root_.ConsensusADMM.Period48.FractionFree.TrailingCertificates.Row68.row_checked
  · exact _root_.ConsensusADMM.Period48.FractionFree.TrailingCertificates.Row69.row_checked
  · exact _root_.ConsensusADMM.Period48.FractionFree.midpoint_row70
  · exact _root_.ConsensusADMM.Period48.FractionFree.midpoint_row71
  · exact _root_.ConsensusADMM.Period48.FractionFree.midpoint_row72
  · exact _root_.ConsensusADMM.Period48.FractionFree.midpoint_row73
  · exact _root_.ConsensusADMM.Period48.FractionFree.midpoint_row74
  · exact _root_.ConsensusADMM.Period48.FractionFree.midpoint_row75
  · exact _root_.ConsensusADMM.Period48.FractionFree.midpoint_row76
  · exact _root_.ConsensusADMM.Period48.FractionFree.midpoint_row77
  · exact _root_.ConsensusADMM.Period48.FractionFree.midpoint_row78
  · exact _root_.ConsensusADMM.Period48.FractionFree.TrailingCertificates.Row79.row_checked

/-- The literal row certificates identify rows 80 through 95 of the matrix reached after
forty-eight fraction-free elimination steps on `j0` starting at pivot zero with
the corresponding rows of the recorded midpoint `stageMid`. -/
theorem stageMid_rows80_95 :
    List.ofFn (fun k : Fin 16 => fun j : Fin 96 =>
        (runFromAt 0 j0 48).1 ⟨k.val + 80, by omega⟩ j) =
      List.ofFn (fun k : Fin 16 => fun j : Fin 96 =>
        stageMid ⟨k.val + 80, by omega⟩ j) := by
  apply List.ofFn_inj.mpr
  funext k
  fin_cases k
  · exact TrailingCertificates.Row80.row_checked
  · exact midpoint_row81
  · exact midpoint_row82
  · exact TrailingCertificates.Row83.row_checked
  · exact midpoint_row84
  · exact midpoint_row85
  · exact midpoint_row86
  · exact midpoint_row87
  · exact midpoint_row88
  · exact midpoint_row89
  · exact midpoint_row90
  · exact midpoint_row91
  · exact midpoint_row92
  · exact midpoint_row93
  · exact midpoint_row94
  · exact midpoint_row95

/-- Row `16 * c + k` of the matrix reached after forty-eight elimination steps is the
corresponding row of the recorded intermediate stage. -/
lemma stageMidRow (c : Fin 6) (k : Fin 16) :
    (fun j : Fin 96 => (runFromAt 0 j0 48).1 ⟨k.val + 16 * c.val, by omega⟩ j) =
      (fun j : Fin 96 => stageMid ⟨k.val + 16 * c.val, by omega⟩ j) := by
  -- Read the row off the kernel-checked block of sixteen rows containing it.
  fin_cases c
  · exact congrFun (List.ofFn_inj.mp stageMidBlockFst_checked) k
  · exact congrFun (List.ofFn_inj.mp stageMidBlockSnd_checked) k
  · exact congrFun (List.ofFn_inj.mp stageMidBlockThird_checked) k
  · exact congrFun (List.ofFn_inj.mp stageMidBlockFourth_checked) k
  · exact congrFun (List.ofFn_inj.mp stageMidBlockFifth_checked) k
  · exact congrFun (List.ofFn_inj.mp stageMid_rows80_95) k

/-- The matrix reached after the first forty-eight elimination steps is the recorded
intermediate stage. -/
lemma stageMid_eq : (runFromAt 0 j0 48).1 = stageMid := by
  -- Decompose an arbitrary row index into its block of sixteen rows and its position in
  -- that block, and read the corresponding row comparison off `stageMidRow`.
  funext i j
  have hdecomp : i = (⟨i.val % 16 + 16 * (i.val / 16), by omega⟩ : Fin 96) :=
    Fin.ext (Nat.mod_add_div i.val 16).symm
  rw [hdecomp]
  exact congrFun (stageMidRow ⟨i.val / 16, by omega⟩ ⟨i.val % 16, by omega⟩) j

end ConsensusADMM.Period48.FractionFree
