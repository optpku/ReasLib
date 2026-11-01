import Lean
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap10.Algorithm_10_65
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap10.Lemma_10_61
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap10.Proposition_10_59
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap13.Assumption_13_18
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap13.Lemma_13_19.SimplexWeights

/- Private compiler names with numeric or quoted components are exposed here
through ordinary definitions and proved theorem adapters. -/

open Lean Elab Command in
run_cmd do
  let original := Lean.Name.str (Lean.Name.num (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.anonymous) "_private") "Books") "FirstOrderMethodsOptimization_Beck_2017") "MergeRecovery") "Chap13") "Assumption_13_18") 0) "termΩ_1"
  let info ← getConstInfo original
  let value := mkConst original (info.levelParams.map Level.param)
  let .defnInfo definition := info | throwError "expected a definition adapter"
  liftCoreM <| addAndCompile <| .defnDecl {
    name := `BranchMergeRecovery.d0a10e139a7f02b29d716, levelParams := info.levelParams, type := info.type, value := value,
    hints := .abbrev, safety := definition.safety }

open Lean Elab Command in
run_cmd do
  let original := Lean.Name.str (Lean.Name.num (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.anonymous) "_private") "Books") "FirstOrderMethodsOptimization_Beck_2017") "MergeRecovery") "Chap10") "Lemma_10_61") 0) "_aux_Books_FirstOrderMethodsOptimization_Beck_2017_MergeRecovery_Chap10_Lemma_10_61___macroRules__private_Books_FirstOrderMethodsOptimization_Beck_2017_MergeRecovery_Chap10_Lemma_10_61_0_termΛ[_]_1"
  let info ← getConstInfo original
  let value := mkConst original (info.levelParams.map Level.param)
  let .defnInfo definition := info | throwError "expected a definition adapter"
  liftCoreM <| addAndCompile <| .defnDecl {
    name := `BranchMergeRecovery.d0f78b70f117cf6c39ea5, levelParams := info.levelParams, type := info.type, value := value,
    hints := .abbrev, safety := definition.safety }

open Lean Elab Command in
run_cmd do
  let original := Lean.Name.str (Lean.Name.num (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.anonymous) "_private") "Books") "FirstOrderMethodsOptimization_Beck_2017") "MergeRecovery") "Chap10") "Proposition_10_59") 0) "_aux_Books_FirstOrderMethodsOptimization_Beck_2017_MergeRecovery_Chap10_Proposition_10_59___macroRules__private_Books_FirstOrderMethodsOptimization_Beck_2017_MergeRecovery_Chap10_Proposition_10_59_0_termΛ[_]_1"
  let info ← getConstInfo original
  let value := mkConst original (info.levelParams.map Level.param)
  let .defnInfo definition := info | throwError "expected a definition adapter"
  liftCoreM <| addAndCompile <| .defnDecl {
    name := `BranchMergeRecovery.d2641bf1285cfaa84801c, levelParams := info.levelParams, type := info.type, value := value,
    hints := .abbrev, safety := definition.safety }

open Lean Elab Command in
run_cmd do
  let original := Lean.Name.str (Lean.Name.num (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.anonymous) "_private") "Books") "FirstOrderMethodsOptimization_Beck_2017") "MergeRecovery") "Chap10") "Algorithm_10_65") 0) "termX[_]"
  let info ← getConstInfo original
  let value := mkConst original (info.levelParams.map Level.param)
  let .defnInfo definition := info | throwError "expected a definition adapter"
  liftCoreM <| addAndCompile <| .defnDecl {
    name := `BranchMergeRecovery.d70c236415f9831d69852, levelParams := info.levelParams, type := info.type, value := value,
    hints := .abbrev, safety := definition.safety }

open Lean Elab Command in
run_cmd do
  let original := Lean.Name.str (Lean.Name.num (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.anonymous) "_private") "Books") "FirstOrderMethodsOptimization_Beck_2017") "MergeRecovery") "Chap13") "Assumption_13_18") 0) "_aux_Books_FirstOrderMethodsOptimization_Beck_2017_MergeRecovery_Chap13_Assumption_13_18___macroRules__private_Books_FirstOrderMethodsOptimization_Beck_2017_MergeRecovery_Chap13_Assumption_13_18_0_termΩ_1_1"
  let info ← getConstInfo original
  let value := mkConst original (info.levelParams.map Level.param)
  let .defnInfo definition := info | throwError "expected a definition adapter"
  liftCoreM <| addAndCompile <| .defnDecl {
    name := `BranchMergeRecovery.d772c79248e585fb3934c, levelParams := info.levelParams, type := info.type, value := value,
    hints := .abbrev, safety := definition.safety }

open Lean Elab Command in
run_cmd do
  let original := Lean.Name.str (Lean.Name.num (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.anonymous) "_private") "Books") "FirstOrderMethodsOptimization_Beck_2017") "MergeRecovery") "Chap13") "Lemma_13_19") "SimplexWeights") 0) "_aux_Books_FirstOrderMethodsOptimization_Beck_2017_MergeRecovery_Chap13_Lemma_13_19_SimplexWeights___macroRules__private_Books_FirstOrderMethodsOptimization_Beck_2017_MergeRecovery_Chap13_Lemma_13_19_SimplexWeights_0_termW[_]_1"
  let info ← getConstInfo original
  let value := mkConst original (info.levelParams.map Level.param)
  let .defnInfo definition := info | throwError "expected a definition adapter"
  liftCoreM <| addAndCompile <| .defnDecl {
    name := `BranchMergeRecovery.d8705ef9565c45f15c127, levelParams := info.levelParams, type := info.type, value := value,
    hints := .abbrev, safety := definition.safety }

open Lean Elab Command in
run_cmd do
  let original := Lean.Name.str (Lean.Name.num (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.anonymous) "_private") "Books") "FirstOrderMethodsOptimization_Beck_2017") "MergeRecovery") "Chap10") "Algorithm_10_65") 0) "_aux_Books_FirstOrderMethodsOptimization_Beck_2017_MergeRecovery_Chap10_Algorithm_10_65___macroRules__private_Books_FirstOrderMethodsOptimization_Beck_2017_MergeRecovery_Chap10_Algorithm_10_65_0_termX[_]_1"
  let info ← getConstInfo original
  let value := mkConst original (info.levelParams.map Level.param)
  let .defnInfo definition := info | throwError "expected a definition adapter"
  liftCoreM <| addAndCompile <| .defnDecl {
    name := `BranchMergeRecovery.d95aca2843a8429599a8b, levelParams := info.levelParams, type := info.type, value := value,
    hints := .abbrev, safety := definition.safety }

open Lean Elab Command in
run_cmd do
  let original := Lean.Name.str (Lean.Name.num (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.anonymous) "_private") "Books") "FirstOrderMethodsOptimization_Beck_2017") "MergeRecovery") "Chap10") "Lemma_10_61") 0) "termΛ[_]"
  let info ← getConstInfo original
  let value := mkConst original (info.levelParams.map Level.param)
  let .defnInfo definition := info | throwError "expected a definition adapter"
  liftCoreM <| addAndCompile <| .defnDecl {
    name := `BranchMergeRecovery.d9a24a33644afdd9806f1, levelParams := info.levelParams, type := info.type, value := value,
    hints := .abbrev, safety := definition.safety }

open Lean Elab Command in
run_cmd do
  let original := Lean.Name.str (Lean.Name.num (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.anonymous) "_private") "Books") "FirstOrderMethodsOptimization_Beck_2017") "MergeRecovery") "Chap10") "Proposition_10_59") 0) "termΛ[_]"
  let info ← getConstInfo original
  let value := mkConst original (info.levelParams.map Level.param)
  let .defnInfo definition := info | throwError "expected a definition adapter"
  liftCoreM <| addAndCompile <| .defnDecl {
    name := `BranchMergeRecovery.da9dd9174aecdbf76f936, levelParams := info.levelParams, type := info.type, value := value,
    hints := .abbrev, safety := definition.safety }

open Lean Elab Command in
run_cmd do
  let original := Lean.Name.str (Lean.Name.num (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.anonymous) "_private") "Books") "FirstOrderMethodsOptimization_Beck_2017") "MergeRecovery") "Chap13") "Assumption_13_18") 0) "_aux_Books_FirstOrderMethodsOptimization_Beck_2017_MergeRecovery_Chap13_Assumption_13_18___macroRules__private_Books_FirstOrderMethodsOptimization_Beck_2017_MergeRecovery_Chap13_Assumption_13_18_0_termΩ_1"
  let info ← getConstInfo original
  let value := mkConst original (info.levelParams.map Level.param)
  let .defnInfo definition := info | throwError "expected a definition adapter"
  liftCoreM <| addAndCompile <| .defnDecl {
    name := `BranchMergeRecovery.db6ff946578ed7d7bdaae, levelParams := info.levelParams, type := info.type, value := value,
    hints := .abbrev, safety := definition.safety }

open Lean Elab Command in
run_cmd do
  let original := Lean.Name.str (Lean.Name.num (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.anonymous) "_private") "Books") "FirstOrderMethodsOptimization_Beck_2017") "MergeRecovery") "Chap13") "Lemma_13_19") "SimplexWeights") 0) "termW[_]"
  let info ← getConstInfo original
  let value := mkConst original (info.levelParams.map Level.param)
  let .defnInfo definition := info | throwError "expected a definition adapter"
  liftCoreM <| addAndCompile <| .defnDecl {
    name := `BranchMergeRecovery.dcbc30e8ed09417b0bda2, levelParams := info.levelParams, type := info.type, value := value,
    hints := .abbrev, safety := definition.safety }

open Lean Elab Command in
run_cmd do
  let original := Lean.Name.str (Lean.Name.num (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.anonymous) "_private") "Books") "FirstOrderMethodsOptimization_Beck_2017") "MergeRecovery") "Chap13") "Assumption_13_18") 0) "termΩ"
  let info ← getConstInfo original
  let value := mkConst original (info.levelParams.map Level.param)
  let .defnInfo definition := info | throwError "expected a definition adapter"
  liftCoreM <| addAndCompile <| .defnDecl {
    name := `BranchMergeRecovery.deb98d67d4766e6fb7bac, levelParams := info.levelParams, type := info.type, value := value,
    hints := .abbrev, safety := definition.safety }

