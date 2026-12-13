import ExactCode
import Scale7x0
namespace RecordPacking.Pratt
open Thin
set_option maxHeartbeats 7000000
set_option maxRecDepth 22000

theorem hit699999 : Checked 8 (699999,0xd010000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) :=
  checked [
    (.mul 2 4 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) (.mul 7 3 3 (.mul 2 1 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) .one)) (.mul 17 1 3 (.mul 2 4 2 .one .one) (.mul 41 1 6 (.mul 2 3 2 .one (.mul 5 1 2 (.mul 2 2 2 .one .one) .one)) (.mul 61 1 2 (.mul 2 2 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) (.mul 5 1 2 (.mul 2 2 2 .one .one) .one))) .one)))))),
    (.mul 2 2 2 .one (.mul 174999997 1 2 (.mul 2 2 2 .one (.mul 3 2 2 (.mul 2 1 2 .one .one) (.mul 4861111 1 3 (.mul 2 1 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) (.mul 5 1 2 (.mul 2 2 2 .one .one) (.mul 31 1 3 (.mul 2 1 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) (.mul 5 1 2 (.mul 2 2 2 .one .one) .one))) (.mul 5227 1 2 (.mul 2 1 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) (.mul 13 1 2 (.mul 2 2 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) .one)) (.mul 67 1 2 (.mul 2 1 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) (.mul 11 1 2 (.mul 2 1 2 .one (.mul 5 1 2 (.mul 2 2 2 .one .one) .one)) .one))) .one)))) .one))))) .one))) .one)),
    (.mul 2 2 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) (.mul 58333333 1 2 (.mul 2 2 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) (.mul 4861111 1 3 (.mul 2 1 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) (.mul 5 1 2 (.mul 2 2 2 .one .one) (.mul 31 1 3 (.mul 2 1 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) (.mul 5 1 2 (.mul 2 2 2 .one .one) .one))) (.mul 5227 1 2 (.mul 2 1 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) (.mul 13 1 2 (.mul 2 2 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) .one)) (.mul 67 1 2 (.mul 2 1 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) (.mul 11 1 2 (.mul 2 1 2 .one (.mul 5 1 2 (.mul 2 2 2 .one .one) .one)) .one))) .one)))) .one))))) .one))) .one))),
    (.mul 2 1 2 .one (.mul 349999999 1 3 (.mul 2 1 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) (.mul 58333333 1 2 (.mul 2 2 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) (.mul 4861111 1 3 (.mul 2 1 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) (.mul 5 1 2 (.mul 2 2 2 .one .one) (.mul 31 1 3 (.mul 2 1 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) (.mul 5 1 2 (.mul 2 2 2 .one .one) .one))) (.mul 5227 1 2 (.mul 2 1 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) (.mul 13 1 2 (.mul 2 2 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) .one)) (.mul 67 1 2 (.mul 2 1 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) (.mul 11 1 2 (.mul 2 1 2 .one (.mul 5 1 2 (.mul 2 2 2 .one .one) .one)) .one))) .one)))) .one))))) .one))) .one))) .one)),
    (.mul 3 1 2 (.mul 2 1 2 .one .one) (.mul 29 1 2 (.mul 2 2 2 .one (.mul 7 1 3 (.mul 2 1 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) .one)) .one)) (.mul 47 1 5 (.mul 2 1 2 .one (.mul 23 1 5 (.mul 2 1 2 .one (.mul 11 1 2 (.mul 2 1 2 .one (.mul 5 1 2 (.mul 2 2 2 .one .one) .one)) .one)) .one)) (.mul 193 1 5 (.mul 2 6 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) .one)) (.mul 887 1 5 (.mul 2 1 2 .one (.mul 443 1 2 (.mul 2 1 2 .one (.mul 13 1 2 (.mul 2 2 2 .one (.mul 3 1 2 (.mul 2 1 2 .one .one) .one)) (.mul 17 1 3 (.mul 2 4 2 .one .one) .one))) .one)) .one)))))] (by decide +kernel)

theorem all7 : Complete 8 roster7 :=
  push hit699999 (empty 8)
#print axioms all7
end RecordPacking.Pratt
