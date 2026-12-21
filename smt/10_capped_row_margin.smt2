(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun eta () Real)
(declare-fun capped () Real)
(declare-fun rhs () Real)
(declare-fun av () Real)
(assert
 (> eta 0.0))
(assert
 (let ((?x252 (- rhs capped)))
 (>= ?x252 1.0)))
(assert
 (let ((?x252 (- rhs capped)))
 (< (* (+ 1.0 eta) (- av capped)) ?x252)))
(assert
 (let (($x512 (>= (* (+ 1.0 eta) (- rhs av)) eta)))
(not $x512)))
(check-sat)
