(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun g () Real)
(declare-fun epsilon0 () Real)
(declare-fun N () Real)
(declare-fun invN () Real)
(assert
 (> g 0.0))
(assert
 (>= (/ 1.0 10.0) g))
(assert
 (> epsilon0 0.0))
(assert
 (let ((?x247 (* g g)))
 (<= epsilon0 ?x247)))
(assert
 (>= N 2.0))
(assert
 (= (* invN N) 1.0))
(assert
 (>= (* (* N g) g) 1.0))
(assert
 (let (($x464 (<= (* (* (* invN invN) invN) invN) (* (* (* (* (* (* (* g g) g) g) g) g) g) g))))
(not $x464)))
(check-sat)
