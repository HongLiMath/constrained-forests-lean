(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun m () Real)
(declare-fun d0 () Real)
(declare-fun step () Real)
(declare-fun drift () Real)
(declare-fun loss () Real)
(declare-fun v () Real)
(assert
 (> m 0.0))
(assert
 (> d0 0.0))
(assert
 (= (* (* 16.0 m) step) d0))
(assert
 (>= drift d0))
(assert
 (let ((?x494 (* 16.0 m)))
 (<= loss ?x494)))
(assert
 (<= v (+ (* (* (- 2.0) step) drift) (* (* step step) loss))))
(assert
 (let (($x800 (<= (* (* 16.0 m) v) (- (* d0 d0)))))
(not $x800)))
(check-sat)
