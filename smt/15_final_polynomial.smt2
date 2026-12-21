(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun g () Real)
(assert
 (> g 0.0))
(assert
 (>= (/ 1.0 10.0) g))
(assert
 (let ((?x457 (* 2.0 (* (* (* (* (* (* (* g g) g) g) g) g) g) g))))
(let ((?x469 (* (* (* 2.0 (- 1.0 g)) (+ 1.0 ?x457)) (* (+ 1.0 (/ g 10.0)) (+ 1.0 (/ g 10.0))))))
(let (($x364 (<= ?x469 (- 2.0 g))))
(not $x364)))))
(check-sat)
