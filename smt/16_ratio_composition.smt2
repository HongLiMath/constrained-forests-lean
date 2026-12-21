(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun opt () Real)
(declare-fun g () Real)
(declare-fun epsilon0 () Real)
(declare-fun budget () Real)
(declare-fun frac () Real)
(declare-fun cap () Real)
(declare-fun cost () Real)
(assert
 (>= opt 0.0))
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
 (<= budget (* (+ 1.0 (/ g 10.0)) opt)))
(assert
 (<= frac (* (+ 1.0 (/ g 10.0)) budget)))
(assert
 (let ((?x457 (* 2.0 (* (* (* (* (* (* (* g g) g) g) g) g) g) g))))
 (<= cap (* (* 2.0 (+ 1.0 ?x457)) frac))))
(assert
 (<= cost (* (- 1.0 g) cap)))
(assert
 (let (($x393 (<= cost (* (- 2.0 epsilon0) opt))))
(not $x393)))
(check-sat)
