(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun K () Real)
(declare-fun C0 () Real)
(declare-fun K0 () Real)
(declare-fun duration () Real)
(declare-fun growth () Real)
(declare-fun lambda () Real)
(declare-fun g () Real)
(declare-fun r () Real)
(declare-fun excess () Real)
(declare-fun slack () Real)
(assert
 (> K 0.0))
(assert
 (>= C0 0.0))
(assert
 (<= C0 K0))
(assert
 (= K0 (- (* 2.0 growth) (* 2.0 duration))))
(assert
 (>= duration 0.0))
(assert
 (> lambda 0.0))
(assert
 (>= (/ 1.0 10.0) lambda))
(assert
 (let ((?x1046 (* (* (* (* (* lambda lambda) lambda) lambda) lambda) lambda)))
 (= g ?x1046)))
(assert
 (>= r 0.0))
(assert
 (<= r (- 2.0 lambda)))
(assert
 (>= excess 0.0))
(assert
 (>= slack 0.0))
(assert
 (let ((?x1026 (+ (+ (+ (* (- 2.0 r) duration) excess) slack) (* (- 1.0 (/ r 2.0)) (- K0 C0)))))
 (= (- K C0) ?x1026)))
(assert
 (let (($x1028 (<= C0 K)))
(not $x1028)))
(check-sat)
