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
 (let ((?x1045 (* (* (* (* lambda lambda) lambda) lambda) lambda)))
 (let ((?x1046 (* ?x1045 lambda)))
 (= g ?x1046))))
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
 (let ((?x1035 (- K C0)))
 (= ?x1035 ?x1026))))
(assert
 (let ((?x1035 (- K C0)))
 (< ?x1035 (* g K))))
(assert
 (let ((?x1045 (* (* (* (* lambda lambda) lambda) lambda) lambda)))
(let (($x424 (and (> growth 0.0) (<= K (* 3.0 growth)) (<= duration (* (* 3.0 ?x1045) growth)) (<= (+ excess slack) (* (* 3.0 (* ?x1045 lambda)) growth)) (<= (- K0 C0) (* (* 6.0 ?x1045) growth)) (<= (- (* 2.0 growth) C0) (* (* 12.0 ?x1045) growth)))))
(not $x424))))
(check-sat)
