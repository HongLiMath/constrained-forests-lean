(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun g () Real)
(declare-fun p () Real)
(declare-fun next_potential () Real)
(declare-fun C0 () Real)
(declare-fun aggregate_surcharge () Real)
(declare-fun A0 () Real)
(assert
 (>= g 0.0))
(assert
 (>= (/ 1.0 10.0) g))
(assert
 (>= p 0.0))
(assert
 (>= next_potential 0.0))
(assert
 (<= C0 (* (- 1.0 g) (- p next_potential))))
(assert
 (<= A0 (- (* (- 1.0 g) next_potential) aggregate_surcharge)))
(assert
 (let (($x457 (<= (+ (+ C0 aggregate_surcharge) A0) (* (- 1.0 g) p))))
(not $x457)))
(check-sat)
