(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun W () Real)
(declare-fun Y () Real)
(assert
 (> W 0.0))
(assert
 (>= Y 0.0))
(assert
 (<= W (* (+ 2.0 (* 110.0 (/ 1.0 1606938044258990275541962092341162602522202993782792835301376.0))) Y)))
(assert
 (let (($x724 (not (< Y (* (/ 9.0 20.0) W)))))
(not $x724)))
(check-sat)
