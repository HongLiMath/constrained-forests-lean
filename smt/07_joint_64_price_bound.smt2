(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun W () Real)
(declare-fun W0 () Real)
(declare-fun Fmin () Real)
(declare-fun pre () Real)
(declare-fun H () Real)
(declare-fun J () Real)
(declare-fun B () Real)
(declare-fun B_over_u () Real)
(declare-fun D () Real)
(declare-fun outside_63 () Real)
(declare-fun outside_62 () Real)
(declare-fun outside_61 () Real)
(declare-fun outside_60 () Real)
(declare-fun outside_59 () Real)
(declare-fun outside_58 () Real)
(declare-fun outside_57 () Real)
(declare-fun outside_56 () Real)
(declare-fun outside_55 () Real)
(declare-fun outside_54 () Real)
(declare-fun outside_53 () Real)
(declare-fun outside_52 () Real)
(declare-fun outside_51 () Real)
(declare-fun outside_50 () Real)
(declare-fun outside_49 () Real)
(declare-fun outside_48 () Real)
(declare-fun outside_47 () Real)
(declare-fun outside_46 () Real)
(declare-fun outside_45 () Real)
(declare-fun outside_44 () Real)
(declare-fun outside_43 () Real)
(declare-fun outside_42 () Real)
(declare-fun outside_41 () Real)
(declare-fun outside_40 () Real)
(declare-fun outside_39 () Real)
(declare-fun outside_38 () Real)
(declare-fun outside_37 () Real)
(declare-fun outside_36 () Real)
(declare-fun outside_35 () Real)
(declare-fun outside_34 () Real)
(declare-fun outside_33 () Real)
(declare-fun outside_32 () Real)
(declare-fun outside_31 () Real)
(declare-fun outside_30 () Real)
(declare-fun outside_29 () Real)
(declare-fun outside_28 () Real)
(declare-fun outside_27 () Real)
(declare-fun outside_26 () Real)
(declare-fun outside_25 () Real)
(declare-fun outside_24 () Real)
(declare-fun outside_23 () Real)
(declare-fun outside_22 () Real)
(declare-fun outside_21 () Real)
(declare-fun outside_20 () Real)
(declare-fun outside_19 () Real)
(declare-fun outside_18 () Real)
(declare-fun outside_17 () Real)
(declare-fun outside_16 () Real)
(declare-fun outside_15 () Real)
(declare-fun outside_14 () Real)
(declare-fun outside_13 () Real)
(declare-fun outside_12 () Real)
(declare-fun outside_11 () Real)
(declare-fun outside_10 () Real)
(declare-fun outside_9 () Real)
(declare-fun outside_8 () Real)
(declare-fun outside_7 () Real)
(declare-fun outside_6 () Real)
(declare-fun outside_5 () Real)
(declare-fun outside_4 () Real)
(declare-fun outside_3 () Real)
(declare-fun outside_2 () Real)
(declare-fun outside_1 () Real)
(declare-fun outside_0 () Real)
(declare-fun zero_root () Real)
(declare-fun other () Real)
(declare-fun top_served () Real)
(declare-fun exceptions () Real)
(declare-fun signed_credit () Real)
(declare-fun regional () Real)
(declare-fun binary () Real)
(declare-fun Y () Real)
(assert
 (> W 0.0))
(assert
 (> W0 0.0))
(assert
 (<= (* (- 1.0 (* 62.0 (/ 1.0 18446744073709551616.0))) W) W0))
(assert
 (<= W0 (* (+ 1.0 (* 62.0 (/ 1.0 18446744073709551616.0))) W)))
(assert
 (<= Fmin (* (+ 1.0 (/ 1.0 1606938044258990275541962092341162602522202993782792835301376.0)) W)))
(assert
 (>= pre 0.0))
(assert
 (>= H 0.0))
(assert
 (let ((?x35 (* (/ 1.0 1606938044258990275541962092341162602522202993782792835301376.0) W)))
 (<= (+ pre H) ?x35)))
(assert
 (= B (- (+ (+ pre W0) J) Fmin)))
(assert
 (>= J 0.0))
(assert
 (>= B 0.0))
(assert
 (= B (* (/ 1.0 184497489401772529385612327842172717039008268166646221893471402059821287234759868672175917131173661172843563441437060059660158104845032398976807920666283692562120150139178769612799511748636278282415866878160176201872937423527853931074825229289817028865471580173776186278979555862451026349435370470386779578868176354099221238174997807148290368091204552361327921521465467763204555046027307456204118567337113234081310864304329682188410055227959601689731512418582605896572426052789584762208778001498785021309361810928365592763602942101060634062780064931573442859418747069821583778704245321901579684737223187694080815326248608739251692560476233210156302437210837221376.0) B_over_u)))
(assert
 (>= D (* (- 368994978803545058771224655684345434078016536333292443786942804119642574469519737344351834262347322345687126882874120119320316209690064797953615841332567385124240300278357539225599023497272556564831733756320352403745874847055707862149650458579634057730943160347552372557959111724902052698870740940773559157736352708198442476349995614296580736182409104722655843042930935526409110092054614912408237134674226468162621728608659364376820110455919203379463024837165211793144852105579169524417556002997570042618723621856731185527205884202121268125560129863146885718837494139643167557408490643803159369474446375388161630652497217478503385120952466420312604874421674442752.0) W)))
(assert
 (<= (+ D (* 375828023454801203683362418972386504867736551759258677056523839782231681498337708535732725752658844333702457749526057760309227891351617765651907310968780236464694043316236562146724416478591131832593729111221580180531749232777515579969899075142213969117994877343802049421624954402214529390781647563339535024772584901607666862982567918622849636160208877365834950163790188523026247440507390382032188892386109905869706753143243921198482212075444022433366554786856559389689585638126582377224037721702239991441466026185752651502936472280911018500320375496336749951569521541850441747925844066295279671872605285792552660130702047998218334749356321677469529682551765858267502715894007887727250070780350262952377214028842297486263597879792176338220932619489509376.0 B_over_u)) (+ (* (/ 1.0 1606938044258990275541962092341162602522202993782792835301376.0) W) (* (/ 1.0 1250.0) W0))))
(assert
 (let ((?x78 (+ outside_0 outside_1 outside_2 outside_3 outside_4 outside_5 outside_6 outside_7 outside_8 outside_9 outside_10 outside_11 outside_12 outside_13 outside_14 outside_15 outside_16 outside_17 outside_18 outside_19 outside_20 outside_21 outside_22 outside_23 outside_24 outside_25 outside_26 outside_27 outside_28 outside_29 outside_30 outside_31 outside_32 outside_33 outside_34 outside_35 outside_36 outside_37 outside_38 outside_39 outside_40 outside_41 outside_42 outside_43 outside_44 outside_45 outside_46 outside_47 outside_48 outside_49 outside_50 outside_51 outside_52 outside_53 outside_54 outside_55 outside_56 outside_57 outside_58 outside_59 outside_60 outside_61 outside_62 outside_63)))
 (let ((?x76 (/ ?x78 64.0)))
 (let ((?x69 (+ (+ (+ (+ (+ D binary) regional) signed_credit) exceptions) top_served)))
 (<= W0 (+ (+ (+ ?x69 other) zero_root) (- W0 ?x76)))))))
(assert
 (<= binary (+ (* (/ 13.0 64.0) W0) (* (/ 1.0 1606938044258990275541962092341162602522202993782792835301376.0) W))))
(assert
 (<= regional (+ (/ W0 128.0) (* (/ 3.0 5000.0) W))))
(assert
 (<= signed_credit B_over_u))
(assert
 (let ((?x156 (* (/ 1.0 1000000.0) W)))
 (<= exceptions ?x156)))
(assert
 (let ((?x35 (* (/ 1.0 1606938044258990275541962092341162602522202993782792835301376.0) W)))
 (<= top_served ?x35)))
(assert
 (let ((?x35 (* (/ 1.0 1606938044258990275541962092341162602522202993782792835301376.0) W)))
 (let ((?x78 (+ outside_0 outside_1 outside_2 outside_3 outside_4 outside_5 outside_6 outside_7 outside_8 outside_9 outside_10 outside_11 outside_12 outside_13 outside_14 outside_15 outside_16 outside_17 outside_18 outside_19 outside_20 outside_21 outside_22 outside_23 outside_24 outside_25 outside_26 outside_27 outside_28 outside_29 outside_30 outside_31 outside_32 outside_33 outside_34 outside_35 outside_36 outside_37 outside_38 outside_39 outside_40 outside_41 outside_42 outside_43 outside_44 outside_45 outside_46 outside_47 outside_48 outside_49 outside_50 outside_51 outside_52 outside_53 outside_54 outside_55 outside_56 outside_57 outside_58 outside_59 outside_60 outside_61 outside_62 outside_63)))
 (let ((?x76 (/ ?x78 64.0)))
 (<= other (+ (* (/ 51.0 100.0) ?x76) ?x35))))))
(assert
 (<= zero_root B))
(assert
 (<= Y (+ (+ (+ outside_0 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_1 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_2 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_3 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_4 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_5 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_6 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_7 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_8 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_9 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_10 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_11 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_12 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_13 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_14 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_15 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_16 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_17 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_18 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_19 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_20 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_21 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_22 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_23 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_24 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_25 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_26 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_27 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_28 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_29 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_30 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_31 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_32 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_33 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_34 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_35 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_36 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_37 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_38 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_39 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_40 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_41 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_42 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_43 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_44 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_45 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_46 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_47 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_48 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_49 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_50 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_51 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_52 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_53 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_54 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_55 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_56 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_57 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_58 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_59 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_60 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_61 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_62 J) pre) (* 2.0 H))))
(assert
 (<= Y (+ (+ (+ outside_63 J) pre) (* 2.0 H))))
(assert
 (let ((?x764 (* (/ 9.0 20.0) W)))
(let (($x760 (< Y ?x764)))
(not $x760))))
(check-sat)
