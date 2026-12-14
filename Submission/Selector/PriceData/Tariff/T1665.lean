-- Tariff table `tar1665`: the values `tariff (κ/144) (1665/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1665_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1665/1000`. -/
def tar1665 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (228691644018720854049676487 / 55240704000000000000000000000 : ℚ),
  (840679268340760640483827 / 102297600000000000000000000 : ℚ),
  (10012239540123187787450011 / 818380800000000000000000000 : ℚ),
  (9315321663239603921820899 / 575424000000000000000000000 : ℚ),
  (221860507431818644360754993 / 11048140800000000000000000000 : ℚ),
  (4076923448725791522636931 / 170496000000000000000000000 : ℚ),
  (10194235808053947124935823 / 368271360000000000000000000 : ℚ),
  (90309480371012494201433 / 2877120000000000000000000 : ℚ),
  (47786335059063484363089689 / 1363968000000000000000000000 : ℚ),
  (438961497714842232279233 / 11366400000000000000000000 : ℚ),
  (931186106509411640436807781 / 22096281600000000000000000000 : ℚ),
  (1555054626471499863019 / 34099200000000000000000 : ℚ),
  (108281110881120796401287903 / 2209628160000000000000000000 : ℚ),
  (722872186750247971393967723 / 13810176000000000000000000000 : ℚ),
  (45519666790820554503721739 / 818380800000000000000000000 : ℚ),
  (793530415328782070211731 / 13486500000000000000000000 : ℚ),
  (264248836712023828815749 / 4262400000000000000000000 : ℚ),
  (1109777137239282966024743 / 17049600000000000000000000 : ℚ),
  (7526694797762144169814137613 / 110481408000000000000000000000 : ℚ),
  (12274004951713013970622481 / 172627200000000000000000000 : ℚ),
  (6730352492039925092136181 / 90931200000000000000000000 : ℚ),
  (212318956718243468842143937 / 2762035200000000000000000000 : ℚ),
  (352060884341861870817924431 / 4419256320000000000000000000 : ℚ),
  (658542359465592646331389 / 7992000000000000000000000 : ℚ),
  (93992812589922793063906621 / 1104814080000000000000000000 : ℚ),
  (1211039816594720007098606707 / 13810176000000000000000000000 : ℚ),
  (1025804893276387633430273 / 11366400000000000000000000 : ℚ),
  (10673770091621423587747453 / 115084800000000000000000000 : ℚ),
  (701088627520310725550964023 / 7365427200000000000000000000 : ℚ),
  (1996181184380717691552449 / 20459520000000000000000000 : ℚ),
  (11035991438426614431721642637 / 110481408000000000000000000000 : ℚ),
  (137770928654574007983641 / 1348650000000000000000000 : ℚ),
  (85407512309722524192292447 / 818380800000000000000000000 : ℚ),
  (8171859626643688701436421 / 76723200000000000000000000 : ℚ),
  (2399722727863185281030987591 / 22096281600000000000000000000 : ℚ),
  (1178959321025629757651077 / 10656000000000000000000000 : ℚ),
  (13450829282834282834395489 / 119439360000000000000000000 : ℚ),
  (31635860649507300804169453 / 276203520000000000000000000 : ℚ),
  (476313425552264455934916223 / 4091904000000000000000000000 : ℚ),
  (5101719977444565182299393 / 43156800000000000000000000 : ℚ),
  (13254198204491325968660549453 / 110481408000000000000000000000 : ℚ),
  (1244618543843475368403443 / 10229760000000000000000000 : ℚ),
  (908232169479706410402499621 / 7365427200000000000000000000 : ℚ),
  (10780499051516485375346753 / 86313600000000000000000000 : ℚ),
  (17245164628721853386248693 / 136396800000000000000000000 : ℚ),
  (588839630502660709312950629 / 4603392000000000000000000000 : ℚ),
  (14885184975022281157889209 / 115084800000000000000000000 : ℚ),
  (1305835743160600958063 / 9990000000000000000000 : ℚ),
  (14587350839993273004060645847 / 110481408000000000000000000000 : ℚ),
  (8181872848683506889347881 / 61378560000000000000000000 : ℚ),
  (137607379479674355906040607 / 1022976000000000000000000000 : ℚ),
  (5204884149613245678224027 / 38361600000000000000000000 : ℚ),
  (188910220368297651222014231 / 1381017600000000000000000000 : ℚ),
  (3917152691442034366603861 / 28416000000000000000000000 : ℚ),
  (1022754782029024183119992863 / 7365427200000000000000000000 : ℚ),
  (30170221716506248983853349 / 215784000000000000000000000 : ℚ),
  (28791528005221282321547851 / 204595200000000000000000000 : ℚ),
  (391054425593315688363240719 / 2762035200000000000000000000 : ℚ),
  (1747938897465292717524974041 / 12275712000000000000000000000 : ℚ),
  (1830472858701017948572133 / 12787200000000000000000000 : ℚ),
  (441492357005612163127785559 / 3068928000000000000000000000 : ℚ),
  (3991702507875119414017177 / 27620352000000000000000000 : ℚ),
  (1583662543352401010922259 / 10911744000000000000000000 : ℚ),
  (245622055540179534885683 / 1685812500000000000000000 : ℚ),
  (119661956923357732518987139 / 818380800000000000000000000 : ℚ),
  (75029897223351240808087487 / 511488000000000000000000000 : ℚ),
  (3250682246882967136263795931 / 22096281600000000000000000000 : ℚ),
  (628675466634188906736643 / 4262400000000000000000000 : ℚ),
  (100815260676327106935430267 / 681984000000000000000000000 : ℚ),
  (136365564257920049547770087 / 920678400000000000000000000 : ℚ),
  (3278139765231856877125255007 / 22096281600000000000000000000 : ℚ),
  (79150318590265315866907 / 532800000000000000000000 : ℚ),
  (3285929219444805220950963443 / 22096281600000000000000000000 : ℚ),
  (55546796558970703992338741 / 373248000000000000000000000 : ℚ),
  (24369292047126654905849167 / 163676160000000000000000000 : ℚ),
  (257061754947313706492565833 / 1726272000000000000000000000 : ℚ),
  (3289987528899490012851852803 / 22096281600000000000000000000 : ℚ),
  (634385553730429331178971 / 4262400000000000000000000 : ℚ),
  (3286401119166672082789888333 / 22096281600000000000000000000 : ℚ),
  (400785630726287799627679 / 2697300000000000000000000 : ℚ),
  (5622716332159235529821649 / 37888000000000000000000000 : ℚ),
  (204637945073767376106004529 / 1381017600000000000000000000 : ℚ),
  (408545242303428629743536427 / 2762035200000000000000000000 : ℚ),
  (4718810491934308715449333 / 31968000000000000000000000 : ℚ),
  (3254055947950708033792379353 / 22096281600000000000000000000 : ℚ),
  (56347457652605866065278297 / 383616000000000000000000000 : ℚ),
  (23972769420620150847305267 / 163676160000000000000000000 : ℚ),
  (420077618088430736703463 / 2877120000000000000000000 : ℚ),
  (148853680326575062062507551 / 1022976000000000000000000000 : ℚ),
  (2471808075695796977534377 / 17049600000000000000000000 : ℚ),
  (212725109949921736302530693 / 1473085440000000000000000000 : ℚ),
  (24824131806339144015453419 / 172627200000000000000000000 : ℚ),
  (117159598316609820503691163 / 818380800000000000000000000 : ℚ),
  (81988195729693876543795957 / 575424000000000000000000000 : ℚ),
  (783152691241035369996068911 / 5524070400000000000000000000 : ℚ),
  (4402599337199431762849 / 31218750000000000000000 : ℚ),
  (77471377907173060395644419 / 552407040000000000000000000 : ℚ),
  (192553361654756286631239221 / 1381017600000000000000000000 : ℚ),
  (11813717889140792978179711 / 85248000000000000000000000 : ℚ),
  (4754140526896268094741173 / 34525440000000000000000000 : ℚ),
  (1511232850580707123874079851 / 11048140800000000000000000000 : ℚ),
  (1389616705984527747367201 / 10229760000000000000000000 : ℚ),
  (744994546511585884527407033 / 5524070400000000000000000000 : ℚ),
  (28883721505454786425812667 / 215784000000000000000000000 : ℚ),
  (108693549252643256076097933 / 818380800000000000000000000 : ℚ),
  (606476138203560410636024033 / 4603392000000000000000000000 : ℚ),
  (240565082821113936084064933 / 1841356800000000000000000000 : ℚ),
  (2300203677904013695211 / 17760000000000000000000 : ℚ),
  (1575675370432594612293537959 / 12275712000000000000000000000 : ℚ),
  (8781164704253465243985179 / 69050880000000000000000000 : ℚ),
  (13929436592553935572767823 / 110592000000000000000000000 : ℚ),
  (67275652431028917952741 / 539460000000000000000000 : ℚ),
  (181833962179093283511750467 / 1473085440000000000000000000 : ℚ),
  (3123618493906712336375639 / 25574400000000000000000000 : ℚ),
  (2669510351151777119323624183 / 22096281600000000000000000000 : ℚ),
  (8592545923820383426799149 / 71928000000000000000000000 : ℚ),
  (16106014655698405377059627 / 136396800000000000000000000 : ℚ),
  (2983972040435293474801459 / 25574400000000000000000000 : ℚ),
  (159160698294453086127935507 / 1381017600000000000000000000 : ℚ),
  (90944769528311528639069 / 799200000000000000000000 : ℚ),
  (1378761043266051483080889779 / 12275712000000000000000000000 : ℚ),
  (6376474990236655076383591 / 57542400000000000000000000 : ℚ),
  (89438483719384702927021123 / 818380800000000000000000000 : ℚ),
  (92992044958972500564521347 / 863136000000000000000000000 : ℚ),
  (6255591229270901524602961 / 58923417600000000000000000 : ℚ),
  (17828692482422843274042419 / 170496000000000000000000000 : ℚ),
  (1137430110970956977494772129 / 11048140800000000000000000000 : ℚ),
  (45545248767620958461 / 449550000000000000000 : ℚ),
  (5436904618537777751734777 / 54558720000000000000000000 : ℚ),
  (2164787379578444680967269 / 22096281600000000000000000 : ℚ),
  (2127171302615913380956886503 / 22096281600000000000000000000 : ℚ),
  (44776798412401694510841 / 473600000000000000000000 : ℚ),
  (128162532355654824475764911 / 1381017600000000000000000000 : ℚ),
  (1257288762183522280031676271 / 13810176000000000000000000000 : ℚ),
  (811645618890979596631061 / 9093120000000000000000000 : ℚ),
  (18872256054850896028430633 / 215784000000000000000000000 : ℚ),
  (378466094758838643444282619 / 4419256320000000000000000000 : ℚ),
  (190508346465033867683309 / 2273280000000000000000000 : ℚ),
  (2263448562419954229099455579 / 27620352000000000000000000000 : ℚ),
  (2303895136173756772783363 / 28771200000000000000000000 : ℚ),
  (39991822929001872328591523 / 511488000000000000000000000 : ℚ),
  (35115259194264925447465391 / 460339200000000000000000000 : ℚ),
  (273842704098069780358078621 / 3682713600000000000000000000 : ℚ),
  (24116056338400740644879 / 333000000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1665_k0 : checkTariffAt (1665 / 1000) tar1665 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k1 : checkTariffAt (1665 / 1000) tar1665 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k2 : checkTariffAt (1665 / 1000) tar1665 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k3 : checkTariffAt (1665 / 1000) tar1665 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k4 : checkTariffAt (1665 / 1000) tar1665 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k5 : checkTariffAt (1665 / 1000) tar1665 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k6 : checkTariffAt (1665 / 1000) tar1665 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k7 : checkTariffAt (1665 / 1000) tar1665 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k8 : checkTariffAt (1665 / 1000) tar1665 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k9 : checkTariffAt (1665 / 1000) tar1665 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k10 : checkTariffAt (1665 / 1000) tar1665 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k11 : checkTariffAt (1665 / 1000) tar1665 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k12 : checkTariffAt (1665 / 1000) tar1665 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k13 : checkTariffAt (1665 / 1000) tar1665 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k14 : checkTariffAt (1665 / 1000) tar1665 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k15 : checkTariffAt (1665 / 1000) tar1665 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k16 : checkTariffAt (1665 / 1000) tar1665 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k17 : checkTariffAt (1665 / 1000) tar1665 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k18 : checkTariffAt (1665 / 1000) tar1665 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k19 : checkTariffAt (1665 / 1000) tar1665 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k20 : checkTariffAt (1665 / 1000) tar1665 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k21 : checkTariffAt (1665 / 1000) tar1665 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k22 : checkTariffAt (1665 / 1000) tar1665 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k23 : checkTariffAt (1665 / 1000) tar1665 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k24 : checkTariffAt (1665 / 1000) tar1665 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k25 : checkTariffAt (1665 / 1000) tar1665 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k26 : checkTariffAt (1665 / 1000) tar1665 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k27 : checkTariffAt (1665 / 1000) tar1665 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k28 : checkTariffAt (1665 / 1000) tar1665 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k29 : checkTariffAt (1665 / 1000) tar1665 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k30 : checkTariffAt (1665 / 1000) tar1665 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k31 : checkTariffAt (1665 / 1000) tar1665 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k32 : checkTariffAt (1665 / 1000) tar1665 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k33 : checkTariffAt (1665 / 1000) tar1665 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k34 : checkTariffAt (1665 / 1000) tar1665 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k35 : checkTariffAt (1665 / 1000) tar1665 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k36 : checkTariffAt (1665 / 1000) tar1665 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k37 : checkTariffAt (1665 / 1000) tar1665 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k38 : checkTariffAt (1665 / 1000) tar1665 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k39 : checkTariffAt (1665 / 1000) tar1665 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k40 : checkTariffAt (1665 / 1000) tar1665 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k41 : checkTariffAt (1665 / 1000) tar1665 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k42 : checkTariffAt (1665 / 1000) tar1665 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k43 : checkTariffAt (1665 / 1000) tar1665 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k44 : checkTariffAt (1665 / 1000) tar1665 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k45 : checkTariffAt (1665 / 1000) tar1665 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k46 : checkTariffAt (1665 / 1000) tar1665 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k47 : checkTariffAt (1665 / 1000) tar1665 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k48 : checkTariffAt (1665 / 1000) tar1665 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k49 : checkTariffAt (1665 / 1000) tar1665 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k50 : checkTariffAt (1665 / 1000) tar1665 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k51 : checkTariffAt (1665 / 1000) tar1665 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k52 : checkTariffAt (1665 / 1000) tar1665 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k53 : checkTariffAt (1665 / 1000) tar1665 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k54 : checkTariffAt (1665 / 1000) tar1665 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k55 : checkTariffAt (1665 / 1000) tar1665 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k56 : checkTariffAt (1665 / 1000) tar1665 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k57 : checkTariffAt (1665 / 1000) tar1665 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k58 : checkTariffAt (1665 / 1000) tar1665 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k59 : checkTariffAt (1665 / 1000) tar1665 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k60 : checkTariffAt (1665 / 1000) tar1665 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k61 : checkTariffAt (1665 / 1000) tar1665 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k62 : checkTariffAt (1665 / 1000) tar1665 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k63 : checkTariffAt (1665 / 1000) tar1665 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k64 : checkTariffAt (1665 / 1000) tar1665 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k65 : checkTariffAt (1665 / 1000) tar1665 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k66 : checkTariffAt (1665 / 1000) tar1665 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k67 : checkTariffAt (1665 / 1000) tar1665 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k68 : checkTariffAt (1665 / 1000) tar1665 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k69 : checkTariffAt (1665 / 1000) tar1665 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k70 : checkTariffAt (1665 / 1000) tar1665 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k71 : checkTariffAt (1665 / 1000) tar1665 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k72 : checkTariffAt (1665 / 1000) tar1665 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k73 : checkTariffAt (1665 / 1000) tar1665 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k74 : checkTariffAt (1665 / 1000) tar1665 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k75 : checkTariffAt (1665 / 1000) tar1665 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k76 : checkTariffAt (1665 / 1000) tar1665 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k77 : checkTariffAt (1665 / 1000) tar1665 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k78 : checkTariffAt (1665 / 1000) tar1665 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k79 : checkTariffAt (1665 / 1000) tar1665 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k80 : checkTariffAt (1665 / 1000) tar1665 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k81 : checkTariffAt (1665 / 1000) tar1665 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k82 : checkTariffAt (1665 / 1000) tar1665 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k83 : checkTariffAt (1665 / 1000) tar1665 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k84 : checkTariffAt (1665 / 1000) tar1665 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k85 : checkTariffAt (1665 / 1000) tar1665 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k86 : checkTariffAt (1665 / 1000) tar1665 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k87 : checkTariffAt (1665 / 1000) tar1665 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k88 : checkTariffAt (1665 / 1000) tar1665 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k89 : checkTariffAt (1665 / 1000) tar1665 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k90 : checkTariffAt (1665 / 1000) tar1665 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k91 : checkTariffAt (1665 / 1000) tar1665 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k92 : checkTariffAt (1665 / 1000) tar1665 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k93 : checkTariffAt (1665 / 1000) tar1665 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k94 : checkTariffAt (1665 / 1000) tar1665 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k95 : checkTariffAt (1665 / 1000) tar1665 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k96 : checkTariffAt (1665 / 1000) tar1665 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k97 : checkTariffAt (1665 / 1000) tar1665 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k98 : checkTariffAt (1665 / 1000) tar1665 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k99 : checkTariffAt (1665 / 1000) tar1665 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k100 : checkTariffAt (1665 / 1000) tar1665 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k101 : checkTariffAt (1665 / 1000) tar1665 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k102 : checkTariffAt (1665 / 1000) tar1665 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k103 : checkTariffAt (1665 / 1000) tar1665 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k104 : checkTariffAt (1665 / 1000) tar1665 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k105 : checkTariffAt (1665 / 1000) tar1665 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k106 : checkTariffAt (1665 / 1000) tar1665 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k107 : checkTariffAt (1665 / 1000) tar1665 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k108 : checkTariffAt (1665 / 1000) tar1665 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k109 : checkTariffAt (1665 / 1000) tar1665 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k110 : checkTariffAt (1665 / 1000) tar1665 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k111 : checkTariffAt (1665 / 1000) tar1665 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k112 : checkTariffAt (1665 / 1000) tar1665 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k113 : checkTariffAt (1665 / 1000) tar1665 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k114 : checkTariffAt (1665 / 1000) tar1665 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k115 : checkTariffAt (1665 / 1000) tar1665 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k116 : checkTariffAt (1665 / 1000) tar1665 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k117 : checkTariffAt (1665 / 1000) tar1665 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k118 : checkTariffAt (1665 / 1000) tar1665 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k119 : checkTariffAt (1665 / 1000) tar1665 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k120 : checkTariffAt (1665 / 1000) tar1665 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k121 : checkTariffAt (1665 / 1000) tar1665 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k122 : checkTariffAt (1665 / 1000) tar1665 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k123 : checkTariffAt (1665 / 1000) tar1665 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k124 : checkTariffAt (1665 / 1000) tar1665 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k125 : checkTariffAt (1665 / 1000) tar1665 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k126 : checkTariffAt (1665 / 1000) tar1665 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k127 : checkTariffAt (1665 / 1000) tar1665 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k128 : checkTariffAt (1665 / 1000) tar1665 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k129 : checkTariffAt (1665 / 1000) tar1665 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k130 : checkTariffAt (1665 / 1000) tar1665 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k131 : checkTariffAt (1665 / 1000) tar1665 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k132 : checkTariffAt (1665 / 1000) tar1665 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k133 : checkTariffAt (1665 / 1000) tar1665 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k134 : checkTariffAt (1665 / 1000) tar1665 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k135 : checkTariffAt (1665 / 1000) tar1665 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k136 : checkTariffAt (1665 / 1000) tar1665 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k137 : checkTariffAt (1665 / 1000) tar1665 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k138 : checkTariffAt (1665 / 1000) tar1665 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k139 : checkTariffAt (1665 / 1000) tar1665 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k140 : checkTariffAt (1665 / 1000) tar1665 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k141 : checkTariffAt (1665 / 1000) tar1665 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k142 : checkTariffAt (1665 / 1000) tar1665 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k143 : checkTariffAt (1665 / 1000) tar1665 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1665_k144 : checkTariffAt (1665 / 1000) tar1665 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1665_ok : checkTariffs (1665 / 1000) tar1665 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1665_k0
    tar1665_k1)
    tar1665_k2)
    tar1665_k3)
    tar1665_k4)
    tar1665_k5)
    tar1665_k6)
    tar1665_k7)
    tar1665_k8)
    tar1665_k9)
    tar1665_k10)
    tar1665_k11)
    tar1665_k12)
    tar1665_k13)
    tar1665_k14)
    tar1665_k15)
    tar1665_k16)
    tar1665_k17)
    tar1665_k18)
    tar1665_k19)
    tar1665_k20)
    tar1665_k21)
    tar1665_k22)
    tar1665_k23)
    tar1665_k24)
    tar1665_k25)
    tar1665_k26)
    tar1665_k27)
    tar1665_k28)
    tar1665_k29)
    tar1665_k30)
    tar1665_k31)
    tar1665_k32)
    tar1665_k33)
    tar1665_k34)
    tar1665_k35)
    tar1665_k36)
    tar1665_k37)
    tar1665_k38)
    tar1665_k39)
    tar1665_k40)
    tar1665_k41)
    tar1665_k42)
    tar1665_k43)
    tar1665_k44)
    tar1665_k45)
    tar1665_k46)
    tar1665_k47)
    tar1665_k48)
    tar1665_k49)
    tar1665_k50)
    tar1665_k51)
    tar1665_k52)
    tar1665_k53)
    tar1665_k54)
    tar1665_k55)
    tar1665_k56)
    tar1665_k57)
    tar1665_k58)
    tar1665_k59)
    tar1665_k60)
    tar1665_k61)
    tar1665_k62)
    tar1665_k63)
    tar1665_k64)
    tar1665_k65)
    tar1665_k66)
    tar1665_k67)
    tar1665_k68)
    tar1665_k69)
    tar1665_k70)
    tar1665_k71)
    tar1665_k72)
    tar1665_k73)
    tar1665_k74)
    tar1665_k75)
    tar1665_k76)
    tar1665_k77)
    tar1665_k78)
    tar1665_k79)
    tar1665_k80)
    tar1665_k81)
    tar1665_k82)
    tar1665_k83)
    tar1665_k84)
    tar1665_k85)
    tar1665_k86)
    tar1665_k87)
    tar1665_k88)
    tar1665_k89)
    tar1665_k90)
    tar1665_k91)
    tar1665_k92)
    tar1665_k93)
    tar1665_k94)
    tar1665_k95)
    tar1665_k96)
    tar1665_k97)
    tar1665_k98)
    tar1665_k99)
    tar1665_k100)
    tar1665_k101)
    tar1665_k102)
    tar1665_k103)
    tar1665_k104)
    tar1665_k105)
    tar1665_k106)
    tar1665_k107)
    tar1665_k108)
    tar1665_k109)
    tar1665_k110)
    tar1665_k111)
    tar1665_k112)
    tar1665_k113)
    tar1665_k114)
    tar1665_k115)
    tar1665_k116)
    tar1665_k117)
    tar1665_k118)
    tar1665_k119)
    tar1665_k120)
    tar1665_k121)
    tar1665_k122)
    tar1665_k123)
    tar1665_k124)
    tar1665_k125)
    tar1665_k126)
    tar1665_k127)
    tar1665_k128)
    tar1665_k129)
    tar1665_k130)
    tar1665_k131)
    tar1665_k132)
    tar1665_k133)
    tar1665_k134)
    tar1665_k135)
    tar1665_k136)
    tar1665_k137)
    tar1665_k138)
    tar1665_k139)
    tar1665_k140)
    tar1665_k141)
    tar1665_k142)
    tar1665_k143)
    tar1665_k144)

end Selector
