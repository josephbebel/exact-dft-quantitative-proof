-- Tariff table `tar1690`: the values `tariff (κ/144) (1690/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1690_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1690/1000`. -/
def tar1690 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (686150745019328230327072397 / 168210432000000000000000000000 : ℚ),
  (25541318189939644025001317 / 3153945600000000000000000000 : ℚ),
  (22535118275249605776038947 / 1869004800000000000000000000 : ℚ),
  (7863354640103048180832451 / 492804000000000000000000000 : ℚ),
  (1997880867527145364008668999 / 100926259200000000000000000000 : ℚ),
  (734351061330848521677389 / 31150080000000000000000000 : ℚ),
  (91822302245548775032992617 / 3364208640000000000000000000 : ℚ),
  (6101564176350576287192573 / 197121600000000000000000000 : ℚ),
  (11959186197738675540630237 / 346112000000000000000000000 : ℚ),
  (160190384926875915816929383 / 4205260800000000000000000000 : ℚ),
  (20979099601718001674447545111 / 504631296000000000000000000000 : ℚ),
  (87597587661140077726499 / 1946880000000000000000000 : ℚ),
  (12513577638296976953330159 / 258785280000000000000000000 : ℚ),
  (651692331814941637360740773 / 12615782400000000000000000000 : ℚ),
  (205214798474309472189046133 / 3738009600000000000000000000 : ℚ),
  (89448383056231245552031 / 1540012500000000000000000 : ℚ),
  (3088709830733848830703082407 / 50463129600000000000000000000 : ℚ),
  (556138852592490565275563 / 8652800000000000000000000 : ℚ),
  (4243909026781050045772577123 / 63078912000000000000000000000 : ℚ),
  (110746663365627377242179113 / 1576972800000000000000000000 : ℚ),
  (1366558246883112185021798737 / 18690048000000000000000000000 : ℚ),
  (12775257186296112463804577 / 168210432000000000000000000 : ℚ),
  (7945022136710173797068309453 / 100926259200000000000000000000 : ℚ),
  (743185316830769643957461 / 9126000000000000000000000 : ℚ),
  (188604684715139305535469949 / 2242805760000000000000000000 : ℚ),
  (7789857403407614052731597 / 89856000000000000000000000 : ℚ),
  (12354081254733701424084201 / 138444800000000000000000000 : ℚ),
  (578556424322595663260741 / 6307891200000000000000000 : ℚ),
  (3959133725090282290225343177 / 42052608000000000000000000000 : ℚ),
  (3758179314135933432583757 / 38937600000000000000000000 : ℚ),
  (24936910133878145176723022161 / 252315648000000000000000000000 : ℚ),
  (25946637794635277338309 / 256668750000000000000000 : ℚ),
  (128701617293862046326589529 / 1246003200000000000000000000 : ℚ),
  (1662715826267534610018243811 / 15769728000000000000000000000 : ℚ),
  (3617436069220974884085773693 / 33642086400000000000000000000 : ℚ),
  (148127204612461198629617 / 1352000000000000000000000 : ℚ),
  (750492785619861224586528409 / 6728417280000000000000000000 : ℚ),
  (95429998446258410593810591 / 841052160000000000000000000 : ℚ),
  (55272018985487285862438289 / 479232000000000000000000000 : ℚ),
  (7697578794782504653870757 / 65707200000000000000000000 : ℚ),
  (60006044685453096453394131917 / 504631296000000000000000000000 : ℚ),
  (4696566005588506350001013 / 38937600000000000000000000 : ℚ),
  (12340380160028821416119298043 / 100926259200000000000000000000 : ℚ),
  (97670948041521382555498391 / 788486400000000000000000000 : ℚ),
  (17363556026154858633560717 / 138444800000000000000000000 : ℚ),
  (320221582892276505150198127 / 2523156480000000000000000000 : ℚ),
  (12954404915656921828867217029 / 100926259200000000000000000000 : ℚ),
  (59202692120121487683461 / 456300000000000000000000 : ℚ),
  (66148724460260485680694177277 / 504631296000000000000000000000 : ℚ),
  (83497542692426170937916037 / 630789120000000000000000000 : ℚ),
  (2497093795910271006010169227 / 18690048000000000000000000000 : ℚ),
  (204385167317134661996503 / 1516320000000000000000000 : ℚ),
  (1143195899465292163064380853 / 8410521600000000000000000000 : ℚ),
  (474203096949704648234747 / 3461120000000000000000000 : ℚ),
  (1741518161881551338434969117 / 12615782400000000000000000000 : ℚ),
  (27405340123949188619235209 / 197121600000000000000000000 : ℚ),
  (261591918409484081767577777 / 1869004800000000000000000000 : ℚ),
  (1776933591623218467479857139 / 12615782400000000000000000000 : ℚ),
  (2234388277872985397103169381 / 15769728000000000000000000000 : ℚ),
  (8321671336310436723981847 / 58406400000000000000000000 : ℚ),
  (9034246283056786312518822823 / 63078912000000000000000000000 : ℚ),
  (12104132728640041668502289 / 84105216000000000000000000 : ℚ),
  (80056956728399227326681 / 553779200000000000000000 : ℚ),
  (745193187724945927977323 / 5133375000000000000000000 : ℚ),
  (62851017202304337435109141 / 431308800000000000000000000 : ℚ),
  (341633082910772469999527573 / 2336256000000000000000000000 : ℚ),
  (4935121783932065045667001243 / 33642086400000000000000000000 : ℚ),
  (7249816612006610502265831 / 49280400000000000000000000 : ℚ),
  (2756548980342352495074667519 / 18690048000000000000000000000 : ℚ),
  (621609328286961027056303297 / 4205260800000000000000000000 : ℚ),
  (74737205408819302937909005553 / 504631296000000000000000000000 : ℚ),
  (4011235101735657666499 / 27040000000000000000000 : ℚ),
  (14991903875344726528650342367 / 100926259200000000000000000000 : ℚ),
  (9379767098773463868218630353 / 63078912000000000000000000000 : ℚ),
  (37084109683156751715221531 / 249200640000000000000000000 : ℚ),
  (1304362360277445532705961 / 8760960000000000000000000 : ℚ),
  (7514618360654340980870021999 / 50463129600000000000000000000 : ℚ),
  (2675935006154695780641743 / 17971200000000000000000000 : ℚ),
  (7511368451812306703021486401 / 50463129600000000000000000000 : ℚ),
  (3665364806055430803484951 / 24640200000000000000000000 : ℚ),
  (102879855362476106824901809 / 692224000000000000000000000 : ℚ),
  (187280285983302526278412433 / 1261578240000000000000000000 : ℚ),
  (3740248549553274526076912747 / 25231564800000000000000000000 : ℚ),
  (5402067776888364294091597 / 36504000000000000000000000 : ℚ),
  (993759428657819896176332483 / 6728417280000000000000000000 : ℚ),
  (4647905545613677149801463883 / 31539456000000000000000000000 : ℚ),
  (13737403894234584541485991 / 93450240000000000000000000 : ℚ),
  (2889790451201866463844017 / 19712160000000000000000000 : ℚ),
  (18439163481089898517862166611 / 126157824000000000000000000000 : ℚ),
  (2521132985726951917872079 / 17305600000000000000000000 : ℚ),
  (1878399721282245790983179831 / 12939264000000000000000000000 : ℚ),
  (38010890361102465644227051 / 262828800000000000000000000 : ℚ),
  (179472594313652901279679067 / 1246003200000000000000000000 : ℚ),
  (4523391526371324160191319309 / 31539456000000000000000000000 : ℚ),
  (7204470225160209351181566331 / 50463129600000000000000000000 : ℚ),
  (2161033819158842647013 / 15210000000000000000000 : ℚ),
  (3566705293591685701698472837 / 25231564800000000000000000000 : ℚ),
  (221729606390701576879484081 / 1576972800000000000000000000 : ℚ),
  (96784939677848397564091509 / 692224000000000000000000000 : ℚ),
  (14613030713158749628055207 / 105131520000000000000000000 : ℚ),
  (2178520423888589527966376519 / 15769728000000000000000000000 : ℚ),
  (16033967467778773757523329 / 116812800000000000000000000 : ℚ),
  (13761000956673628924580823997 / 100926259200000000000000000000 : ℚ),
  (136874296546250209565291 / 1010880000000000000000000 : ℚ),
  (502480522441189676671545901 / 3738009600000000000000000000 : ℚ),
  (841585854476050637792003351 / 6307891200000000000000000000 : ℚ),
  (494843262030167318081076541 / 3738009600000000000000000000 : ℚ),
  (28406200345527308049793 / 216320000000000000000000 : ℚ),
  (65713496836265361256140851969 / 504631296000000000000000000000 : ℚ),
  (407166093620340289880129803 / 3153945600000000000000000000 : ℚ),
  (1195655827066285425267266191 / 9345024000000000000000000000 : ℚ),
  (624709095718974361638719 / 4928040000000000000000000 : ℚ),
  (2534446406037619840591049579 / 20185251840000000000000000000 : ℚ),
  (96818603820234775138174183 / 778752000000000000000000000 : ℚ),
  (138005090085458387196496961 / 1121402880000000000000000000 : ℚ),
  (480100461586449275669371211 / 3942432000000000000000000000 : ℚ),
  (160362861179947912260291 / 1331200000000000000000000 : ℚ),
  (300574826962882451606181847 / 2523156480000000000000000000 : ℚ),
  (165074683890426324286319669 / 1401753600000000000000000000 : ℚ),
  (339851309875916388001 / 2920320000000000000000 : ℚ),
  (2417225651736841885098595103 / 21026304000000000000000000000 : ℚ),
  (286442015941086200906826509 / 2523156480000000000000000000 : ℚ),
  (9308881871052058599484849 / 83066880000000000000000000 : ℚ),
  (24219950444105805755652161 / 219024000000000000000000000 : ℚ),
  (440340123663134581315191247 / 4037050368000000000000000000 : ℚ),
  (9305708575544972638566387 / 86528000000000000000000000 : ℚ),
  (15848320610381202052034333 / 149520384000000000000000000 : ℚ),
  (5955931373059942047497 / 57037500000000000000000 : ℚ),
  (60057450245773863670724711 / 584064000000000000000000000 : ℚ),
  (98219940613627793591366893 / 970444800000000000000000000 : ℚ),
  (25124323750898195412671036879 / 252315648000000000000000000000 : ℚ),
  (5719057121256370938713083 / 58406400000000000000000000 : ℚ),
  (971331354650140578070923083 / 10092625920000000000000000000 : ℚ),
  (22088226764358619046474209 / 233625600000000000000000000 : ℚ),
  (6425903786948335552269071 / 69222400000000000000000000 : ℚ),
  (44892140725822031682777001 / 492804000000000000000000000 : ℚ),
  (120226366434585353415634823 / 1345683456000000000000000000 : ℚ),
  (909280262734711548063631 / 10383360000000000000000000 : ℚ),
  (192391677839409204941844367 / 2242805760000000000000000000 : ℚ),
  (66213097016914688103423247 / 788486400000000000000000000 : ℚ),
  (6824026013572137506096179 / 83066880000000000000000000 : ℚ),
  (506587849386903875183598211 / 6307891200000000000000000000 : ℚ),
  (609073285034621844141094937 / 7763558400000000000000000000 : ℚ),
  (6470954884521588164953 / 84500000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1690_k0 : checkTariffAt (1690 / 1000) tar1690 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k1 : checkTariffAt (1690 / 1000) tar1690 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k2 : checkTariffAt (1690 / 1000) tar1690 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k3 : checkTariffAt (1690 / 1000) tar1690 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k4 : checkTariffAt (1690 / 1000) tar1690 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k5 : checkTariffAt (1690 / 1000) tar1690 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k6 : checkTariffAt (1690 / 1000) tar1690 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k7 : checkTariffAt (1690 / 1000) tar1690 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k8 : checkTariffAt (1690 / 1000) tar1690 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k9 : checkTariffAt (1690 / 1000) tar1690 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k10 : checkTariffAt (1690 / 1000) tar1690 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k11 : checkTariffAt (1690 / 1000) tar1690 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k12 : checkTariffAt (1690 / 1000) tar1690 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k13 : checkTariffAt (1690 / 1000) tar1690 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k14 : checkTariffAt (1690 / 1000) tar1690 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k15 : checkTariffAt (1690 / 1000) tar1690 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k16 : checkTariffAt (1690 / 1000) tar1690 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k17 : checkTariffAt (1690 / 1000) tar1690 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k18 : checkTariffAt (1690 / 1000) tar1690 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k19 : checkTariffAt (1690 / 1000) tar1690 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k20 : checkTariffAt (1690 / 1000) tar1690 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k21 : checkTariffAt (1690 / 1000) tar1690 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k22 : checkTariffAt (1690 / 1000) tar1690 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k23 : checkTariffAt (1690 / 1000) tar1690 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k24 : checkTariffAt (1690 / 1000) tar1690 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k25 : checkTariffAt (1690 / 1000) tar1690 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k26 : checkTariffAt (1690 / 1000) tar1690 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k27 : checkTariffAt (1690 / 1000) tar1690 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k28 : checkTariffAt (1690 / 1000) tar1690 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k29 : checkTariffAt (1690 / 1000) tar1690 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k30 : checkTariffAt (1690 / 1000) tar1690 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k31 : checkTariffAt (1690 / 1000) tar1690 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k32 : checkTariffAt (1690 / 1000) tar1690 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k33 : checkTariffAt (1690 / 1000) tar1690 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k34 : checkTariffAt (1690 / 1000) tar1690 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k35 : checkTariffAt (1690 / 1000) tar1690 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k36 : checkTariffAt (1690 / 1000) tar1690 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k37 : checkTariffAt (1690 / 1000) tar1690 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k38 : checkTariffAt (1690 / 1000) tar1690 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k39 : checkTariffAt (1690 / 1000) tar1690 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k40 : checkTariffAt (1690 / 1000) tar1690 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k41 : checkTariffAt (1690 / 1000) tar1690 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k42 : checkTariffAt (1690 / 1000) tar1690 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k43 : checkTariffAt (1690 / 1000) tar1690 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k44 : checkTariffAt (1690 / 1000) tar1690 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k45 : checkTariffAt (1690 / 1000) tar1690 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k46 : checkTariffAt (1690 / 1000) tar1690 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k47 : checkTariffAt (1690 / 1000) tar1690 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k48 : checkTariffAt (1690 / 1000) tar1690 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k49 : checkTariffAt (1690 / 1000) tar1690 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k50 : checkTariffAt (1690 / 1000) tar1690 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k51 : checkTariffAt (1690 / 1000) tar1690 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k52 : checkTariffAt (1690 / 1000) tar1690 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k53 : checkTariffAt (1690 / 1000) tar1690 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k54 : checkTariffAt (1690 / 1000) tar1690 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k55 : checkTariffAt (1690 / 1000) tar1690 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k56 : checkTariffAt (1690 / 1000) tar1690 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k57 : checkTariffAt (1690 / 1000) tar1690 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k58 : checkTariffAt (1690 / 1000) tar1690 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k59 : checkTariffAt (1690 / 1000) tar1690 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k60 : checkTariffAt (1690 / 1000) tar1690 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k61 : checkTariffAt (1690 / 1000) tar1690 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k62 : checkTariffAt (1690 / 1000) tar1690 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k63 : checkTariffAt (1690 / 1000) tar1690 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k64 : checkTariffAt (1690 / 1000) tar1690 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k65 : checkTariffAt (1690 / 1000) tar1690 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k66 : checkTariffAt (1690 / 1000) tar1690 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k67 : checkTariffAt (1690 / 1000) tar1690 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k68 : checkTariffAt (1690 / 1000) tar1690 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k69 : checkTariffAt (1690 / 1000) tar1690 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k70 : checkTariffAt (1690 / 1000) tar1690 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k71 : checkTariffAt (1690 / 1000) tar1690 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k72 : checkTariffAt (1690 / 1000) tar1690 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k73 : checkTariffAt (1690 / 1000) tar1690 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k74 : checkTariffAt (1690 / 1000) tar1690 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k75 : checkTariffAt (1690 / 1000) tar1690 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k76 : checkTariffAt (1690 / 1000) tar1690 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k77 : checkTariffAt (1690 / 1000) tar1690 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k78 : checkTariffAt (1690 / 1000) tar1690 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k79 : checkTariffAt (1690 / 1000) tar1690 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k80 : checkTariffAt (1690 / 1000) tar1690 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k81 : checkTariffAt (1690 / 1000) tar1690 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k82 : checkTariffAt (1690 / 1000) tar1690 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k83 : checkTariffAt (1690 / 1000) tar1690 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k84 : checkTariffAt (1690 / 1000) tar1690 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k85 : checkTariffAt (1690 / 1000) tar1690 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k86 : checkTariffAt (1690 / 1000) tar1690 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k87 : checkTariffAt (1690 / 1000) tar1690 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k88 : checkTariffAt (1690 / 1000) tar1690 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k89 : checkTariffAt (1690 / 1000) tar1690 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k90 : checkTariffAt (1690 / 1000) tar1690 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k91 : checkTariffAt (1690 / 1000) tar1690 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k92 : checkTariffAt (1690 / 1000) tar1690 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k93 : checkTariffAt (1690 / 1000) tar1690 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k94 : checkTariffAt (1690 / 1000) tar1690 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k95 : checkTariffAt (1690 / 1000) tar1690 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k96 : checkTariffAt (1690 / 1000) tar1690 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k97 : checkTariffAt (1690 / 1000) tar1690 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k98 : checkTariffAt (1690 / 1000) tar1690 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k99 : checkTariffAt (1690 / 1000) tar1690 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k100 : checkTariffAt (1690 / 1000) tar1690 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k101 : checkTariffAt (1690 / 1000) tar1690 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k102 : checkTariffAt (1690 / 1000) tar1690 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k103 : checkTariffAt (1690 / 1000) tar1690 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k104 : checkTariffAt (1690 / 1000) tar1690 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k105 : checkTariffAt (1690 / 1000) tar1690 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k106 : checkTariffAt (1690 / 1000) tar1690 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k107 : checkTariffAt (1690 / 1000) tar1690 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k108 : checkTariffAt (1690 / 1000) tar1690 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k109 : checkTariffAt (1690 / 1000) tar1690 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k110 : checkTariffAt (1690 / 1000) tar1690 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k111 : checkTariffAt (1690 / 1000) tar1690 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k112 : checkTariffAt (1690 / 1000) tar1690 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k113 : checkTariffAt (1690 / 1000) tar1690 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k114 : checkTariffAt (1690 / 1000) tar1690 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k115 : checkTariffAt (1690 / 1000) tar1690 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k116 : checkTariffAt (1690 / 1000) tar1690 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k117 : checkTariffAt (1690 / 1000) tar1690 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k118 : checkTariffAt (1690 / 1000) tar1690 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k119 : checkTariffAt (1690 / 1000) tar1690 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k120 : checkTariffAt (1690 / 1000) tar1690 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k121 : checkTariffAt (1690 / 1000) tar1690 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k122 : checkTariffAt (1690 / 1000) tar1690 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k123 : checkTariffAt (1690 / 1000) tar1690 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k124 : checkTariffAt (1690 / 1000) tar1690 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k125 : checkTariffAt (1690 / 1000) tar1690 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k126 : checkTariffAt (1690 / 1000) tar1690 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k127 : checkTariffAt (1690 / 1000) tar1690 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k128 : checkTariffAt (1690 / 1000) tar1690 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k129 : checkTariffAt (1690 / 1000) tar1690 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k130 : checkTariffAt (1690 / 1000) tar1690 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k131 : checkTariffAt (1690 / 1000) tar1690 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k132 : checkTariffAt (1690 / 1000) tar1690 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k133 : checkTariffAt (1690 / 1000) tar1690 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k134 : checkTariffAt (1690 / 1000) tar1690 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k135 : checkTariffAt (1690 / 1000) tar1690 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k136 : checkTariffAt (1690 / 1000) tar1690 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k137 : checkTariffAt (1690 / 1000) tar1690 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k138 : checkTariffAt (1690 / 1000) tar1690 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k139 : checkTariffAt (1690 / 1000) tar1690 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k140 : checkTariffAt (1690 / 1000) tar1690 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k141 : checkTariffAt (1690 / 1000) tar1690 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k142 : checkTariffAt (1690 / 1000) tar1690 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k143 : checkTariffAt (1690 / 1000) tar1690 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1690_k144 : checkTariffAt (1690 / 1000) tar1690 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1690_ok : checkTariffs (1690 / 1000) tar1690 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1690_k0
    tar1690_k1)
    tar1690_k2)
    tar1690_k3)
    tar1690_k4)
    tar1690_k5)
    tar1690_k6)
    tar1690_k7)
    tar1690_k8)
    tar1690_k9)
    tar1690_k10)
    tar1690_k11)
    tar1690_k12)
    tar1690_k13)
    tar1690_k14)
    tar1690_k15)
    tar1690_k16)
    tar1690_k17)
    tar1690_k18)
    tar1690_k19)
    tar1690_k20)
    tar1690_k21)
    tar1690_k22)
    tar1690_k23)
    tar1690_k24)
    tar1690_k25)
    tar1690_k26)
    tar1690_k27)
    tar1690_k28)
    tar1690_k29)
    tar1690_k30)
    tar1690_k31)
    tar1690_k32)
    tar1690_k33)
    tar1690_k34)
    tar1690_k35)
    tar1690_k36)
    tar1690_k37)
    tar1690_k38)
    tar1690_k39)
    tar1690_k40)
    tar1690_k41)
    tar1690_k42)
    tar1690_k43)
    tar1690_k44)
    tar1690_k45)
    tar1690_k46)
    tar1690_k47)
    tar1690_k48)
    tar1690_k49)
    tar1690_k50)
    tar1690_k51)
    tar1690_k52)
    tar1690_k53)
    tar1690_k54)
    tar1690_k55)
    tar1690_k56)
    tar1690_k57)
    tar1690_k58)
    tar1690_k59)
    tar1690_k60)
    tar1690_k61)
    tar1690_k62)
    tar1690_k63)
    tar1690_k64)
    tar1690_k65)
    tar1690_k66)
    tar1690_k67)
    tar1690_k68)
    tar1690_k69)
    tar1690_k70)
    tar1690_k71)
    tar1690_k72)
    tar1690_k73)
    tar1690_k74)
    tar1690_k75)
    tar1690_k76)
    tar1690_k77)
    tar1690_k78)
    tar1690_k79)
    tar1690_k80)
    tar1690_k81)
    tar1690_k82)
    tar1690_k83)
    tar1690_k84)
    tar1690_k85)
    tar1690_k86)
    tar1690_k87)
    tar1690_k88)
    tar1690_k89)
    tar1690_k90)
    tar1690_k91)
    tar1690_k92)
    tar1690_k93)
    tar1690_k94)
    tar1690_k95)
    tar1690_k96)
    tar1690_k97)
    tar1690_k98)
    tar1690_k99)
    tar1690_k100)
    tar1690_k101)
    tar1690_k102)
    tar1690_k103)
    tar1690_k104)
    tar1690_k105)
    tar1690_k106)
    tar1690_k107)
    tar1690_k108)
    tar1690_k109)
    tar1690_k110)
    tar1690_k111)
    tar1690_k112)
    tar1690_k113)
    tar1690_k114)
    tar1690_k115)
    tar1690_k116)
    tar1690_k117)
    tar1690_k118)
    tar1690_k119)
    tar1690_k120)
    tar1690_k121)
    tar1690_k122)
    tar1690_k123)
    tar1690_k124)
    tar1690_k125)
    tar1690_k126)
    tar1690_k127)
    tar1690_k128)
    tar1690_k129)
    tar1690_k130)
    tar1690_k131)
    tar1690_k132)
    tar1690_k133)
    tar1690_k134)
    tar1690_k135)
    tar1690_k136)
    tar1690_k137)
    tar1690_k138)
    tar1690_k139)
    tar1690_k140)
    tar1690_k141)
    tar1690_k142)
    tar1690_k143)
    tar1690_k144)

end Selector
