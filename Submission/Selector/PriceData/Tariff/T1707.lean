-- Tariff table `tar1707`: the values `tariff (κ/144) (1707/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1707_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1707/1000`. -/
def tar1707 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (6862010294453526870455654453 / 1699024896000000000000000000000 : ℚ),
  (113533729595224581736990511 / 14158540800000000000000000000 : ℚ),
  (1113093601416360691124817 / 93224960000000000000000000 : ℚ),
  (104876141196155641906166351 / 6636816000000000000000000000 : ℚ),
  (20819109937966386458466457 / 1061890560000000000000000000 : ℚ),
  (45917869694158289013031643 / 1966464000000000000000000000 : ℚ),
  (9187150526052497707025277863 / 339804979200000000000000000000 : ℚ),
  (20351093017201258461860899 / 663681600000000000000000000 : ℚ),
  (239350909791250523556194431 / 6991872000000000000000000000 : ℚ),
  (1603156980946791833830302731 / 42475622400000000000000000000 : ℚ),
  (6999094285173808250030899411 / 169902489600000000000000000000 : ℚ),
  (1753620246038346198064343 / 39329280000000000000000000 : ℚ),
  (542818531152366495512167613 / 11326832640000000000000000000 : ℚ),
  (1208197991895283361945681161 / 23597568000000000000000000000 : ℚ),
  (171220354726045440149513573 / 3146342400000000000000000000 : ℚ),
  (23884074695683935638666531 / 414801000000000000000000000 : ℚ),
  (6873398973046423933648166381 / 113268326400000000000000000000 : ℚ),
  (2227873281218445568303357 / 34959360000000000000000000 : ℚ),
  (113350358477737626608299787729 / 1699024896000000000000000000000 : ℚ),
  (369776141756609692150158187 / 5309452800000000000000000000 : ℚ),
  (1140823181273672136911210491 / 15731712000000000000000000000 : ℚ),
  (1599902827469333932591769479 / 21237811200000000000000000000 : ℚ),
  (8845239853287573566269972321 / 113268326400000000000000000000 : ℚ),
  (9929708792627323280421607 / 122904000000000000000000000 : ℚ),
  (5670464123253955513785094549 / 67960995840000000000000000000 : ℚ),
  (18269852796546369751689786997 / 212378112000000000000000000000 : ℚ),
  (41278535421964159595875499 / 466124800000000000000000000 : ℚ),
  (241666001679143004310921901 / 2654726400000000000000000000 : ℚ),
  (158777091771901405042226052589 / 1699024896000000000000000000000 : ℚ),
  (150734403075202188387008503 / 1573171200000000000000000000 : ℚ),
  (166714783796809626532657510259 / 1699024896000000000000000000000 : ℚ),
  (416363133742991714303779 / 4148010000000000000000000 : ℚ),
  (64546738968217419016349059 / 629268480000000000000000000 : ℚ),
  (2779948956831213968157313333 / 26547264000000000000000000000 : ℚ),
  (2016270511501850297903239031 / 18878054400000000000000000000 : ℚ),
  (11890395812399206653741967 / 109248000000000000000000000 : ℚ),
  (1255216091596540216868791489 / 11326832640000000000000000000 : ℚ),
  (59860531614190015102187629 / 530945280000000000000000000 : ℚ),
  (2404120099605144001721314681 / 20975616000000000000000000000 : ℚ),
  (77274583426815988207166939 / 663681600000000000000000000 : ℚ),
  (40164353127866823521255743169 / 339804979200000000000000000000 : ℚ),
  (188639519338910103854352373 / 1573171200000000000000000000 : ℚ),
  (3442502406857014939639766033 / 28317081600000000000000000000 : ℚ),
  (3270009837711399366138420829 / 26547264000000000000000000000 : ℚ),
  (87210953913038973163896797 / 699187200000000000000000000 : ℚ),
  (2680957488101781996241373221 / 21237811200000000000000000000 : ℚ),
  (7231435664412139887668571043 / 56634163200000000000000000000 : ℚ),
  (5508800501619853493713 / 42675000000000000000000 : ℚ),
  (221615507674370211562176953471 / 1699024896000000000000000000000 : ℚ),
  (373037510010050914220029291 / 2831708160000000000000000000 : ℚ),
  (348679099930230894830287189 / 2621952000000000000000000000 : ℚ),
  (59369972152257440284730849 / 442454400000000000000000000 : ℚ),
  (45986590940399097193825158353 / 339804979200000000000000000000 : ℚ),
  (9936616420835185267613437 / 72832000000000000000000000 : ℚ),
  (46717308998944925632357977017 / 339804979200000000000000000000 : ℚ),
  (1595655548658463673614583 / 11522250000000000000000000 : ℚ),
  (877441744386602973452766899 / 6292684800000000000000000000 : ℚ),
  (5961199355637113582246171731 / 42475622400000000000000000000 : ℚ),
  (1599371132107775328766329883 / 11326832640000000000000000000 : ℚ),
  (9308755345698345038057279 / 65548800000000000000000000 : ℚ),
  (242580366368241244622378364127 / 1699024896000000000000000000000 : ℚ),
  (20316545339023416376339741 / 141585408000000000000000000 : ℚ),
  (8063804682209524756848263 / 55934976000000000000000000 : ℚ),
  (2502436685568594211218293 / 17283375000000000000000000 : ℚ),
  (49396710937469584840255632707 / 339804979200000000000000000000 : ℚ),
  (95636856528184391840283737 / 655488000000000000000000000 : ℚ),
  (49744336177741656142460136487 / 339804979200000000000000000000 : ℚ),
  (10394875727438102564670583 / 70792704000000000000000000 : ℚ),
  (2316271869798432925701176831 / 15731712000000000000000000000 : ℚ),
  (1567270861867490741534458991 / 10618905600000000000000000000 : ℚ),
  (27921730244427200383843532657 / 188780544000000000000000000000 : ℚ),
  (101174565496253548935947 / 682800000000000000000000 : ℚ),
  (504282677330598078068989351 / 3398049792000000000000000000 : ℚ),
  (10519005810116221000054245979 / 70792704000000000000000000000 : ℚ),
  (18718498922281192389459353 / 125853696000000000000000000 : ℚ),
  (658522831863058489920961259 / 4424544000000000000000000000 : ℚ),
  (25297587842538712914443608601 / 169902489600000000000000000000 : ℚ),
  (46853650661140860062224049 / 314634240000000000000000000 : ℚ),
  (252974919984489376418495514269 / 1699024896000000000000000000000 : ℚ),
  (38585227446337505434847 / 259250625000000000000000 : ℚ),
  (173321017815613296104268023 / 1165312000000000000000000000 : ℚ),
  (1262326321111258345094433803 / 8495124480000000000000000000 : ℚ),
  (50432492156660606312569811801 / 339804979200000000000000000000 : ℚ),
  (145714287225015891670013543 / 983232000000000000000000000 : ℚ),
  (12568070129432797069357634729 / 84951244800000000000000000000 : ℚ),
  (31358057531566457785124641603 / 212378112000000000000000000000 : ℚ),
  (185410458367334132145706027 / 1258536960000000000000000000 : ℚ),
  (4876582741517916252906977 / 33184080000000000000000000 : ℚ),
  (82998623882287312756852302643 / 566341632000000000000000000000 : ℚ),
  (12770024883542306827850111 / 87398400000000000000000000 : ℚ),
  (20620161001342251812474593757 / 141585408000000000000000000000 : ℚ),
  (19263630940364419328982941 / 132736320000000000000000000 : ℚ),
  (454902917398721416354632361 / 3146342400000000000000000000 : ℚ),
  (3398081800308162856353983279 / 23597568000000000000000000000 : ℚ),
  (1804578356065985998952221819 / 12585369600000000000000000000 : ℚ),
  (15228447293164060968143 / 106687500000000000000000 : ℚ),
  (12067935674024104206574746773 / 84951244800000000000000000000 : ℚ),
  (1200722386433598958339472207 / 8495124480000000000000000000 : ℚ),
  (196604731515891060716531983 / 1398374400000000000000000000 : ℚ),
  (37117216386896921443340963 / 265472640000000000000000000 : ℚ),
  (236171441631750299892081654133 / 1699024896000000000000000000000 : ℚ),
  (217351087287333537130353049 / 1573171200000000000000000000 : ℚ),
  (46650807407194502565207993463 / 339804979200000000000000000000 : ℚ),
  (90514329343390600777320857 / 663681600000000000000000000 : ℚ),
  (189405567550036498585101749 / 1398374400000000000000000000 : ℚ),
  (5712198305919993571002632867 / 42475622400000000000000000000 : ℚ),
  (2834972945671788818003444923 / 21237811200000000000000000000 : ℚ),
  (964755328365318115279383 / 7283200000000000000000000 : ℚ),
  (55817360253933010326494527369 / 424756224000000000000000000000 : ℚ),
  (2767905436580452714947264517 / 21237811200000000000000000000 : ℚ),
  (677616507364648592538665317 / 5243904000000000000000000000 : ℚ),
  (212515647859974499538743 / 1659204000000000000000000 : ℚ),
  (8625516012243821304561875581 / 67960995840000000000000000000 : ℚ),
  (494476892663402753661911863 / 3932928000000000000000000000 : ℚ),
  (2820600161549202509513941741 / 22653665280000000000000000000 : ℚ),
  (545394579750836479424208121 / 4424544000000000000000000000 : ℚ),
  (170596024766394884715935477 / 1398374400000000000000000000 : ℚ),
  (1281709984232259830267550533 / 10618905600000000000000000000 : ℚ),
  (202830429717394880401103677181 / 1699024896000000000000000000000 : ℚ),
  (580281521053083245274131 / 4916160000000000000000000 : ℚ),
  (198218814099895800547073803819 / 1699024896000000000000000000000 : ℚ),
  (54403225993427608919622917 / 471951360000000000000000000 : ℚ),
  (238820138877432360390161293 / 2097561600000000000000000000 : ℚ),
  (298433639041131329171197249 / 2654726400000000000000000000 : ℚ),
  (502698343802198917418015257 / 4530733056000000000000000000 : ℚ),
  (95672827084865910085210723 / 873984000000000000000000000 : ℚ),
  (36685286191459334326353365111 / 339804979200000000000000000000 : ℚ),
  (245263472544470189316649 / 2304450000000000000000000 : ℚ),
  (30554329298432303020057181 / 291328000000000000000000000 : ℚ),
  (40630097492215626747978953 / 393292800000000000000000000 : ℚ),
  (4320399313912217777809048381 / 42475622400000000000000000000 : ℚ),
  (3280773563692327641510509 / 32774400000000000000000000 : ℚ),
  (33460120893863237211263241883 / 339804979200000000000000000000 : ℚ),
  (2284617709724966761202945687 / 23597568000000000000000000000 : ℚ),
  (11087208818767020806733843 / 116531200000000000000000000 : ℚ),
  (155056915425949201349479567 / 1659204000000000000000000000 : ℚ),
  (3117467827401239958687156547 / 33980497920000000000000000000 : ℚ),
  (377623253337339955041391 / 4195123200000000000000000 : ℚ),
  (149970940449709955179862699887 / 1699024896000000000000000000000 : ℚ),
  (4252735459982954636848391 / 49161600000000000000000000 : ℚ),
  (1066287285311199294763919699 / 12585369600000000000000000000 : ℚ),
  (1761178130505686491759494401 / 21237811200000000000000000000 : ℚ),
  (27562301463920890249732977809 / 339804979200000000000000000000 : ℚ),
  (135333397928509830059041 / 1707000000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1707_k0 : checkTariffAt (1707 / 1000) tar1707 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k1 : checkTariffAt (1707 / 1000) tar1707 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k2 : checkTariffAt (1707 / 1000) tar1707 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k3 : checkTariffAt (1707 / 1000) tar1707 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k4 : checkTariffAt (1707 / 1000) tar1707 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k5 : checkTariffAt (1707 / 1000) tar1707 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k6 : checkTariffAt (1707 / 1000) tar1707 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k7 : checkTariffAt (1707 / 1000) tar1707 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k8 : checkTariffAt (1707 / 1000) tar1707 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k9 : checkTariffAt (1707 / 1000) tar1707 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k10 : checkTariffAt (1707 / 1000) tar1707 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k11 : checkTariffAt (1707 / 1000) tar1707 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k12 : checkTariffAt (1707 / 1000) tar1707 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k13 : checkTariffAt (1707 / 1000) tar1707 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k14 : checkTariffAt (1707 / 1000) tar1707 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k15 : checkTariffAt (1707 / 1000) tar1707 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k16 : checkTariffAt (1707 / 1000) tar1707 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k17 : checkTariffAt (1707 / 1000) tar1707 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k18 : checkTariffAt (1707 / 1000) tar1707 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k19 : checkTariffAt (1707 / 1000) tar1707 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k20 : checkTariffAt (1707 / 1000) tar1707 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k21 : checkTariffAt (1707 / 1000) tar1707 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k22 : checkTariffAt (1707 / 1000) tar1707 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k23 : checkTariffAt (1707 / 1000) tar1707 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k24 : checkTariffAt (1707 / 1000) tar1707 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k25 : checkTariffAt (1707 / 1000) tar1707 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k26 : checkTariffAt (1707 / 1000) tar1707 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k27 : checkTariffAt (1707 / 1000) tar1707 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k28 : checkTariffAt (1707 / 1000) tar1707 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k29 : checkTariffAt (1707 / 1000) tar1707 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k30 : checkTariffAt (1707 / 1000) tar1707 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k31 : checkTariffAt (1707 / 1000) tar1707 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k32 : checkTariffAt (1707 / 1000) tar1707 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k33 : checkTariffAt (1707 / 1000) tar1707 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k34 : checkTariffAt (1707 / 1000) tar1707 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k35 : checkTariffAt (1707 / 1000) tar1707 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k36 : checkTariffAt (1707 / 1000) tar1707 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k37 : checkTariffAt (1707 / 1000) tar1707 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k38 : checkTariffAt (1707 / 1000) tar1707 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k39 : checkTariffAt (1707 / 1000) tar1707 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k40 : checkTariffAt (1707 / 1000) tar1707 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k41 : checkTariffAt (1707 / 1000) tar1707 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k42 : checkTariffAt (1707 / 1000) tar1707 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k43 : checkTariffAt (1707 / 1000) tar1707 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k44 : checkTariffAt (1707 / 1000) tar1707 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k45 : checkTariffAt (1707 / 1000) tar1707 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k46 : checkTariffAt (1707 / 1000) tar1707 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k47 : checkTariffAt (1707 / 1000) tar1707 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k48 : checkTariffAt (1707 / 1000) tar1707 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k49 : checkTariffAt (1707 / 1000) tar1707 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k50 : checkTariffAt (1707 / 1000) tar1707 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k51 : checkTariffAt (1707 / 1000) tar1707 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k52 : checkTariffAt (1707 / 1000) tar1707 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k53 : checkTariffAt (1707 / 1000) tar1707 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k54 : checkTariffAt (1707 / 1000) tar1707 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k55 : checkTariffAt (1707 / 1000) tar1707 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k56 : checkTariffAt (1707 / 1000) tar1707 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k57 : checkTariffAt (1707 / 1000) tar1707 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k58 : checkTariffAt (1707 / 1000) tar1707 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k59 : checkTariffAt (1707 / 1000) tar1707 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k60 : checkTariffAt (1707 / 1000) tar1707 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k61 : checkTariffAt (1707 / 1000) tar1707 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k62 : checkTariffAt (1707 / 1000) tar1707 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k63 : checkTariffAt (1707 / 1000) tar1707 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k64 : checkTariffAt (1707 / 1000) tar1707 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k65 : checkTariffAt (1707 / 1000) tar1707 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k66 : checkTariffAt (1707 / 1000) tar1707 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k67 : checkTariffAt (1707 / 1000) tar1707 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k68 : checkTariffAt (1707 / 1000) tar1707 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k69 : checkTariffAt (1707 / 1000) tar1707 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k70 : checkTariffAt (1707 / 1000) tar1707 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k71 : checkTariffAt (1707 / 1000) tar1707 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k72 : checkTariffAt (1707 / 1000) tar1707 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k73 : checkTariffAt (1707 / 1000) tar1707 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k74 : checkTariffAt (1707 / 1000) tar1707 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k75 : checkTariffAt (1707 / 1000) tar1707 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k76 : checkTariffAt (1707 / 1000) tar1707 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k77 : checkTariffAt (1707 / 1000) tar1707 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k78 : checkTariffAt (1707 / 1000) tar1707 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k79 : checkTariffAt (1707 / 1000) tar1707 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k80 : checkTariffAt (1707 / 1000) tar1707 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k81 : checkTariffAt (1707 / 1000) tar1707 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k82 : checkTariffAt (1707 / 1000) tar1707 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k83 : checkTariffAt (1707 / 1000) tar1707 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k84 : checkTariffAt (1707 / 1000) tar1707 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k85 : checkTariffAt (1707 / 1000) tar1707 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k86 : checkTariffAt (1707 / 1000) tar1707 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k87 : checkTariffAt (1707 / 1000) tar1707 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k88 : checkTariffAt (1707 / 1000) tar1707 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k89 : checkTariffAt (1707 / 1000) tar1707 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k90 : checkTariffAt (1707 / 1000) tar1707 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k91 : checkTariffAt (1707 / 1000) tar1707 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k92 : checkTariffAt (1707 / 1000) tar1707 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k93 : checkTariffAt (1707 / 1000) tar1707 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k94 : checkTariffAt (1707 / 1000) tar1707 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k95 : checkTariffAt (1707 / 1000) tar1707 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k96 : checkTariffAt (1707 / 1000) tar1707 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k97 : checkTariffAt (1707 / 1000) tar1707 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k98 : checkTariffAt (1707 / 1000) tar1707 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k99 : checkTariffAt (1707 / 1000) tar1707 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k100 : checkTariffAt (1707 / 1000) tar1707 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k101 : checkTariffAt (1707 / 1000) tar1707 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k102 : checkTariffAt (1707 / 1000) tar1707 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k103 : checkTariffAt (1707 / 1000) tar1707 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k104 : checkTariffAt (1707 / 1000) tar1707 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k105 : checkTariffAt (1707 / 1000) tar1707 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k106 : checkTariffAt (1707 / 1000) tar1707 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k107 : checkTariffAt (1707 / 1000) tar1707 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k108 : checkTariffAt (1707 / 1000) tar1707 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k109 : checkTariffAt (1707 / 1000) tar1707 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k110 : checkTariffAt (1707 / 1000) tar1707 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k111 : checkTariffAt (1707 / 1000) tar1707 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k112 : checkTariffAt (1707 / 1000) tar1707 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k113 : checkTariffAt (1707 / 1000) tar1707 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k114 : checkTariffAt (1707 / 1000) tar1707 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k115 : checkTariffAt (1707 / 1000) tar1707 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k116 : checkTariffAt (1707 / 1000) tar1707 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k117 : checkTariffAt (1707 / 1000) tar1707 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k118 : checkTariffAt (1707 / 1000) tar1707 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k119 : checkTariffAt (1707 / 1000) tar1707 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k120 : checkTariffAt (1707 / 1000) tar1707 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k121 : checkTariffAt (1707 / 1000) tar1707 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k122 : checkTariffAt (1707 / 1000) tar1707 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k123 : checkTariffAt (1707 / 1000) tar1707 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k124 : checkTariffAt (1707 / 1000) tar1707 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k125 : checkTariffAt (1707 / 1000) tar1707 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k126 : checkTariffAt (1707 / 1000) tar1707 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k127 : checkTariffAt (1707 / 1000) tar1707 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k128 : checkTariffAt (1707 / 1000) tar1707 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k129 : checkTariffAt (1707 / 1000) tar1707 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k130 : checkTariffAt (1707 / 1000) tar1707 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k131 : checkTariffAt (1707 / 1000) tar1707 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k132 : checkTariffAt (1707 / 1000) tar1707 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k133 : checkTariffAt (1707 / 1000) tar1707 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k134 : checkTariffAt (1707 / 1000) tar1707 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k135 : checkTariffAt (1707 / 1000) tar1707 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k136 : checkTariffAt (1707 / 1000) tar1707 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k137 : checkTariffAt (1707 / 1000) tar1707 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k138 : checkTariffAt (1707 / 1000) tar1707 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k139 : checkTariffAt (1707 / 1000) tar1707 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k140 : checkTariffAt (1707 / 1000) tar1707 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k141 : checkTariffAt (1707 / 1000) tar1707 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k142 : checkTariffAt (1707 / 1000) tar1707 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k143 : checkTariffAt (1707 / 1000) tar1707 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1707_k144 : checkTariffAt (1707 / 1000) tar1707 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1707_ok : checkTariffs (1707 / 1000) tar1707 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1707_k0
    tar1707_k1)
    tar1707_k2)
    tar1707_k3)
    tar1707_k4)
    tar1707_k5)
    tar1707_k6)
    tar1707_k7)
    tar1707_k8)
    tar1707_k9)
    tar1707_k10)
    tar1707_k11)
    tar1707_k12)
    tar1707_k13)
    tar1707_k14)
    tar1707_k15)
    tar1707_k16)
    tar1707_k17)
    tar1707_k18)
    tar1707_k19)
    tar1707_k20)
    tar1707_k21)
    tar1707_k22)
    tar1707_k23)
    tar1707_k24)
    tar1707_k25)
    tar1707_k26)
    tar1707_k27)
    tar1707_k28)
    tar1707_k29)
    tar1707_k30)
    tar1707_k31)
    tar1707_k32)
    tar1707_k33)
    tar1707_k34)
    tar1707_k35)
    tar1707_k36)
    tar1707_k37)
    tar1707_k38)
    tar1707_k39)
    tar1707_k40)
    tar1707_k41)
    tar1707_k42)
    tar1707_k43)
    tar1707_k44)
    tar1707_k45)
    tar1707_k46)
    tar1707_k47)
    tar1707_k48)
    tar1707_k49)
    tar1707_k50)
    tar1707_k51)
    tar1707_k52)
    tar1707_k53)
    tar1707_k54)
    tar1707_k55)
    tar1707_k56)
    tar1707_k57)
    tar1707_k58)
    tar1707_k59)
    tar1707_k60)
    tar1707_k61)
    tar1707_k62)
    tar1707_k63)
    tar1707_k64)
    tar1707_k65)
    tar1707_k66)
    tar1707_k67)
    tar1707_k68)
    tar1707_k69)
    tar1707_k70)
    tar1707_k71)
    tar1707_k72)
    tar1707_k73)
    tar1707_k74)
    tar1707_k75)
    tar1707_k76)
    tar1707_k77)
    tar1707_k78)
    tar1707_k79)
    tar1707_k80)
    tar1707_k81)
    tar1707_k82)
    tar1707_k83)
    tar1707_k84)
    tar1707_k85)
    tar1707_k86)
    tar1707_k87)
    tar1707_k88)
    tar1707_k89)
    tar1707_k90)
    tar1707_k91)
    tar1707_k92)
    tar1707_k93)
    tar1707_k94)
    tar1707_k95)
    tar1707_k96)
    tar1707_k97)
    tar1707_k98)
    tar1707_k99)
    tar1707_k100)
    tar1707_k101)
    tar1707_k102)
    tar1707_k103)
    tar1707_k104)
    tar1707_k105)
    tar1707_k106)
    tar1707_k107)
    tar1707_k108)
    tar1707_k109)
    tar1707_k110)
    tar1707_k111)
    tar1707_k112)
    tar1707_k113)
    tar1707_k114)
    tar1707_k115)
    tar1707_k116)
    tar1707_k117)
    tar1707_k118)
    tar1707_k119)
    tar1707_k120)
    tar1707_k121)
    tar1707_k122)
    tar1707_k123)
    tar1707_k124)
    tar1707_k125)
    tar1707_k126)
    tar1707_k127)
    tar1707_k128)
    tar1707_k129)
    tar1707_k130)
    tar1707_k131)
    tar1707_k132)
    tar1707_k133)
    tar1707_k134)
    tar1707_k135)
    tar1707_k136)
    tar1707_k137)
    tar1707_k138)
    tar1707_k139)
    tar1707_k140)
    tar1707_k141)
    tar1707_k142)
    tar1707_k143)
    tar1707_k144)

end Selector
