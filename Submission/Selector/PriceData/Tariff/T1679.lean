-- Tariff table `tar1679`: the values `tariff (κ/144) (1679/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1679_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1679/1000`. -/
def tar1679 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (20583529963659288289465288943 / 5013467136000000000000000000000 : ℚ),
  (10215534985716363140292551 / 1253366784000000000000000000 : ℚ),
  (150212074525615317857193251 / 12378931200000000000000000000 : ℚ),
  (419296255548047684517352183 / 26111808000000000000000000000 : ℚ),
  (2219316734557000663053892417 / 111410380800000000000000000000 : ℚ),
  (18353269542905771073444491 / 773683200000000000000000000 : ℚ),
  (27536980446451394815093948357 / 1002693427200000000000000000000 : ℚ),
  (752973862309567253454199 / 24177600000000000000000000 : ℚ),
  (239073745079176701314195961 / 6877184000000000000000000000 : ℚ),
  (4803238549460189685756372337 / 125336678400000000000000000000 : ℚ),
  (7765606832061705742076652137 / 185683968000000000000000000000 : ℚ),
  (1750854211297912832977333 / 38684160000000000000000000 : ℚ),
  (3251306175022310771748920579 / 66846228480000000000000000000 : ℚ),
  (32560456563252484847214903967 / 626683392000000000000000000000 : ℚ),
  (256313248634261568660219613 / 4642099200000000000000000000 : ℚ),
  (11916198898321164665235793 / 203998500000000000000000000 : ℚ),
  (10286228344164869312434521769 / 167115571200000000000000000000 : ℚ),
  (555593271491900196141787 / 8596480000000000000000000 : ℚ),
  (339158627256778332343714637321 / 5013467136000000000000000000000 : ℚ),
  (44249683472062557034959541 / 626683392000000000000000000 : ℚ),
  (1137466906862418170263735001 / 15473664000000000000000000000 : ℚ),
  (531645630873854085796204613 / 6963148800000000000000000000 : ℚ),
  (3593614401858192646934827 / 45411840000000000000000000 : ℚ),
  (927713292475437638769623 / 11333250000000000000000000 : ℚ),
  (8475053794738706010830711779 / 100269342720000000000000000000 : ℚ),
  (2730137605946683705179213923 / 31334169600000000000000000000 : ℚ),
  (123346948979511800838064627 / 1375436800000000000000000000 : ℚ),
  (144402041784140571908528987 / 1566708480000000000000000000 : ℚ),
  (47428377239628476694196493713 / 501346713600000000000000000000 : ℚ),
  (18007126655986039408609303 / 185683968000000000000000000 : ℚ),
  (165937861007249060097945904141 / 1671155712000000000000000000000 : ℚ),
  (1035865075593493399305029 / 10199925000000000000000000 : ℚ),
  (1926659436717306164570767669 / 18568396800000000000000000000 : ℚ),
  (66370465445848001177705432023 / 626683392000000000000000000000 : ℚ),
  (54144666234337222738845080453 / 501346713600000000000000000000 : ℚ),
  (1182373387999091810626337 / 10745600000000000000000000 : ℚ),
  (311983007565755727683911541 / 2785259520000000000000000000 : ℚ),
  (952019736691657478291986513 / 8355778560000000000000000000 : ℚ),
  (10751421560022937679262805739 / 92841984000000000000000000000 : ℚ),
  (2879226364771634584191553 / 24479820000000000000000000 : ℚ),
  (598479634511745655528964276117 / 5013467136000000000000000000000 : ℚ),
  (140513986781235691282938833 / 1160524800000000000000000000 : ℚ),
  (61528938464156767631036010383 / 501346713600000000000000000000 : ℚ),
  (9738875086114811605477327861 / 78335424000000000000000000000 : ℚ),
  (86559368511452012584187361 / 687718400000000000000000000 : ℚ),
  (3470001592349089839135573977 / 27247104000000000000000000000 : ℚ),
  (43045136978867772907062989563 / 334231142400000000000000000000 : ℚ),
  (47208453737146428323209 / 362664000000000000000000 : ℚ),
  (659279728070053236875885966449 / 5013467136000000000000000000000 : ℚ),
  (832111091804209900047806983 / 6266833920000000000000000000 : ℚ),
  (24882916670660030280035259257 / 185683968000000000000000000000 : ℚ),
  (352984910713562337473791721 / 2611180800000000000000000000 : ℚ),
  (27334695988295040190317236269 / 200538685440000000000000000000 : ℚ),
  (118098349478939200897450887 / 859648000000000000000000000 : ℚ),
  (11564654695372736237699715367 / 83557785600000000000000000000 : ℚ),
  (10109349981553481096794597 / 72532800000000000000000000 : ℚ),
  (868380626462168547092631989 / 6189465600000000000000000000 : ℚ),
  (17694279386044608237007288039 / 125336678400000000000000000000 : ℚ),
  (355954337526964231870287800501 / 2506733568000000000000000000000 : ℚ),
  (82847525774743694466463981 / 580262400000000000000000000 : ℚ),
  (239818283430930730115928574549 / 1671155712000000000000000000000 : ℚ),
  (722867204695549553738299499 / 5013467136000000000000000000 : ℚ),
  (1991883531036039111451459 / 13754368000000000000000000 : ℚ),
  (14831131027778026158698899 / 101999250000000000000000000 : ℚ),
  (146336741671676160212765658373 / 1002693427200000000000000000000 : ℚ),
  (1699433601560951989763827027 / 11605248000000000000000000000 : ℚ),
  (16364366385930144662871544979 / 111410380800000000000000000000 : ℚ),
  (256392064851898625364917017 / 1740787200000000000000000000 : ℚ),
  (297985196803957467357231953 / 2018304000000000000000000000 : ℚ),
  (772663206938160469197620711 / 5222361600000000000000000000 : ℚ),
  (743095450911663935765780353751 / 5013467136000000000000000000000 : ℚ),
  (99694239421454074862159 / 671600000000000000000000 : ℚ),
  (510351251349604597760168699 / 3433881600000000000000000000 : ℚ),
  (93224422984249709838854396687 / 626683392000000000000000000000 : ℚ),
  (368525021409677688661499603 / 2475786240000000000000000000 : ℚ),
  (1944057748872824349614626159 / 13055904000000000000000000000 : ℚ),
  (149312481434917033012951968187 / 1002693427200000000000000000000 : ℚ),
  (230369713222536992161944709 / 1547366400000000000000000000 : ℚ),
  (373013289865973696424785213351 / 2506733568000000000000000000000 : ℚ),
  (36398952735610555370954599 / 244798200000000000000000000 : ℚ),
  (25537442058446571407922667 / 171929600000000000000000000 : ℚ),
  (6197436514083893581612917217 / 41778892800000000000000000000 : ℚ),
  (148502859234252965452263611053 / 1002693427200000000000000000000 : ℚ),
  (428900224161321777795590633 / 2901312000000000000000000000 : ℚ),
  (3286979072877235182029018417 / 22282076160000000000000000000 : ℚ),
  (1707889922981804253153981137 / 11605248000000000000000000000 : ℚ),
  (272539293918450128622172207 / 1856839680000000000000000000 : ℚ),
  (1061509365724129116149693 / 7253280000000000000000000 : ℚ),
  (20316334149498618089112927553 / 139262976000000000000000000000 : ℚ),
  (24995761460080333399761011 / 171929600000000000000000000 : ℚ),
  (121030406897563542608895536591 / 835577856000000000000000000000 : ℚ),
  (98275568511185749232191343 / 681177600000000000000000000 : ℚ),
  (444602268780606651679204397 / 3094732800000000000000000000 : ℚ),
  (89628369586551491891069976361 / 626683392000000000000000000000 : ℚ),
  (47574937902404663547456389609 / 334231142400000000000000000000 : ℚ),
  (535036477799391075873143 / 3777750000000000000000000 : ℚ),
  (23543464583871703054235301689 / 167115571200000000000000000000 : ℚ),
  (3511953831226698233620253489 / 25067335680000000000000000000 : ℚ),
  (478951692796526149855825937 / 3438592000000000000000000000 : ℚ),
  (216896366330648006587810957 / 1566708480000000000000000000 : ℚ),
  (689663204727452949074862159769 / 5013467136000000000000000000000 : ℚ),
  (3524167119515455565770763 / 25789440000000000000000000 : ℚ),
  (45358336063565489764578315947 / 334231142400000000000000000000 : ℚ),
  (1319328277825395176486005879 / 9791928000000000000000000000 : ℚ),
  (4966394151066078557221671209 / 37136793600000000000000000000 : ℚ),
  (6929983784874051116450173321 / 52223616000000000000000000000 : ℚ),
  (5279550226316957653942848277 / 40107737088000000000000000000 : ℚ),
  (701368753640748421869593 / 5372800000000000000000000 : ℚ),
  (648832733617654213002111738079 / 5013467136000000000000000000000 : ℚ),
  (535883608709682760716651713 / 4177889280000000000000000000 : ℚ),
  (23597999323851886342460879203 / 185683968000000000000000000000 : ℚ),
  (616300450665880588245803 / 4895964000000000000000000 : ℚ),
  (115722099555941460038068349 / 928419840000000000000000000 : ℚ),
  (2863754499086457565538652427 / 23210496000000000000000000000 : ℚ),
  (443556898089941935912649987 / 3632947200000000000000000000 : ℚ),
  (2365288785077008421946507463 / 19583856000000000000000000000 : ℚ),
  (164276856676142019462585779 / 1375436800000000000000000000 : ℚ),
  (295968047600430279359287801 / 2506733568000000000000000000 : ℚ),
  (73119589347616439748592276589 / 626683392000000000000000000000 : ℚ),
  (4180070327421309609310111 / 36266400000000000000000000 : ℚ),
  (285313315212679417535239292573 / 2506733568000000000000000000000 : ℚ),
  (7040996821936338309711644803 / 62668339200000000000000000000 : ℚ),
  (45746021918486635781541917 / 412631040000000000000000000 : ℚ),
  (951791289228185923415266411 / 8703936000000000000000000000 : ℚ),
  (1441425272646426157019823457 / 13369245696000000000000000000 : ℚ),
  (91345014555100841426666887 / 859648000000000000000000000 : ℚ),
  (20992103682008205425054355283 / 200538685440000000000000000000 : ℚ),
  (788531092895461960989019 / 7649943750000000000000000 : ℚ),
  (4709568609523946002356249593 / 46420992000000000000000000000 : ℚ),
  (4169912099605121718607380433 / 41778892800000000000000000000 : ℚ),
  (492041696408712066484923140287 / 5013467136000000000000000000000 : ℚ),
  (4664274378377571505017953 / 48355200000000000000000000 : ℚ),
  (95008416197612560533217571501 / 1002693427200000000000000000000 : ℚ),
  (58299230436239456482946326867 / 626683392000000000000000000000 : ℚ),
  (15694411964394921083443517 / 171929600000000000000000000 : ℚ),
  (32465964840118325463095827 / 362664000000000000000000000 : ℚ),
  (109969239585135522103538537 / 1253366784000000000000000000 : ℚ),
  (346902741113189494047539 / 4036608000000000000000000 : ℚ),
  (1735555544798956766418979987 / 20631552000000000000000000000 : ℚ),
  (1289184652318192481529272161 / 15667084800000000000000000000 : ℚ),
  (207434269863833449843412183 / 2578944000000000000000000000 : ℚ),
  (4923514068056075522799249907 / 62668339200000000000000000000 : ℚ),
  (800890678974817711740935683 / 10444723200000000000000000000 : ℚ),
  (125550952321307833676509 / 1679000000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1679_k0 : checkTariffAt (1679 / 1000) tar1679 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k1 : checkTariffAt (1679 / 1000) tar1679 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k2 : checkTariffAt (1679 / 1000) tar1679 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k3 : checkTariffAt (1679 / 1000) tar1679 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k4 : checkTariffAt (1679 / 1000) tar1679 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k5 : checkTariffAt (1679 / 1000) tar1679 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k6 : checkTariffAt (1679 / 1000) tar1679 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k7 : checkTariffAt (1679 / 1000) tar1679 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k8 : checkTariffAt (1679 / 1000) tar1679 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k9 : checkTariffAt (1679 / 1000) tar1679 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k10 : checkTariffAt (1679 / 1000) tar1679 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k11 : checkTariffAt (1679 / 1000) tar1679 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k12 : checkTariffAt (1679 / 1000) tar1679 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k13 : checkTariffAt (1679 / 1000) tar1679 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k14 : checkTariffAt (1679 / 1000) tar1679 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k15 : checkTariffAt (1679 / 1000) tar1679 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k16 : checkTariffAt (1679 / 1000) tar1679 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k17 : checkTariffAt (1679 / 1000) tar1679 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k18 : checkTariffAt (1679 / 1000) tar1679 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k19 : checkTariffAt (1679 / 1000) tar1679 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k20 : checkTariffAt (1679 / 1000) tar1679 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k21 : checkTariffAt (1679 / 1000) tar1679 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k22 : checkTariffAt (1679 / 1000) tar1679 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k23 : checkTariffAt (1679 / 1000) tar1679 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k24 : checkTariffAt (1679 / 1000) tar1679 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k25 : checkTariffAt (1679 / 1000) tar1679 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k26 : checkTariffAt (1679 / 1000) tar1679 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k27 : checkTariffAt (1679 / 1000) tar1679 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k28 : checkTariffAt (1679 / 1000) tar1679 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k29 : checkTariffAt (1679 / 1000) tar1679 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k30 : checkTariffAt (1679 / 1000) tar1679 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k31 : checkTariffAt (1679 / 1000) tar1679 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k32 : checkTariffAt (1679 / 1000) tar1679 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k33 : checkTariffAt (1679 / 1000) tar1679 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k34 : checkTariffAt (1679 / 1000) tar1679 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k35 : checkTariffAt (1679 / 1000) tar1679 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k36 : checkTariffAt (1679 / 1000) tar1679 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k37 : checkTariffAt (1679 / 1000) tar1679 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k38 : checkTariffAt (1679 / 1000) tar1679 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k39 : checkTariffAt (1679 / 1000) tar1679 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k40 : checkTariffAt (1679 / 1000) tar1679 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k41 : checkTariffAt (1679 / 1000) tar1679 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k42 : checkTariffAt (1679 / 1000) tar1679 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k43 : checkTariffAt (1679 / 1000) tar1679 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k44 : checkTariffAt (1679 / 1000) tar1679 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k45 : checkTariffAt (1679 / 1000) tar1679 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k46 : checkTariffAt (1679 / 1000) tar1679 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k47 : checkTariffAt (1679 / 1000) tar1679 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k48 : checkTariffAt (1679 / 1000) tar1679 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k49 : checkTariffAt (1679 / 1000) tar1679 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k50 : checkTariffAt (1679 / 1000) tar1679 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k51 : checkTariffAt (1679 / 1000) tar1679 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k52 : checkTariffAt (1679 / 1000) tar1679 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k53 : checkTariffAt (1679 / 1000) tar1679 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k54 : checkTariffAt (1679 / 1000) tar1679 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k55 : checkTariffAt (1679 / 1000) tar1679 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k56 : checkTariffAt (1679 / 1000) tar1679 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k57 : checkTariffAt (1679 / 1000) tar1679 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k58 : checkTariffAt (1679 / 1000) tar1679 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k59 : checkTariffAt (1679 / 1000) tar1679 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k60 : checkTariffAt (1679 / 1000) tar1679 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k61 : checkTariffAt (1679 / 1000) tar1679 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k62 : checkTariffAt (1679 / 1000) tar1679 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k63 : checkTariffAt (1679 / 1000) tar1679 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k64 : checkTariffAt (1679 / 1000) tar1679 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k65 : checkTariffAt (1679 / 1000) tar1679 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k66 : checkTariffAt (1679 / 1000) tar1679 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k67 : checkTariffAt (1679 / 1000) tar1679 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k68 : checkTariffAt (1679 / 1000) tar1679 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k69 : checkTariffAt (1679 / 1000) tar1679 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k70 : checkTariffAt (1679 / 1000) tar1679 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k71 : checkTariffAt (1679 / 1000) tar1679 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k72 : checkTariffAt (1679 / 1000) tar1679 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k73 : checkTariffAt (1679 / 1000) tar1679 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k74 : checkTariffAt (1679 / 1000) tar1679 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k75 : checkTariffAt (1679 / 1000) tar1679 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k76 : checkTariffAt (1679 / 1000) tar1679 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k77 : checkTariffAt (1679 / 1000) tar1679 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k78 : checkTariffAt (1679 / 1000) tar1679 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k79 : checkTariffAt (1679 / 1000) tar1679 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k80 : checkTariffAt (1679 / 1000) tar1679 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k81 : checkTariffAt (1679 / 1000) tar1679 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k82 : checkTariffAt (1679 / 1000) tar1679 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k83 : checkTariffAt (1679 / 1000) tar1679 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k84 : checkTariffAt (1679 / 1000) tar1679 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k85 : checkTariffAt (1679 / 1000) tar1679 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k86 : checkTariffAt (1679 / 1000) tar1679 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k87 : checkTariffAt (1679 / 1000) tar1679 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k88 : checkTariffAt (1679 / 1000) tar1679 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k89 : checkTariffAt (1679 / 1000) tar1679 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k90 : checkTariffAt (1679 / 1000) tar1679 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k91 : checkTariffAt (1679 / 1000) tar1679 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k92 : checkTariffAt (1679 / 1000) tar1679 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k93 : checkTariffAt (1679 / 1000) tar1679 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k94 : checkTariffAt (1679 / 1000) tar1679 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k95 : checkTariffAt (1679 / 1000) tar1679 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k96 : checkTariffAt (1679 / 1000) tar1679 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k97 : checkTariffAt (1679 / 1000) tar1679 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k98 : checkTariffAt (1679 / 1000) tar1679 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k99 : checkTariffAt (1679 / 1000) tar1679 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k100 : checkTariffAt (1679 / 1000) tar1679 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k101 : checkTariffAt (1679 / 1000) tar1679 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k102 : checkTariffAt (1679 / 1000) tar1679 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k103 : checkTariffAt (1679 / 1000) tar1679 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k104 : checkTariffAt (1679 / 1000) tar1679 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k105 : checkTariffAt (1679 / 1000) tar1679 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k106 : checkTariffAt (1679 / 1000) tar1679 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k107 : checkTariffAt (1679 / 1000) tar1679 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k108 : checkTariffAt (1679 / 1000) tar1679 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k109 : checkTariffAt (1679 / 1000) tar1679 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k110 : checkTariffAt (1679 / 1000) tar1679 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k111 : checkTariffAt (1679 / 1000) tar1679 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k112 : checkTariffAt (1679 / 1000) tar1679 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k113 : checkTariffAt (1679 / 1000) tar1679 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k114 : checkTariffAt (1679 / 1000) tar1679 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k115 : checkTariffAt (1679 / 1000) tar1679 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k116 : checkTariffAt (1679 / 1000) tar1679 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k117 : checkTariffAt (1679 / 1000) tar1679 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k118 : checkTariffAt (1679 / 1000) tar1679 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k119 : checkTariffAt (1679 / 1000) tar1679 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k120 : checkTariffAt (1679 / 1000) tar1679 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k121 : checkTariffAt (1679 / 1000) tar1679 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k122 : checkTariffAt (1679 / 1000) tar1679 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k123 : checkTariffAt (1679 / 1000) tar1679 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k124 : checkTariffAt (1679 / 1000) tar1679 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k125 : checkTariffAt (1679 / 1000) tar1679 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k126 : checkTariffAt (1679 / 1000) tar1679 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k127 : checkTariffAt (1679 / 1000) tar1679 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k128 : checkTariffAt (1679 / 1000) tar1679 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k129 : checkTariffAt (1679 / 1000) tar1679 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k130 : checkTariffAt (1679 / 1000) tar1679 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k131 : checkTariffAt (1679 / 1000) tar1679 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k132 : checkTariffAt (1679 / 1000) tar1679 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k133 : checkTariffAt (1679 / 1000) tar1679 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k134 : checkTariffAt (1679 / 1000) tar1679 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k135 : checkTariffAt (1679 / 1000) tar1679 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k136 : checkTariffAt (1679 / 1000) tar1679 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k137 : checkTariffAt (1679 / 1000) tar1679 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k138 : checkTariffAt (1679 / 1000) tar1679 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k139 : checkTariffAt (1679 / 1000) tar1679 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k140 : checkTariffAt (1679 / 1000) tar1679 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k141 : checkTariffAt (1679 / 1000) tar1679 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k142 : checkTariffAt (1679 / 1000) tar1679 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k143 : checkTariffAt (1679 / 1000) tar1679 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1679_k144 : checkTariffAt (1679 / 1000) tar1679 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1679_ok : checkTariffs (1679 / 1000) tar1679 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1679_k0
    tar1679_k1)
    tar1679_k2)
    tar1679_k3)
    tar1679_k4)
    tar1679_k5)
    tar1679_k6)
    tar1679_k7)
    tar1679_k8)
    tar1679_k9)
    tar1679_k10)
    tar1679_k11)
    tar1679_k12)
    tar1679_k13)
    tar1679_k14)
    tar1679_k15)
    tar1679_k16)
    tar1679_k17)
    tar1679_k18)
    tar1679_k19)
    tar1679_k20)
    tar1679_k21)
    tar1679_k22)
    tar1679_k23)
    tar1679_k24)
    tar1679_k25)
    tar1679_k26)
    tar1679_k27)
    tar1679_k28)
    tar1679_k29)
    tar1679_k30)
    tar1679_k31)
    tar1679_k32)
    tar1679_k33)
    tar1679_k34)
    tar1679_k35)
    tar1679_k36)
    tar1679_k37)
    tar1679_k38)
    tar1679_k39)
    tar1679_k40)
    tar1679_k41)
    tar1679_k42)
    tar1679_k43)
    tar1679_k44)
    tar1679_k45)
    tar1679_k46)
    tar1679_k47)
    tar1679_k48)
    tar1679_k49)
    tar1679_k50)
    tar1679_k51)
    tar1679_k52)
    tar1679_k53)
    tar1679_k54)
    tar1679_k55)
    tar1679_k56)
    tar1679_k57)
    tar1679_k58)
    tar1679_k59)
    tar1679_k60)
    tar1679_k61)
    tar1679_k62)
    tar1679_k63)
    tar1679_k64)
    tar1679_k65)
    tar1679_k66)
    tar1679_k67)
    tar1679_k68)
    tar1679_k69)
    tar1679_k70)
    tar1679_k71)
    tar1679_k72)
    tar1679_k73)
    tar1679_k74)
    tar1679_k75)
    tar1679_k76)
    tar1679_k77)
    tar1679_k78)
    tar1679_k79)
    tar1679_k80)
    tar1679_k81)
    tar1679_k82)
    tar1679_k83)
    tar1679_k84)
    tar1679_k85)
    tar1679_k86)
    tar1679_k87)
    tar1679_k88)
    tar1679_k89)
    tar1679_k90)
    tar1679_k91)
    tar1679_k92)
    tar1679_k93)
    tar1679_k94)
    tar1679_k95)
    tar1679_k96)
    tar1679_k97)
    tar1679_k98)
    tar1679_k99)
    tar1679_k100)
    tar1679_k101)
    tar1679_k102)
    tar1679_k103)
    tar1679_k104)
    tar1679_k105)
    tar1679_k106)
    tar1679_k107)
    tar1679_k108)
    tar1679_k109)
    tar1679_k110)
    tar1679_k111)
    tar1679_k112)
    tar1679_k113)
    tar1679_k114)
    tar1679_k115)
    tar1679_k116)
    tar1679_k117)
    tar1679_k118)
    tar1679_k119)
    tar1679_k120)
    tar1679_k121)
    tar1679_k122)
    tar1679_k123)
    tar1679_k124)
    tar1679_k125)
    tar1679_k126)
    tar1679_k127)
    tar1679_k128)
    tar1679_k129)
    tar1679_k130)
    tar1679_k131)
    tar1679_k132)
    tar1679_k133)
    tar1679_k134)
    tar1679_k135)
    tar1679_k136)
    tar1679_k137)
    tar1679_k138)
    tar1679_k139)
    tar1679_k140)
    tar1679_k141)
    tar1679_k142)
    tar1679_k143)
    tar1679_k144)

end Selector
