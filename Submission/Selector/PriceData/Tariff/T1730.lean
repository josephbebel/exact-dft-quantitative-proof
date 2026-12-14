-- Tariff table `tar1730`: the values `tariff (κ/144) (1730/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1730_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1730/1000`. -/
def tar1730 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (228755829457599382896664271 / 57397248000000000000000000000 : ℚ),
  (102200292436065886092775477 / 12914380800000000000000000000 : ℚ),
  (11273394826275061171665137 / 956620800000000000000000000 : ℚ),
  (125901190169515604260725239 / 8071488000000000000000000000 : ℚ),
  (333271781231785798715958241 / 17219174400000000000000000000 : ℚ),
  (55134636622176660951814427 / 2391552000000000000000000000 : ℚ),
  (2758096109975617197459285031 / 103315046400000000000000000000 : ℚ),
  (6110302483686619166522371 / 201787200000000000000000000 : ℚ),
  (23957188438343386809384989 / 708608000000000000000000000 : ℚ),
  (40120332598130072309674979 / 1076198400000000000000000000 : ℚ),
  (467140374434282490412352683 / 11479449600000000000000000000 : ℚ),
  (526747690638006850007027 / 11957760000000000000000000 : ℚ),
  (5435633697085380659476631 / 114794496000000000000000000 : ℚ),
  (3266989555225112945652525881 / 64571904000000000000000000000 : ℚ),
  (205794396854527095467224399 / 3826483200000000000000000000 : ℚ),
  (2392528115030739212753819 / 42039000000000000000000000 : ℚ),
  (2065826538699909241517025377 / 34438348800000000000000000000 : ℚ),
  (1116129656516050949907281 / 17715200000000000000000000 : ℚ),
  (34076276429781996192161531203 / 516575232000000000000000000000 : ℚ),
  (22235794546107483631758137 / 322859520000000000000000000 : ℚ),
  (274439962651000373571246149 / 3826483200000000000000000000 : ℚ),
  (962318011989193287810892303 / 12914380800000000000000000000 : ℚ),
  (399073241607811154417177953 / 5165752320000000000000000000 : ℚ),
  (373384020679943869044007 / 4671000000000000000000000 : ℚ),
  (1706027508541188521318515207 / 20663009280000000000000000000 : ℚ),
  (1099490413755164705684459369 / 12914380800000000000000000000 : ℚ),
  (310563521295237324105883 / 3543040000000000000000000 : ℚ),
  (48492098652139566650245771 / 538099200000000000000000000 : ℚ),
  (47796471992115622032736219093 / 516575232000000000000000000000 : ℚ),
  (5672735170327638742147873 / 59788800000000000000000000 : ℚ),
  (50200395982351422670407133643 / 516575232000000000000000000000 : ℚ),
  (208986283159952943287873 / 2101950000000000000000000 : ℚ),
  (10800979082798389391717999 / 106291200000000000000000000 : ℚ),
  (744407980999252486118328239 / 7174656000000000000000000000 : ℚ),
  (273372155721943367393107141 / 2582876160000000000000000000 : ℚ),
  (1194359653992559006570483 / 11072000000000000000000000 : ℚ),
  (189154440499871255308469371 / 1721917440000000000000000000 : ℚ),
  (96235695270064573761573397 / 860958720000000000000000000 : ℚ),
  (579846156443568149301007 / 5101977600000000000000000 : ℚ),
  (2912620976123658907735163 / 25223400000000000000000000 : ℚ),
  (1682353038715613733675921073 / 14349312000000000000000000000 : ℚ),
  (28450116087020008517583487 / 239155200000000000000000000 : ℚ),
  (623132361240513613744235099 / 5165752320000000000000000000 : ℚ),
  (986684412696702284120311099 / 8071488000000000000000000000 : ℚ),
  (17546252091121645153118819 / 141721600000000000000000000 : ℚ),
  (8092279634758998156841745569 / 64571904000000000000000000000 : ℚ),
  (485143636071319713564261167 / 3826483200000000000000000000 : ℚ),
  (23952798140148942933641 / 186840000000000000000000 : ℚ),
  (743658906357415694126096473 / 5739724800000000000000000000 : ℚ),
  (338041785035998100168298019 / 2582876160000000000000000000 : ℚ),
  (505644555330008609960340167 / 3826483200000000000000000000 : ℚ),
  (71760864399989812331120923 / 538099200000000000000000000 : ℚ),
  (4632917191967960127273632509 / 34438348800000000000000000000 : ℚ),
  (6007558070625471965473737 / 44288000000000000000000000 : ℚ),
  (7062578822868696678942397109 / 51657523200000000000000000000 : ℚ),
  (69487121461712749539018317 / 504468000000000000000000000 : ℚ),
  (11795784909810846777700717 / 85032960000000000000000000 : ℚ),
  (1236963242477720163197561 / 8857600000000000000000000 : ℚ),
  (24198629380534474865910540923 / 172191744000000000000000000000 : ℚ),
  (234786963919518553566647 / 1660800000000000000000000 : ℚ),
  (73436613571992824903505984967 / 516575232000000000000000000000 : ℚ),
  (14764297693623360798675811 / 103315046400000000000000000 : ℚ),
  (814078844841472164557291 / 5668864000000000000000000 : ℚ),
  (4548408601125565568465081 / 31529250000000000000000000 : ℚ),
  (7483623926832705911335026389 / 51657523200000000000000000000 : ℚ),
  (57969482773798320328638949 / 398592000000000000000000000 : ℚ),
  (753979356342505596679915067 / 5165752320000000000000000000 : ℚ),
  (118195119042210434916661361 / 807148800000000000000000000 : ℚ),
  (936659894682518467079085743 / 6377472000000000000000000000 : ℚ),
  (1901796066552297385486453957 / 12914380800000000000000000000 : ℚ),
  (1412078369293774084856320339 / 9566208000000000000000000000 : ℚ),
  (10235929252198713422481 / 69200000000000000000000 : ℚ),
  (637897817891053308873275983 / 4304793600000000000000000000 : ℚ),
  (1064766999421730375243589721 / 7174656000000000000000000000 : ℚ),
  (4548589364917944098159857 / 30611865600000000000000000 : ℚ),
  (600238978847280366833641687 / 4035744000000000000000000000 : ℚ),
  (3844142118287044111689677083 / 25828761600000000000000000000 : ℚ),
  (71217030132687762285397589 / 478310400000000000000000000 : ℚ),
  (25641809410646983526890632491 / 172191744000000000000000000000 : ℚ),
  (1251890273604272007627499 / 8407800000000000000000000 : ℚ),
  (3295898173238517069775077 / 22144000000000000000000000 : ℚ),
  (384186703747605012221520449 / 2582876160000000000000000000 : ℚ),
  (852980148205490385100240021 / 5739724800000000000000000000 : ℚ),
  (11093680727663623447671739 / 74736000000000000000000000 : ℚ),
  (2552381850049804129028057993 / 17219174400000000000000000000 : ℚ),
  (477776298714210255747326167 / 3228595200000000000000000000 : ℚ),
  (113034029437581199230296083 / 765296640000000000000000000 : ℚ),
  (2973942725640102491669143 / 20178720000000000000000000 : ℚ),
  (18987322941495044257797999157 / 129143808000000000000000000000 : ℚ),
  (162352615447164845262573 / 1107200000000000000000000 : ℚ),
  (12587826637692112836505414441 / 86095872000000000000000000000 : ℚ),
  (3921284120512441177872499 / 26904960000000000000000000 : ℚ),
  (277898203149564122102082221 / 1913241600000000000000000000 : ℚ),
  (778736789510476750672953707 / 5380992000000000000000000000 : ℚ),
  (1241124978322095317608478813 / 8609587200000000000000000000 : ℚ),
  (16764098735906392462043 / 116775000000000000000000 : ℚ),
  (14766690649696248766259032601 / 103315046400000000000000000000 : ℚ),
  (306212608878496578982793747 / 2152396800000000000000000000 : ℚ),
  (100318133603992043973791769 / 708608000000000000000000000 : ℚ),
  (9094540669281473631263077 / 64571904000000000000000000 : ℚ),
  (72364436132843614071698148847 / 516575232000000000000000000000 : ℚ),
  (22208778908278044394752427 / 159436800000000000000000000 : ℚ),
  (1192208994121669427546741299 / 8609587200000000000000000000 : ℚ),
  (138853350659719833722910679 / 1008936000000000000000000000 : ℚ),
  (21801778552615682086491223 / 159436800000000000000000000 : ℚ),
  (4385454465201576539150127281 / 32285952000000000000000000000 : ℚ),
  (774240365484352161869108263 / 5739724800000000000000000000 : ℚ),
  (148278971786951107835907 / 1107200000000000000000000 : ℚ),
  (34332836923001440866950806133 / 258287616000000000000000000000 : ℚ),
  (5257386780180539843445523 / 39859200000000000000000000 : ℚ),
  (250338528225216938172465347 / 1913241600000000000000000000 : ℚ),
  (654617893978926158672521 / 5044680000000000000000000 : ℚ),
  (664603300494842040975648067 / 5165752320000000000000000000 : ℚ),
  (7624301330372968207697771 / 59788800000000000000000000 : ℚ),
  (13054791992472477625604291701 / 103315046400000000000000000000 : ℚ),
  (505160205080726771492266757 / 4035744000000000000000000000 : ℚ),
  (702702756137669622226951 / 5668864000000000000000000 : ℚ),
  (1584849823715356122625087213 / 12914380800000000000000000000 : ℚ),
  (62741304384227749476827294671 / 516575232000000000000000000000 : ℚ),
  (56130558867849907149379 / 467100000000000000000000 : ℚ),
  (12279597386300449893448725961 / 103315046400000000000000000000 : ℚ),
  (505897714718765149406270677 / 4304793600000000000000000000 : ℚ),
  (444483756763202531046776969 / 3826483200000000000000000000 : ℚ),
  (231605130955617193335255043 / 2017872000000000000000000000 : ℚ),
  (468517813202400363123311623 / 4132601856000000000000000000 : ℚ),
  (9915453999443357345881163 / 88576000000000000000000000 : ℚ),
  (5707769730792431818726147067 / 51657523200000000000000000000 : ℚ),
  (68746600738565392592831 / 630585000000000000000000 : ℚ),
  (514311676451144810965146653 / 4783104000000000000000000000 : ℚ),
  (342270082061180081737532017 / 3228595200000000000000000000 : ℚ),
  (1349251237688444717712669043 / 12914380800000000000000000000 : ℚ),
  (683723604438199693982389 / 6643200000000000000000000 : ℚ),
  (3490152244008356444585818223 / 34438348800000000000000000000 : ℚ),
  (715667138389292973536362993 / 7174656000000000000000000000 : ℚ),
  (13907756821167577457919153 / 141721600000000000000000000 : ℚ),
  (97362650624770658011368619 / 1008936000000000000000000000 : ℚ),
  (1959836731192934533450783441 / 20663009280000000000000000000 : ℚ),
  (990384159731100274608967 / 10629120000000000000000000 : ℚ),
  (47260105104283979056328023319 / 516575232000000000000000000000 : ℚ),
  (3623312085551384657175673 / 40357440000000000000000000 : ℚ),
  (1684729991591964812038164673 / 19132416000000000000000000000 : ℚ),
  (1114705510314499463255148799 / 12914380800000000000000000000 : ℚ),
  (4368009591553860486141901789 / 51657523200000000000000000000 : ℚ),
  (14321411233247801999449 / 173000000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1730_k0 : checkTariffAt (1730 / 1000) tar1730 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k1 : checkTariffAt (1730 / 1000) tar1730 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k2 : checkTariffAt (1730 / 1000) tar1730 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k3 : checkTariffAt (1730 / 1000) tar1730 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k4 : checkTariffAt (1730 / 1000) tar1730 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k5 : checkTariffAt (1730 / 1000) tar1730 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k6 : checkTariffAt (1730 / 1000) tar1730 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k7 : checkTariffAt (1730 / 1000) tar1730 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k8 : checkTariffAt (1730 / 1000) tar1730 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k9 : checkTariffAt (1730 / 1000) tar1730 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k10 : checkTariffAt (1730 / 1000) tar1730 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k11 : checkTariffAt (1730 / 1000) tar1730 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k12 : checkTariffAt (1730 / 1000) tar1730 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k13 : checkTariffAt (1730 / 1000) tar1730 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k14 : checkTariffAt (1730 / 1000) tar1730 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k15 : checkTariffAt (1730 / 1000) tar1730 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k16 : checkTariffAt (1730 / 1000) tar1730 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k17 : checkTariffAt (1730 / 1000) tar1730 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k18 : checkTariffAt (1730 / 1000) tar1730 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k19 : checkTariffAt (1730 / 1000) tar1730 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k20 : checkTariffAt (1730 / 1000) tar1730 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k21 : checkTariffAt (1730 / 1000) tar1730 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k22 : checkTariffAt (1730 / 1000) tar1730 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k23 : checkTariffAt (1730 / 1000) tar1730 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k24 : checkTariffAt (1730 / 1000) tar1730 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k25 : checkTariffAt (1730 / 1000) tar1730 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k26 : checkTariffAt (1730 / 1000) tar1730 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k27 : checkTariffAt (1730 / 1000) tar1730 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k28 : checkTariffAt (1730 / 1000) tar1730 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k29 : checkTariffAt (1730 / 1000) tar1730 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k30 : checkTariffAt (1730 / 1000) tar1730 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k31 : checkTariffAt (1730 / 1000) tar1730 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k32 : checkTariffAt (1730 / 1000) tar1730 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k33 : checkTariffAt (1730 / 1000) tar1730 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k34 : checkTariffAt (1730 / 1000) tar1730 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k35 : checkTariffAt (1730 / 1000) tar1730 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k36 : checkTariffAt (1730 / 1000) tar1730 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k37 : checkTariffAt (1730 / 1000) tar1730 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k38 : checkTariffAt (1730 / 1000) tar1730 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k39 : checkTariffAt (1730 / 1000) tar1730 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k40 : checkTariffAt (1730 / 1000) tar1730 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k41 : checkTariffAt (1730 / 1000) tar1730 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k42 : checkTariffAt (1730 / 1000) tar1730 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k43 : checkTariffAt (1730 / 1000) tar1730 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k44 : checkTariffAt (1730 / 1000) tar1730 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k45 : checkTariffAt (1730 / 1000) tar1730 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k46 : checkTariffAt (1730 / 1000) tar1730 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k47 : checkTariffAt (1730 / 1000) tar1730 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k48 : checkTariffAt (1730 / 1000) tar1730 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k49 : checkTariffAt (1730 / 1000) tar1730 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k50 : checkTariffAt (1730 / 1000) tar1730 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k51 : checkTariffAt (1730 / 1000) tar1730 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k52 : checkTariffAt (1730 / 1000) tar1730 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k53 : checkTariffAt (1730 / 1000) tar1730 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k54 : checkTariffAt (1730 / 1000) tar1730 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k55 : checkTariffAt (1730 / 1000) tar1730 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k56 : checkTariffAt (1730 / 1000) tar1730 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k57 : checkTariffAt (1730 / 1000) tar1730 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k58 : checkTariffAt (1730 / 1000) tar1730 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k59 : checkTariffAt (1730 / 1000) tar1730 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k60 : checkTariffAt (1730 / 1000) tar1730 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k61 : checkTariffAt (1730 / 1000) tar1730 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k62 : checkTariffAt (1730 / 1000) tar1730 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k63 : checkTariffAt (1730 / 1000) tar1730 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k64 : checkTariffAt (1730 / 1000) tar1730 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k65 : checkTariffAt (1730 / 1000) tar1730 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k66 : checkTariffAt (1730 / 1000) tar1730 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k67 : checkTariffAt (1730 / 1000) tar1730 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k68 : checkTariffAt (1730 / 1000) tar1730 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k69 : checkTariffAt (1730 / 1000) tar1730 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k70 : checkTariffAt (1730 / 1000) tar1730 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k71 : checkTariffAt (1730 / 1000) tar1730 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k72 : checkTariffAt (1730 / 1000) tar1730 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k73 : checkTariffAt (1730 / 1000) tar1730 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k74 : checkTariffAt (1730 / 1000) tar1730 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k75 : checkTariffAt (1730 / 1000) tar1730 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k76 : checkTariffAt (1730 / 1000) tar1730 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k77 : checkTariffAt (1730 / 1000) tar1730 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k78 : checkTariffAt (1730 / 1000) tar1730 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k79 : checkTariffAt (1730 / 1000) tar1730 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k80 : checkTariffAt (1730 / 1000) tar1730 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k81 : checkTariffAt (1730 / 1000) tar1730 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k82 : checkTariffAt (1730 / 1000) tar1730 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k83 : checkTariffAt (1730 / 1000) tar1730 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k84 : checkTariffAt (1730 / 1000) tar1730 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k85 : checkTariffAt (1730 / 1000) tar1730 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k86 : checkTariffAt (1730 / 1000) tar1730 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k87 : checkTariffAt (1730 / 1000) tar1730 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k88 : checkTariffAt (1730 / 1000) tar1730 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k89 : checkTariffAt (1730 / 1000) tar1730 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k90 : checkTariffAt (1730 / 1000) tar1730 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k91 : checkTariffAt (1730 / 1000) tar1730 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k92 : checkTariffAt (1730 / 1000) tar1730 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k93 : checkTariffAt (1730 / 1000) tar1730 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k94 : checkTariffAt (1730 / 1000) tar1730 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k95 : checkTariffAt (1730 / 1000) tar1730 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k96 : checkTariffAt (1730 / 1000) tar1730 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k97 : checkTariffAt (1730 / 1000) tar1730 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k98 : checkTariffAt (1730 / 1000) tar1730 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k99 : checkTariffAt (1730 / 1000) tar1730 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k100 : checkTariffAt (1730 / 1000) tar1730 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k101 : checkTariffAt (1730 / 1000) tar1730 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k102 : checkTariffAt (1730 / 1000) tar1730 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k103 : checkTariffAt (1730 / 1000) tar1730 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k104 : checkTariffAt (1730 / 1000) tar1730 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k105 : checkTariffAt (1730 / 1000) tar1730 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k106 : checkTariffAt (1730 / 1000) tar1730 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k107 : checkTariffAt (1730 / 1000) tar1730 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k108 : checkTariffAt (1730 / 1000) tar1730 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k109 : checkTariffAt (1730 / 1000) tar1730 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k110 : checkTariffAt (1730 / 1000) tar1730 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k111 : checkTariffAt (1730 / 1000) tar1730 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k112 : checkTariffAt (1730 / 1000) tar1730 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k113 : checkTariffAt (1730 / 1000) tar1730 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k114 : checkTariffAt (1730 / 1000) tar1730 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k115 : checkTariffAt (1730 / 1000) tar1730 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k116 : checkTariffAt (1730 / 1000) tar1730 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k117 : checkTariffAt (1730 / 1000) tar1730 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k118 : checkTariffAt (1730 / 1000) tar1730 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k119 : checkTariffAt (1730 / 1000) tar1730 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k120 : checkTariffAt (1730 / 1000) tar1730 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k121 : checkTariffAt (1730 / 1000) tar1730 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k122 : checkTariffAt (1730 / 1000) tar1730 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k123 : checkTariffAt (1730 / 1000) tar1730 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k124 : checkTariffAt (1730 / 1000) tar1730 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k125 : checkTariffAt (1730 / 1000) tar1730 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k126 : checkTariffAt (1730 / 1000) tar1730 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k127 : checkTariffAt (1730 / 1000) tar1730 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k128 : checkTariffAt (1730 / 1000) tar1730 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k129 : checkTariffAt (1730 / 1000) tar1730 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k130 : checkTariffAt (1730 / 1000) tar1730 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k131 : checkTariffAt (1730 / 1000) tar1730 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k132 : checkTariffAt (1730 / 1000) tar1730 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k133 : checkTariffAt (1730 / 1000) tar1730 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k134 : checkTariffAt (1730 / 1000) tar1730 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k135 : checkTariffAt (1730 / 1000) tar1730 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k136 : checkTariffAt (1730 / 1000) tar1730 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k137 : checkTariffAt (1730 / 1000) tar1730 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k138 : checkTariffAt (1730 / 1000) tar1730 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k139 : checkTariffAt (1730 / 1000) tar1730 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k140 : checkTariffAt (1730 / 1000) tar1730 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k141 : checkTariffAt (1730 / 1000) tar1730 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k142 : checkTariffAt (1730 / 1000) tar1730 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k143 : checkTariffAt (1730 / 1000) tar1730 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1730_k144 : checkTariffAt (1730 / 1000) tar1730 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1730_ok : checkTariffs (1730 / 1000) tar1730 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1730_k0
    tar1730_k1)
    tar1730_k2)
    tar1730_k3)
    tar1730_k4)
    tar1730_k5)
    tar1730_k6)
    tar1730_k7)
    tar1730_k8)
    tar1730_k9)
    tar1730_k10)
    tar1730_k11)
    tar1730_k12)
    tar1730_k13)
    tar1730_k14)
    tar1730_k15)
    tar1730_k16)
    tar1730_k17)
    tar1730_k18)
    tar1730_k19)
    tar1730_k20)
    tar1730_k21)
    tar1730_k22)
    tar1730_k23)
    tar1730_k24)
    tar1730_k25)
    tar1730_k26)
    tar1730_k27)
    tar1730_k28)
    tar1730_k29)
    tar1730_k30)
    tar1730_k31)
    tar1730_k32)
    tar1730_k33)
    tar1730_k34)
    tar1730_k35)
    tar1730_k36)
    tar1730_k37)
    tar1730_k38)
    tar1730_k39)
    tar1730_k40)
    tar1730_k41)
    tar1730_k42)
    tar1730_k43)
    tar1730_k44)
    tar1730_k45)
    tar1730_k46)
    tar1730_k47)
    tar1730_k48)
    tar1730_k49)
    tar1730_k50)
    tar1730_k51)
    tar1730_k52)
    tar1730_k53)
    tar1730_k54)
    tar1730_k55)
    tar1730_k56)
    tar1730_k57)
    tar1730_k58)
    tar1730_k59)
    tar1730_k60)
    tar1730_k61)
    tar1730_k62)
    tar1730_k63)
    tar1730_k64)
    tar1730_k65)
    tar1730_k66)
    tar1730_k67)
    tar1730_k68)
    tar1730_k69)
    tar1730_k70)
    tar1730_k71)
    tar1730_k72)
    tar1730_k73)
    tar1730_k74)
    tar1730_k75)
    tar1730_k76)
    tar1730_k77)
    tar1730_k78)
    tar1730_k79)
    tar1730_k80)
    tar1730_k81)
    tar1730_k82)
    tar1730_k83)
    tar1730_k84)
    tar1730_k85)
    tar1730_k86)
    tar1730_k87)
    tar1730_k88)
    tar1730_k89)
    tar1730_k90)
    tar1730_k91)
    tar1730_k92)
    tar1730_k93)
    tar1730_k94)
    tar1730_k95)
    tar1730_k96)
    tar1730_k97)
    tar1730_k98)
    tar1730_k99)
    tar1730_k100)
    tar1730_k101)
    tar1730_k102)
    tar1730_k103)
    tar1730_k104)
    tar1730_k105)
    tar1730_k106)
    tar1730_k107)
    tar1730_k108)
    tar1730_k109)
    tar1730_k110)
    tar1730_k111)
    tar1730_k112)
    tar1730_k113)
    tar1730_k114)
    tar1730_k115)
    tar1730_k116)
    tar1730_k117)
    tar1730_k118)
    tar1730_k119)
    tar1730_k120)
    tar1730_k121)
    tar1730_k122)
    tar1730_k123)
    tar1730_k124)
    tar1730_k125)
    tar1730_k126)
    tar1730_k127)
    tar1730_k128)
    tar1730_k129)
    tar1730_k130)
    tar1730_k131)
    tar1730_k132)
    tar1730_k133)
    tar1730_k134)
    tar1730_k135)
    tar1730_k136)
    tar1730_k137)
    tar1730_k138)
    tar1730_k139)
    tar1730_k140)
    tar1730_k141)
    tar1730_k142)
    tar1730_k143)
    tar1730_k144)

end Selector
