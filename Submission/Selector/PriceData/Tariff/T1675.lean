-- Tariff table `tar1675`: the values `tariff (κ/144) (1675/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1675_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1675/1000`. -/
def tar1675 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (439107538432669094080259 / 106699161600000000000000000 : ℚ),
  (40860683687340022465966387 / 5001523200000000000000000000 : ℚ),
  (166893317273508291742171 / 13721600000000000000000000 : ℚ),
  (5031191145983614917193019 / 312595200000000000000000000 : ℚ),
  (199720315447858248722702329 / 10003046400000000000000000000 : ℚ),
  (5505374725996246257867499 / 231552000000000000000000000 : ℚ),
  (183556119196303974646036427 / 6668697600000000000000000000 : ℚ),
  (2439271965197687614078643 / 78148800000000000000000000 : ℚ),
  (9561335818849815429107753 / 274432000000000000000000000 : ℚ),
  (48023312477519207207483443 / 1250380800000000000000000000 : ℚ),
  (8385100049114429590030355549 / 200060928000000000000000000000 : ℚ),
  (70018061844905495150407 / 1543680000000000000000000 : ℚ),
  (390058828464397092951460247 / 8002437120000000000000000000 : ℚ),
  (108505309578861032514402529 / 2083968000000000000000000000 : ℚ),
  (81996143512265437027455253 / 1481932800000000000000000000 : ℚ),
  (714746261889472740699473 / 12210750000000000000000000 : ℚ),
  (8226202982915491518429781 / 133373952000000000000000000 : ℚ),
  (444314494781762793897243 / 6860800000000000000000000 : ℚ),
  (678057449008067489129236249 / 10003046400000000000000000000 : ℚ),
  (22115857114719645077230363 / 312595200000000000000000000 : ℚ),
  (272874815067102789259671463 / 3704832000000000000000000000 : ℚ),
  (382611386413437015554616233 / 5001523200000000000000000000 : ℚ),
  (1586182843311024762594605057 / 20006092800000000000000000000 : ℚ),
  (47475098189285397787993 / 578880000000000000000000 : ℚ),
  (677647534994560338231900559 / 8002437120000000000000000000 : ℚ),
  (2182906197221806370499994487 / 25007616000000000000000000000 : ℚ),
  (4931033403685120836948281 / 54886400000000000000000000 : ℚ),
  (11545206561054549642388451 / 125038080000000000000000000 : ℚ),
  (526650909546355541270851853 / 5557248000000000000000000000 : ℚ),
  (17995339604909975969831329 / 185241600000000000000000000 : ℚ),
  (19898977183388021069359720879 / 200060928000000000000000000000 : ℚ),
  (49686303391346868285143 / 488430000000000000000000 : ℚ),
  (51339782726172005338374857 / 493977600000000000000000000 : ℚ),
  (221065958544941254856174431 / 2083968000000000000000000000 : ℚ),
  (2164071958704276671020556653 / 20006092800000000000000000000 : ℚ),
  (14767544360590072955237 / 134000000000000000000000 : ℚ),
  (448874042195574889094040649 / 4001218560000000000000000000 : ℚ),
  (7133875750006089749184241 / 62519040000000000000000000 : ℚ),
  (171866524927801102772937001 / 1481932800000000000000000000 : ℚ),
  (230122002328735347313873 / 1953720000000000000000000 : ℚ),
  (7971998519444358773714421569 / 66686976000000000000000000000 : ℚ),
  (22459764950211256424822861 / 185241600000000000000000000 : ℚ),
  (1229310179145711773485200199 / 10003046400000000000000000000 : ℚ),
  (12160658049351945671607017 / 97686000000000000000000000 : ℚ),
  (6917168527210160619389331 / 54886400000000000000000000 : ℚ),
  (354311391527896921844738647 / 2778624000000000000000000000 : ℚ),
  (1289855659582906108226606303 / 10003046400000000000000000000 : ℚ),
  (47152094199186365310607 / 361800000000000000000000 : ℚ),
  (8779603759240119062216229449 / 66686976000000000000000000000 : ℚ),
  (44323244214362548406134273 / 333434880000000000000000000 : ℚ),
  (198805141903569583524017071 / 1481932800000000000000000000 : ℚ),
  (1057543804723300540315733 / 7814880000000000000000000 : ℚ),
  (40440438987231985799753473 / 296386560000000000000000000 : ℚ),
  (1179324749328994480270177 / 8576000000000000000000000 : ℚ),
  (5543033065249318817006059709 / 40012185600000000000000000000 : ℚ),
  (27254882225857299028996717 / 195372000000000000000000000 : ℚ),
  (104047633525473133033876931 / 740966400000000000000000000 : ℚ),
  (1413341102956662800676433 / 10003046400000000000000000 : ℚ),
  (947698495540041391569516961 / 6668697600000000000000000000 : ℚ),
  (1654243782645503540060123 / 11577600000000000000000000 : ℚ),
  (4788338144196169893683465027 / 33343488000000000000000000000 : ℚ),
  (14432559039525872461085381 / 100030464000000000000000000 : ℚ),
  (159070919552889792252439 / 1097728000000000000000000 : ℚ),
  (1776536579931589967812201 / 12210750000000000000000000 : ℚ),
  (730337368696239237042374491 / 5001523200000000000000000000 : ℚ),
  (135698656549904930543906099 / 926208000000000000000000000 : ℚ),
  (43879249946874948615817273 / 298598400000000000000000000 : ℚ),
  (30706390718901050332633289 / 208396800000000000000000000 : ℚ),
  (1094374093253940344984217863 / 7409664000000000000000000000 : ℚ),
  (49348453305105701029230503 / 333434880000000000000000000 : ℚ),
  (7415282027151017711914448939 / 50015232000000000000000000000 : ℚ),
  (1591668160699243433411 / 10720000000000000000000 : ℚ),
  (5947762126965529113176471561 / 40012185600000000000000000000 : ℚ),
  (1240191500775456180203398379 / 8335872000000000000000000000 : ℚ),
  (4412116146053757232300609 / 29638656000000000000000000 : ℚ),
  (6464942440930555071103919 / 43416000000000000000000000 : ℚ),
  (1986045923586011934304286137 / 13337395200000000000000000000 : ℚ),
  (9192150299667772724924411 / 61747200000000000000000000 : ℚ),
  (14883085031929338193268051657 / 100030464000000000000000000000 : ℚ),
  (484075183513948774633183 / 3256200000000000000000000 : ℚ),
  (20376458110741025723806581 / 137216000000000000000000000 : ℚ),
  (14834070747537170574927301 / 100030464000000000000000000 : ℚ),
  (5923891520898517042385983247 / 40012185600000000000000000000 : ℚ),
  (17108163192425630646212899 / 115776000000000000000000000 : ℚ),
  (5899713703586063863524205793 / 40012185600000000000000000000 : ℚ),
  (1226105295919846598659172899 / 8335872000000000000000000000 : ℚ),
  (43476835187285754729485879 / 296386560000000000000000000 : ℚ),
  (457182195636801339956821 / 3125952000000000000000000 : ℚ),
  (9721666500192348388037147909 / 66686976000000000000000000000 : ℚ),
  (124584031212008242507599 / 857600000000000000000000 : ℚ),
  (9651210845492368491427839977 / 66686976000000000000000000000 : ℚ),
  (185423680614533382433597 / 1286400000000000000000000 : ℚ),
  (14179466516224379448027577 / 98795520000000000000000000 : ℚ),
  (3572837653770207438838682029 / 25007616000000000000000000000 : ℚ),
  (1137800695735708429646505047 / 8002437120000000000000000000 : ℚ),
  (5331241955389709391593 / 37687500000000000000000 : ℚ),
  (938302705529414071796482073 / 6668697600000000000000000000 : ℚ),
  (9330330778735091219330443 / 66686976000000000000000000 : ℚ),
  (19085229925515060157590459 / 137216000000000000000000000 : ℚ),
  (17284363347223142421949067 / 125038080000000000000000000 : ℚ),
  (13738611040177435066999465763 / 100030464000000000000000000000 : ℚ),
  (25271359845874902487812937 / 185241600000000000000000000 : ℚ),
  (1355130104390364884582350357 / 10003046400000000000000000000 : ℚ),
  (54740200500272817074921 / 407025000000000000000000 : ℚ),
  (3662970253803341073943897 / 27443200000000000000000000 : ℚ),
  (1655883252048087256068708677 / 12503808000000000000000000000 : ℚ),
  (1051168813813283297654528677 / 8002437120000000000000000000 : ℚ),
  (13963047748487111813911 / 107200000000000000000000 : ℚ),
  (8610581871582834283976615423 / 66686976000000000000000000000 : ℚ),
  (79997944385579816944500641 / 625190400000000000000000000 : ℚ),
  (939306202533639598117580659 / 7409664000000000000000000000 : ℚ),
  (245289068772936118355713 / 1953720000000000000000000 : ℚ),
  (55263157133256399372249971 / 444579840000000000000000000 : ℚ),
  (18992134568555037228118709 / 154368000000000000000000000 : ℚ),
  (4870767236430878139691384613 / 40012185600000000000000000000 : ℚ),
  (15682674643003591929725491 / 130248000000000000000000000 : ℚ),
  (6534469281518236899451483 / 54886400000000000000000000 : ℚ),
  (147141066624224901002499731 / 1250380800000000000000000000 : ℚ),
  (2584661776503082020742848809 / 22228992000000000000000000000 : ℚ),
  (332412812112332220459149 / 2894400000000000000000000 : ℚ),
  (11342950084858202708328289423 / 100030464000000000000000000000 : ℚ),
  (186588435234297013629881647 / 1667174400000000000000000000 : ℚ),
  (54544656512098851584826787 / 493977600000000000000000000 : ℚ),
  (340404640160573788413224437 / 3125952000000000000000000000 : ℚ),
  (42953241956843110489164997 / 400121856000000000000000000 : ℚ),
  (1814371835352444330835359 / 17152000000000000000000000 : ℚ),
  (1389640542857331281502011677 / 13337395200000000000000000000 : ℚ),
  (20876078953487342597581 / 203512500000000000000000 : ℚ),
  (18699208141674954922748507 / 185241600000000000000000000 : ℚ),
  (19864054385611323428489317 / 200060928000000000000000000 : ℚ),
  (19528822911367295290475811859 / 200060928000000000000000000000 : ℚ),
  (740336554683649000708853 / 7718400000000000000000000 : ℚ),
  (753849156593053823107308113 / 8002437120000000000000000000 : ℚ),
  (30678294485393200069441 / 331776000000000000000000 : ℚ),
  (4978859677372179797280649 / 54886400000000000000000000 : ℚ),
  (2896011790673019285915851 / 32562000000000000000000000 : ℚ),
  (348690832707307156052959237 / 4001218560000000000000000000 : ℚ),
  (1053848767629717711046571 / 12349440000000000000000000 : ℚ),
  (4176648048436051907387432419 / 50015232000000000000000000000 : ℚ),
  (2552709105764920439119249 / 31259520000000000000000000 : ℚ),
  (591283631997744109302601063 / 7409664000000000000000000000 : ℚ),
  (389715523532622190584003523 / 5001523200000000000000000000 : ℚ),
  (1520929589859861477023590267 / 20006092800000000000000000000 : ℚ),
  (4965449086162287596623 / 67000000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1675_k0 : checkTariffAt (1675 / 1000) tar1675 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k1 : checkTariffAt (1675 / 1000) tar1675 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k2 : checkTariffAt (1675 / 1000) tar1675 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k3 : checkTariffAt (1675 / 1000) tar1675 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k4 : checkTariffAt (1675 / 1000) tar1675 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k5 : checkTariffAt (1675 / 1000) tar1675 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k6 : checkTariffAt (1675 / 1000) tar1675 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k7 : checkTariffAt (1675 / 1000) tar1675 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k8 : checkTariffAt (1675 / 1000) tar1675 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k9 : checkTariffAt (1675 / 1000) tar1675 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k10 : checkTariffAt (1675 / 1000) tar1675 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k11 : checkTariffAt (1675 / 1000) tar1675 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k12 : checkTariffAt (1675 / 1000) tar1675 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k13 : checkTariffAt (1675 / 1000) tar1675 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k14 : checkTariffAt (1675 / 1000) tar1675 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k15 : checkTariffAt (1675 / 1000) tar1675 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k16 : checkTariffAt (1675 / 1000) tar1675 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k17 : checkTariffAt (1675 / 1000) tar1675 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k18 : checkTariffAt (1675 / 1000) tar1675 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k19 : checkTariffAt (1675 / 1000) tar1675 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k20 : checkTariffAt (1675 / 1000) tar1675 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k21 : checkTariffAt (1675 / 1000) tar1675 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k22 : checkTariffAt (1675 / 1000) tar1675 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k23 : checkTariffAt (1675 / 1000) tar1675 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k24 : checkTariffAt (1675 / 1000) tar1675 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k25 : checkTariffAt (1675 / 1000) tar1675 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k26 : checkTariffAt (1675 / 1000) tar1675 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k27 : checkTariffAt (1675 / 1000) tar1675 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k28 : checkTariffAt (1675 / 1000) tar1675 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k29 : checkTariffAt (1675 / 1000) tar1675 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k30 : checkTariffAt (1675 / 1000) tar1675 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k31 : checkTariffAt (1675 / 1000) tar1675 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k32 : checkTariffAt (1675 / 1000) tar1675 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k33 : checkTariffAt (1675 / 1000) tar1675 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k34 : checkTariffAt (1675 / 1000) tar1675 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k35 : checkTariffAt (1675 / 1000) tar1675 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k36 : checkTariffAt (1675 / 1000) tar1675 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k37 : checkTariffAt (1675 / 1000) tar1675 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k38 : checkTariffAt (1675 / 1000) tar1675 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k39 : checkTariffAt (1675 / 1000) tar1675 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k40 : checkTariffAt (1675 / 1000) tar1675 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k41 : checkTariffAt (1675 / 1000) tar1675 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k42 : checkTariffAt (1675 / 1000) tar1675 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k43 : checkTariffAt (1675 / 1000) tar1675 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k44 : checkTariffAt (1675 / 1000) tar1675 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k45 : checkTariffAt (1675 / 1000) tar1675 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k46 : checkTariffAt (1675 / 1000) tar1675 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k47 : checkTariffAt (1675 / 1000) tar1675 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k48 : checkTariffAt (1675 / 1000) tar1675 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k49 : checkTariffAt (1675 / 1000) tar1675 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k50 : checkTariffAt (1675 / 1000) tar1675 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k51 : checkTariffAt (1675 / 1000) tar1675 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k52 : checkTariffAt (1675 / 1000) tar1675 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k53 : checkTariffAt (1675 / 1000) tar1675 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k54 : checkTariffAt (1675 / 1000) tar1675 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k55 : checkTariffAt (1675 / 1000) tar1675 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k56 : checkTariffAt (1675 / 1000) tar1675 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k57 : checkTariffAt (1675 / 1000) tar1675 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k58 : checkTariffAt (1675 / 1000) tar1675 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k59 : checkTariffAt (1675 / 1000) tar1675 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k60 : checkTariffAt (1675 / 1000) tar1675 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k61 : checkTariffAt (1675 / 1000) tar1675 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k62 : checkTariffAt (1675 / 1000) tar1675 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k63 : checkTariffAt (1675 / 1000) tar1675 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k64 : checkTariffAt (1675 / 1000) tar1675 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k65 : checkTariffAt (1675 / 1000) tar1675 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k66 : checkTariffAt (1675 / 1000) tar1675 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k67 : checkTariffAt (1675 / 1000) tar1675 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k68 : checkTariffAt (1675 / 1000) tar1675 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k69 : checkTariffAt (1675 / 1000) tar1675 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k70 : checkTariffAt (1675 / 1000) tar1675 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k71 : checkTariffAt (1675 / 1000) tar1675 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k72 : checkTariffAt (1675 / 1000) tar1675 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k73 : checkTariffAt (1675 / 1000) tar1675 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k74 : checkTariffAt (1675 / 1000) tar1675 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k75 : checkTariffAt (1675 / 1000) tar1675 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k76 : checkTariffAt (1675 / 1000) tar1675 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k77 : checkTariffAt (1675 / 1000) tar1675 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k78 : checkTariffAt (1675 / 1000) tar1675 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k79 : checkTariffAt (1675 / 1000) tar1675 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k80 : checkTariffAt (1675 / 1000) tar1675 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k81 : checkTariffAt (1675 / 1000) tar1675 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k82 : checkTariffAt (1675 / 1000) tar1675 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k83 : checkTariffAt (1675 / 1000) tar1675 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k84 : checkTariffAt (1675 / 1000) tar1675 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k85 : checkTariffAt (1675 / 1000) tar1675 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k86 : checkTariffAt (1675 / 1000) tar1675 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k87 : checkTariffAt (1675 / 1000) tar1675 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k88 : checkTariffAt (1675 / 1000) tar1675 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k89 : checkTariffAt (1675 / 1000) tar1675 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k90 : checkTariffAt (1675 / 1000) tar1675 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k91 : checkTariffAt (1675 / 1000) tar1675 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k92 : checkTariffAt (1675 / 1000) tar1675 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k93 : checkTariffAt (1675 / 1000) tar1675 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k94 : checkTariffAt (1675 / 1000) tar1675 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k95 : checkTariffAt (1675 / 1000) tar1675 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k96 : checkTariffAt (1675 / 1000) tar1675 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k97 : checkTariffAt (1675 / 1000) tar1675 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k98 : checkTariffAt (1675 / 1000) tar1675 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k99 : checkTariffAt (1675 / 1000) tar1675 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k100 : checkTariffAt (1675 / 1000) tar1675 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k101 : checkTariffAt (1675 / 1000) tar1675 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k102 : checkTariffAt (1675 / 1000) tar1675 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k103 : checkTariffAt (1675 / 1000) tar1675 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k104 : checkTariffAt (1675 / 1000) tar1675 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k105 : checkTariffAt (1675 / 1000) tar1675 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k106 : checkTariffAt (1675 / 1000) tar1675 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k107 : checkTariffAt (1675 / 1000) tar1675 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k108 : checkTariffAt (1675 / 1000) tar1675 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k109 : checkTariffAt (1675 / 1000) tar1675 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k110 : checkTariffAt (1675 / 1000) tar1675 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k111 : checkTariffAt (1675 / 1000) tar1675 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k112 : checkTariffAt (1675 / 1000) tar1675 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k113 : checkTariffAt (1675 / 1000) tar1675 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k114 : checkTariffAt (1675 / 1000) tar1675 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k115 : checkTariffAt (1675 / 1000) tar1675 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k116 : checkTariffAt (1675 / 1000) tar1675 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k117 : checkTariffAt (1675 / 1000) tar1675 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k118 : checkTariffAt (1675 / 1000) tar1675 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k119 : checkTariffAt (1675 / 1000) tar1675 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k120 : checkTariffAt (1675 / 1000) tar1675 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k121 : checkTariffAt (1675 / 1000) tar1675 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k122 : checkTariffAt (1675 / 1000) tar1675 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k123 : checkTariffAt (1675 / 1000) tar1675 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k124 : checkTariffAt (1675 / 1000) tar1675 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k125 : checkTariffAt (1675 / 1000) tar1675 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k126 : checkTariffAt (1675 / 1000) tar1675 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k127 : checkTariffAt (1675 / 1000) tar1675 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k128 : checkTariffAt (1675 / 1000) tar1675 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k129 : checkTariffAt (1675 / 1000) tar1675 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k130 : checkTariffAt (1675 / 1000) tar1675 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k131 : checkTariffAt (1675 / 1000) tar1675 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k132 : checkTariffAt (1675 / 1000) tar1675 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k133 : checkTariffAt (1675 / 1000) tar1675 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k134 : checkTariffAt (1675 / 1000) tar1675 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k135 : checkTariffAt (1675 / 1000) tar1675 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k136 : checkTariffAt (1675 / 1000) tar1675 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k137 : checkTariffAt (1675 / 1000) tar1675 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k138 : checkTariffAt (1675 / 1000) tar1675 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k139 : checkTariffAt (1675 / 1000) tar1675 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k140 : checkTariffAt (1675 / 1000) tar1675 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k141 : checkTariffAt (1675 / 1000) tar1675 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k142 : checkTariffAt (1675 / 1000) tar1675 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k143 : checkTariffAt (1675 / 1000) tar1675 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1675_k144 : checkTariffAt (1675 / 1000) tar1675 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1675_ok : checkTariffs (1675 / 1000) tar1675 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1675_k0
    tar1675_k1)
    tar1675_k2)
    tar1675_k3)
    tar1675_k4)
    tar1675_k5)
    tar1675_k6)
    tar1675_k7)
    tar1675_k8)
    tar1675_k9)
    tar1675_k10)
    tar1675_k11)
    tar1675_k12)
    tar1675_k13)
    tar1675_k14)
    tar1675_k15)
    tar1675_k16)
    tar1675_k17)
    tar1675_k18)
    tar1675_k19)
    tar1675_k20)
    tar1675_k21)
    tar1675_k22)
    tar1675_k23)
    tar1675_k24)
    tar1675_k25)
    tar1675_k26)
    tar1675_k27)
    tar1675_k28)
    tar1675_k29)
    tar1675_k30)
    tar1675_k31)
    tar1675_k32)
    tar1675_k33)
    tar1675_k34)
    tar1675_k35)
    tar1675_k36)
    tar1675_k37)
    tar1675_k38)
    tar1675_k39)
    tar1675_k40)
    tar1675_k41)
    tar1675_k42)
    tar1675_k43)
    tar1675_k44)
    tar1675_k45)
    tar1675_k46)
    tar1675_k47)
    tar1675_k48)
    tar1675_k49)
    tar1675_k50)
    tar1675_k51)
    tar1675_k52)
    tar1675_k53)
    tar1675_k54)
    tar1675_k55)
    tar1675_k56)
    tar1675_k57)
    tar1675_k58)
    tar1675_k59)
    tar1675_k60)
    tar1675_k61)
    tar1675_k62)
    tar1675_k63)
    tar1675_k64)
    tar1675_k65)
    tar1675_k66)
    tar1675_k67)
    tar1675_k68)
    tar1675_k69)
    tar1675_k70)
    tar1675_k71)
    tar1675_k72)
    tar1675_k73)
    tar1675_k74)
    tar1675_k75)
    tar1675_k76)
    tar1675_k77)
    tar1675_k78)
    tar1675_k79)
    tar1675_k80)
    tar1675_k81)
    tar1675_k82)
    tar1675_k83)
    tar1675_k84)
    tar1675_k85)
    tar1675_k86)
    tar1675_k87)
    tar1675_k88)
    tar1675_k89)
    tar1675_k90)
    tar1675_k91)
    tar1675_k92)
    tar1675_k93)
    tar1675_k94)
    tar1675_k95)
    tar1675_k96)
    tar1675_k97)
    tar1675_k98)
    tar1675_k99)
    tar1675_k100)
    tar1675_k101)
    tar1675_k102)
    tar1675_k103)
    tar1675_k104)
    tar1675_k105)
    tar1675_k106)
    tar1675_k107)
    tar1675_k108)
    tar1675_k109)
    tar1675_k110)
    tar1675_k111)
    tar1675_k112)
    tar1675_k113)
    tar1675_k114)
    tar1675_k115)
    tar1675_k116)
    tar1675_k117)
    tar1675_k118)
    tar1675_k119)
    tar1675_k120)
    tar1675_k121)
    tar1675_k122)
    tar1675_k123)
    tar1675_k124)
    tar1675_k125)
    tar1675_k126)
    tar1675_k127)
    tar1675_k128)
    tar1675_k129)
    tar1675_k130)
    tar1675_k131)
    tar1675_k132)
    tar1675_k133)
    tar1675_k134)
    tar1675_k135)
    tar1675_k136)
    tar1675_k137)
    tar1675_k138)
    tar1675_k139)
    tar1675_k140)
    tar1675_k141)
    tar1675_k142)
    tar1675_k143)
    tar1675_k144)

end Selector
