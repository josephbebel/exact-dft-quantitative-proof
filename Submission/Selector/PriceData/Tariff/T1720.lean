-- Tariff table `tar1720`: the values `tariff (κ/144) (1720/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1720_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1720/1000`. -/
def tar1720 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (514679108681760297596723201 / 128397312000000000000000000000 : ℚ),
  (25547922550477872569530909 / 3209932800000000000000000000 : ℚ),
  (626220074665133736856847 / 52838400000000000000000000 : ℚ),
  (7867480789117447447163959 / 501552000000000000000000000 : ℚ),
  (499800214269636650670647573 / 25679462400000000000000000000 : ℚ),
  (13780078463619620590827457 / 594432000000000000000000000 : ℚ),
  (344656784024923162228569197 / 12839731200000000000000000000 : ℚ),
  (1527038985317728136712917 / 50155200000000000000000000 : ℚ),
  (5986913324442288007853979 / 176128000000000000000000000 : ℚ),
  (120307394336442147235498247 / 3209932800000000000000000000 : ℚ),
  (2626368249775448870203483301 / 64198656000000000000000000000 : ℚ),
  (14623949904026436925051 / 330240000000000000000000 : ℚ),
  (122229441657436110040975331 / 2567946240000000000000000000 : ℚ),
  (272074546855718843442544987 / 5349888000000000000000000000 : ℚ),
  (10282600431676665126125983 / 190218240000000000000000000 : ℚ),
  (531277772049685137301 / 9288000000000000000000 : ℚ),
  (309627569525339581999921807 / 5135892480000000000000000000 : ℚ),
  (278795828194073671867371 / 4403200000000000000000000 : ℚ),
  (88660325401238127319836469 / 1337472000000000000000000000 : ℚ),
  (1388409492634874983060853 / 20062080000000000000000000 : ℚ),
  (12692719620337278853966479 / 176128000000000000000000000 : ℚ),
  (120161566905974706403892923 / 1604966400000000000000000000 : ℚ),
  (996563840817173247750039383 / 12839731200000000000000000000 : ℚ),
  (745887732506546866203653 / 9288000000000000000000000 : ℚ),
  (106494872419719589929988373 / 1283973120000000000000000000 : ℚ),
  (1372583247698393065658008457 / 16049664000000000000000000000 : ℚ),
  (1550714805522620496218347 / 17612800000000000000000000 : ℚ),
  (2017646804300483867384837 / 22291200000000000000000000 : ℚ),
  (11931494251541246088408345557 / 128397312000000000000000000000 : ℚ),
  (1132803886704080892040577 / 11888640000000000000000000 : ℚ),
  (12530034604071150649552834721 / 128397312000000000000000000000 : ℚ),
  (156479232537417594903703 / 1567350000000000000000000 : ℚ),
  (2156467768666665357950869 / 21135360000000000000000000 : ℚ),
  (139326578933371939732483981 / 1337472000000000000000000000 : ℚ),
  (909549145383321238903974433 / 8559820800000000000000000000 : ℚ),
  (298015861181232401150999 / 2752000000000000000000000 : ℚ),
  (283167086184210021757287533 / 2567946240000000000000000000 : ℚ),
  (7202823477648882941401231 / 64198656000000000000000000 : ℚ),
  (21697981538913392203340201 / 190218240000000000000000000 : ℚ),
  (1937481550104791143335011 / 16718400000000000000000000 : ℚ),
  (7553421074969533597030110761 / 64198656000000000000000000000 : ℚ),
  (525621488657249572880007 / 4403200000000000000000000 : ℚ),
  (72282482992587536564598157 / 597196800000000000000000000 : ℚ),
  (123028989262939330026882067 / 1003104000000000000000000000 : ℚ),
  (546916609346375882992683 / 4403200000000000000000000 : ℚ),
  (403547572766505468140454997 / 3209932800000000000000000000 : ℚ),
  (816459545164084651096124147 / 6419865600000000000000000000 : ℚ),
  (14928737518772169806401 / 116100000000000000000000 : ℚ),
  (1668433602702776166120573301 / 12839731200000000000000000000 : ℚ),
  (2106533620242601676194301 / 16049664000000000000000000 : ℚ),
  (15753543414421478039594917 / 118886400000000000000000000 : ℚ),
  (214613112431336978786923 / 1604966400000000000000000 : ℚ),
  (3463594992793183929198634949 / 25679462400000000000000000000 : ℚ),
  (748484437333789411026893 / 5504000000000000000000000 : ℚ),
  (391046657471312136558623207 / 2853273600000000000000000000 : ℚ),
  (6924757785425683519883777 / 50155200000000000000000000 : ℚ),
  (66116768494450334281218239 / 475545600000000000000000000 : ℚ),
  (112309901263841678428034923 / 802483200000000000000000000 : ℚ),
  (1130099524515383302133030221 / 8024832000000000000000000000 : ℚ),
  (526261423412811512786203 / 3715200000000000000000000 : ℚ),
  (6095878171638254797604090359 / 42799104000000000000000000000 : ℚ),
  (18381755034336662299075673 / 128397312000000000000000000 : ℚ),
  (101344308265697926665343 / 704512000000000000000000 : ℚ),
  (125816610554457152893859 / 870750000000000000000000 : ℚ),
  (186290413638579262004986519 / 1283973120000000000000000000 : ℚ),
  (43286867370993816979073531 / 297216000000000000000000000 : ℚ),
  (625503841863076464077266321 / 4279910400000000000000000000 : ℚ),
  (653633764378790573538397 / 4458240000000000000000000 : ℚ),
  (233068936393847547881950643 / 1585152000000000000000000000 : ℚ),
  (47317388717406577666966853 / 320993280000000000000000000 : ℚ),
  (9484906754474439183779898817 / 64198656000000000000000000000 : ℚ),
  (2546189708566022656421 / 17200000000000000000000 : ℚ),
  (3807834915298214883599549609 / 25679462400000000000000000000 : ℚ),
  (2383221388027391634682021793 / 16049664000000000000000000000 : ℚ),
  (1131083908428300338468851 / 7608729600000000000000000 : ℚ),
  (99494954994741996463898281 / 668736000000000000000000000 : ℚ),
  (212375441360854421432069719 / 1426636800000000000000000000 : ℚ),
  (655670905811539533240819 / 4403200000000000000000000 : ℚ),
  (1911980075148961115519077349 / 12839731200000000000000000000 : ℚ),
  (933356884572477740444141 / 6269400000000000000000000 : ℚ),
  (6551939758394748516537651 / 44032000000000000000000000 : ℚ),
  (79544878650224663163771439 / 534988800000000000000000000 : ℚ),
  (1907114083115002739227822757 / 12839731200000000000000000000 : ℚ),
  (36741154534598860726739 / 247680000000000000000000 : ℚ),
  (475431007776514929433052521 / 3209932800000000000000000000 : ℚ),
  (1021913582282459204321327 / 6912000000000000000000000 : ℚ),
  (9355131965174651127169423 / 63406080000000000000000000 : ℚ),
  (1476602771956393443318737 / 10031040000000000000000000 : ℚ),
  (2356529387633069430023993213 / 16049664000000000000000000000 : ℚ),
  (80587061767258320478179 / 550400000000000000000000 : ℚ),
  (18741908193162373215165736291 / 128397312000000000000000000000 : ℚ),
  (6486096910094006487247969 / 44582400000000000000000000 : ℚ),
  (45959385757150995222220951 / 317030400000000000000000000 : ℚ),
  (2317841665781668758042036847 / 16049664000000000000000000000 : ℚ),
  (3693510824145953437429336819 / 25679462400000000000000000000 : ℚ),
  (41567342884753775925259 / 290250000000000000000000 : ℚ),
  (915215333831638802108370757 / 6419865600000000000000000000 : ℚ),
  (227704197635086141491576167 / 1604966400000000000000000000 : ℚ),
  (4972345233301291021989063 / 35225600000000000000000000 : ℚ),
  (5633732175816928216461793 / 40124160000000000000000000 : ℚ),
  (17507439564897537765463873 / 125388000000000000000000000 : ℚ),
  (41257574805217296279613 / 297216000000000000000000 : ℚ),
  (196832822092557525699220223 / 1426636800000000000000000000 : ℚ),
  (34380295866488357602938901 / 250776000000000000000000000 : ℚ),
  (129530319094513562233514311 / 951091200000000000000000000 : ℚ),
  (2170830870623670493579809037 / 16049664000000000000000000000 : ℚ),
  (53884128913597862820550637 / 401241600000000000000000000 : ℚ),
  (9171094797064523075837 / 68800000000000000000000 : ℚ),
  (8492161493188131099672879461 / 64198656000000000000000000000 : ℚ),
  (421238654058691243530269837 / 3209932800000000000000000000 : ℚ),
  (12378652731202238867030077 / 95109120000000000000000000 : ℚ),
  (161809332550068686559767 / 1253880000000000000000000 : ℚ),
  (164238770355969525754733723 / 1283973120000000000000000000 : ℚ),
  (1046491299395569613157841 / 8256000000000000000000000 : ℚ),
  (3224557967776803269666293027 / 25679462400000000000000000000 : ℚ),
  (249487431028703239369286297 / 2006208000000000000000000000 : ℚ),
  (4336981315118597953471543 / 35225600000000000000000000 : ℚ),
  (24447094671063558830069249 / 200620800000000000000000000 : ℚ),
  (3870193339955835280561970411 / 32099328000000000000000000000 : ℚ),
  (36921879211781688063949 / 309600000000000000000000 : ℚ),
  (121124737156822811481026959 / 1027178496000000000000000000 : ℚ),
  (124715589976962390450636851 / 1069977600000000000000000000 : ℚ),
  (27385414434303205696742147 / 237772800000000000000000000 : ℚ),
  (228240579213170165506279711 / 2006208000000000000000000000 : ℚ),
  (57694945584874963958878411 / 513589248000000000000000000 : ℚ),
  (2441218687505010235948681 / 22016000000000000000000000 : ℚ),
  (2809559096790779767459236751 / 25679462400000000000000000000 : ℚ),
  (1321373555212874680901 / 12244921875000000000000 : ℚ),
  (3922097029398790994285059 / 36864000000000000000000000 : ℚ),
  (28047946603319081179811357 / 267494400000000000000000000 : ℚ),
  (1105225165029934179595680911 / 10699776000000000000000000000 : ℚ),
  (302309522454595321254883 / 2972160000000000000000000 : ℚ),
  (1285426694345585170951634719 / 12839731200000000000000000000 : ℚ),
  (316155823090812283451917319 / 3209932800000000000000000000 : ℚ),
  (3411718340075407609758971 / 35225600000000000000000000 : ℚ),
  (5968140661099456919400917 / 62694000000000000000000000 : ℚ),
  (1185915334396684001370143 / 12681216000000000000000000 : ℚ),
  (436654773454159162562209 / 4755456000000000000000000 : ℚ),
  (11569653721352425514584022893 / 128397312000000000000000000000 : ℚ),
  (2364033408214801615124783 / 26749440000000000000000000 : ℚ),
  (205978549700745635347614109 / 2377728000000000000000000000 : ℚ),
  (272403509512646187745267939 / 3209932800000000000000000000 : ℚ),
  (2133459786456804443073151003 / 25679462400000000000000000000 : ℚ),
  (873778929860735317157 / 10750000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1720_k0 : checkTariffAt (1720 / 1000) tar1720 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k1 : checkTariffAt (1720 / 1000) tar1720 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k2 : checkTariffAt (1720 / 1000) tar1720 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k3 : checkTariffAt (1720 / 1000) tar1720 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k4 : checkTariffAt (1720 / 1000) tar1720 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k5 : checkTariffAt (1720 / 1000) tar1720 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k6 : checkTariffAt (1720 / 1000) tar1720 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k7 : checkTariffAt (1720 / 1000) tar1720 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k8 : checkTariffAt (1720 / 1000) tar1720 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k9 : checkTariffAt (1720 / 1000) tar1720 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k10 : checkTariffAt (1720 / 1000) tar1720 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k11 : checkTariffAt (1720 / 1000) tar1720 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k12 : checkTariffAt (1720 / 1000) tar1720 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k13 : checkTariffAt (1720 / 1000) tar1720 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k14 : checkTariffAt (1720 / 1000) tar1720 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k15 : checkTariffAt (1720 / 1000) tar1720 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k16 : checkTariffAt (1720 / 1000) tar1720 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k17 : checkTariffAt (1720 / 1000) tar1720 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k18 : checkTariffAt (1720 / 1000) tar1720 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k19 : checkTariffAt (1720 / 1000) tar1720 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k20 : checkTariffAt (1720 / 1000) tar1720 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k21 : checkTariffAt (1720 / 1000) tar1720 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k22 : checkTariffAt (1720 / 1000) tar1720 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k23 : checkTariffAt (1720 / 1000) tar1720 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k24 : checkTariffAt (1720 / 1000) tar1720 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k25 : checkTariffAt (1720 / 1000) tar1720 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k26 : checkTariffAt (1720 / 1000) tar1720 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k27 : checkTariffAt (1720 / 1000) tar1720 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k28 : checkTariffAt (1720 / 1000) tar1720 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k29 : checkTariffAt (1720 / 1000) tar1720 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k30 : checkTariffAt (1720 / 1000) tar1720 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k31 : checkTariffAt (1720 / 1000) tar1720 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k32 : checkTariffAt (1720 / 1000) tar1720 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k33 : checkTariffAt (1720 / 1000) tar1720 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k34 : checkTariffAt (1720 / 1000) tar1720 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k35 : checkTariffAt (1720 / 1000) tar1720 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k36 : checkTariffAt (1720 / 1000) tar1720 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k37 : checkTariffAt (1720 / 1000) tar1720 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k38 : checkTariffAt (1720 / 1000) tar1720 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k39 : checkTariffAt (1720 / 1000) tar1720 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k40 : checkTariffAt (1720 / 1000) tar1720 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k41 : checkTariffAt (1720 / 1000) tar1720 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k42 : checkTariffAt (1720 / 1000) tar1720 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k43 : checkTariffAt (1720 / 1000) tar1720 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k44 : checkTariffAt (1720 / 1000) tar1720 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k45 : checkTariffAt (1720 / 1000) tar1720 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k46 : checkTariffAt (1720 / 1000) tar1720 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k47 : checkTariffAt (1720 / 1000) tar1720 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k48 : checkTariffAt (1720 / 1000) tar1720 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k49 : checkTariffAt (1720 / 1000) tar1720 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k50 : checkTariffAt (1720 / 1000) tar1720 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k51 : checkTariffAt (1720 / 1000) tar1720 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k52 : checkTariffAt (1720 / 1000) tar1720 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k53 : checkTariffAt (1720 / 1000) tar1720 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k54 : checkTariffAt (1720 / 1000) tar1720 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k55 : checkTariffAt (1720 / 1000) tar1720 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k56 : checkTariffAt (1720 / 1000) tar1720 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k57 : checkTariffAt (1720 / 1000) tar1720 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k58 : checkTariffAt (1720 / 1000) tar1720 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k59 : checkTariffAt (1720 / 1000) tar1720 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k60 : checkTariffAt (1720 / 1000) tar1720 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k61 : checkTariffAt (1720 / 1000) tar1720 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k62 : checkTariffAt (1720 / 1000) tar1720 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k63 : checkTariffAt (1720 / 1000) tar1720 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k64 : checkTariffAt (1720 / 1000) tar1720 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k65 : checkTariffAt (1720 / 1000) tar1720 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k66 : checkTariffAt (1720 / 1000) tar1720 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k67 : checkTariffAt (1720 / 1000) tar1720 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k68 : checkTariffAt (1720 / 1000) tar1720 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k69 : checkTariffAt (1720 / 1000) tar1720 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k70 : checkTariffAt (1720 / 1000) tar1720 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k71 : checkTariffAt (1720 / 1000) tar1720 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k72 : checkTariffAt (1720 / 1000) tar1720 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k73 : checkTariffAt (1720 / 1000) tar1720 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k74 : checkTariffAt (1720 / 1000) tar1720 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k75 : checkTariffAt (1720 / 1000) tar1720 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k76 : checkTariffAt (1720 / 1000) tar1720 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k77 : checkTariffAt (1720 / 1000) tar1720 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k78 : checkTariffAt (1720 / 1000) tar1720 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k79 : checkTariffAt (1720 / 1000) tar1720 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k80 : checkTariffAt (1720 / 1000) tar1720 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k81 : checkTariffAt (1720 / 1000) tar1720 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k82 : checkTariffAt (1720 / 1000) tar1720 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k83 : checkTariffAt (1720 / 1000) tar1720 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k84 : checkTariffAt (1720 / 1000) tar1720 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k85 : checkTariffAt (1720 / 1000) tar1720 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k86 : checkTariffAt (1720 / 1000) tar1720 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k87 : checkTariffAt (1720 / 1000) tar1720 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k88 : checkTariffAt (1720 / 1000) tar1720 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k89 : checkTariffAt (1720 / 1000) tar1720 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k90 : checkTariffAt (1720 / 1000) tar1720 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k91 : checkTariffAt (1720 / 1000) tar1720 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k92 : checkTariffAt (1720 / 1000) tar1720 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k93 : checkTariffAt (1720 / 1000) tar1720 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k94 : checkTariffAt (1720 / 1000) tar1720 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k95 : checkTariffAt (1720 / 1000) tar1720 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k96 : checkTariffAt (1720 / 1000) tar1720 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k97 : checkTariffAt (1720 / 1000) tar1720 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k98 : checkTariffAt (1720 / 1000) tar1720 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k99 : checkTariffAt (1720 / 1000) tar1720 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k100 : checkTariffAt (1720 / 1000) tar1720 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k101 : checkTariffAt (1720 / 1000) tar1720 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k102 : checkTariffAt (1720 / 1000) tar1720 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k103 : checkTariffAt (1720 / 1000) tar1720 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k104 : checkTariffAt (1720 / 1000) tar1720 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k105 : checkTariffAt (1720 / 1000) tar1720 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k106 : checkTariffAt (1720 / 1000) tar1720 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k107 : checkTariffAt (1720 / 1000) tar1720 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k108 : checkTariffAt (1720 / 1000) tar1720 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k109 : checkTariffAt (1720 / 1000) tar1720 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k110 : checkTariffAt (1720 / 1000) tar1720 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k111 : checkTariffAt (1720 / 1000) tar1720 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k112 : checkTariffAt (1720 / 1000) tar1720 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k113 : checkTariffAt (1720 / 1000) tar1720 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k114 : checkTariffAt (1720 / 1000) tar1720 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k115 : checkTariffAt (1720 / 1000) tar1720 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k116 : checkTariffAt (1720 / 1000) tar1720 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k117 : checkTariffAt (1720 / 1000) tar1720 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k118 : checkTariffAt (1720 / 1000) tar1720 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k119 : checkTariffAt (1720 / 1000) tar1720 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k120 : checkTariffAt (1720 / 1000) tar1720 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k121 : checkTariffAt (1720 / 1000) tar1720 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k122 : checkTariffAt (1720 / 1000) tar1720 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k123 : checkTariffAt (1720 / 1000) tar1720 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k124 : checkTariffAt (1720 / 1000) tar1720 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k125 : checkTariffAt (1720 / 1000) tar1720 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k126 : checkTariffAt (1720 / 1000) tar1720 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k127 : checkTariffAt (1720 / 1000) tar1720 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k128 : checkTariffAt (1720 / 1000) tar1720 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k129 : checkTariffAt (1720 / 1000) tar1720 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k130 : checkTariffAt (1720 / 1000) tar1720 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k131 : checkTariffAt (1720 / 1000) tar1720 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k132 : checkTariffAt (1720 / 1000) tar1720 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k133 : checkTariffAt (1720 / 1000) tar1720 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k134 : checkTariffAt (1720 / 1000) tar1720 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k135 : checkTariffAt (1720 / 1000) tar1720 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k136 : checkTariffAt (1720 / 1000) tar1720 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k137 : checkTariffAt (1720 / 1000) tar1720 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k138 : checkTariffAt (1720 / 1000) tar1720 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k139 : checkTariffAt (1720 / 1000) tar1720 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k140 : checkTariffAt (1720 / 1000) tar1720 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k141 : checkTariffAt (1720 / 1000) tar1720 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k142 : checkTariffAt (1720 / 1000) tar1720 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k143 : checkTariffAt (1720 / 1000) tar1720 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1720_k144 : checkTariffAt (1720 / 1000) tar1720 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1720_ok : checkTariffs (1720 / 1000) tar1720 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1720_k0
    tar1720_k1)
    tar1720_k2)
    tar1720_k3)
    tar1720_k4)
    tar1720_k5)
    tar1720_k6)
    tar1720_k7)
    tar1720_k8)
    tar1720_k9)
    tar1720_k10)
    tar1720_k11)
    tar1720_k12)
    tar1720_k13)
    tar1720_k14)
    tar1720_k15)
    tar1720_k16)
    tar1720_k17)
    tar1720_k18)
    tar1720_k19)
    tar1720_k20)
    tar1720_k21)
    tar1720_k22)
    tar1720_k23)
    tar1720_k24)
    tar1720_k25)
    tar1720_k26)
    tar1720_k27)
    tar1720_k28)
    tar1720_k29)
    tar1720_k30)
    tar1720_k31)
    tar1720_k32)
    tar1720_k33)
    tar1720_k34)
    tar1720_k35)
    tar1720_k36)
    tar1720_k37)
    tar1720_k38)
    tar1720_k39)
    tar1720_k40)
    tar1720_k41)
    tar1720_k42)
    tar1720_k43)
    tar1720_k44)
    tar1720_k45)
    tar1720_k46)
    tar1720_k47)
    tar1720_k48)
    tar1720_k49)
    tar1720_k50)
    tar1720_k51)
    tar1720_k52)
    tar1720_k53)
    tar1720_k54)
    tar1720_k55)
    tar1720_k56)
    tar1720_k57)
    tar1720_k58)
    tar1720_k59)
    tar1720_k60)
    tar1720_k61)
    tar1720_k62)
    tar1720_k63)
    tar1720_k64)
    tar1720_k65)
    tar1720_k66)
    tar1720_k67)
    tar1720_k68)
    tar1720_k69)
    tar1720_k70)
    tar1720_k71)
    tar1720_k72)
    tar1720_k73)
    tar1720_k74)
    tar1720_k75)
    tar1720_k76)
    tar1720_k77)
    tar1720_k78)
    tar1720_k79)
    tar1720_k80)
    tar1720_k81)
    tar1720_k82)
    tar1720_k83)
    tar1720_k84)
    tar1720_k85)
    tar1720_k86)
    tar1720_k87)
    tar1720_k88)
    tar1720_k89)
    tar1720_k90)
    tar1720_k91)
    tar1720_k92)
    tar1720_k93)
    tar1720_k94)
    tar1720_k95)
    tar1720_k96)
    tar1720_k97)
    tar1720_k98)
    tar1720_k99)
    tar1720_k100)
    tar1720_k101)
    tar1720_k102)
    tar1720_k103)
    tar1720_k104)
    tar1720_k105)
    tar1720_k106)
    tar1720_k107)
    tar1720_k108)
    tar1720_k109)
    tar1720_k110)
    tar1720_k111)
    tar1720_k112)
    tar1720_k113)
    tar1720_k114)
    tar1720_k115)
    tar1720_k116)
    tar1720_k117)
    tar1720_k118)
    tar1720_k119)
    tar1720_k120)
    tar1720_k121)
    tar1720_k122)
    tar1720_k123)
    tar1720_k124)
    tar1720_k125)
    tar1720_k126)
    tar1720_k127)
    tar1720_k128)
    tar1720_k129)
    tar1720_k130)
    tar1720_k131)
    tar1720_k132)
    tar1720_k133)
    tar1720_k134)
    tar1720_k135)
    tar1720_k136)
    tar1720_k137)
    tar1720_k138)
    tar1720_k139)
    tar1720_k140)
    tar1720_k141)
    tar1720_k142)
    tar1720_k143)
    tar1720_k144)

end Selector
