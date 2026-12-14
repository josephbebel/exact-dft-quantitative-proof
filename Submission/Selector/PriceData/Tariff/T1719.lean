-- Tariff table `tar1719`: the values `tariff (κ/144) (1719/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1719_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1719/1000`. -/
def tar1719 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (381242180854372468415740669 / 95053824000000000000000000000 : ℚ),
  (1513938140354311147529489 / 190107648000000000000000000 : ℚ),
  (50096964794000853309945659 / 4224614400000000000000000000 : ℚ),
  (34965980311349837311833083 / 2227824000000000000000000000 : ℚ),
  (740428740439257651306148457 / 38021529600000000000000000000 : ℚ),
  (30621595789858842279934723 / 1320192000000000000000000000 : ℚ),
  (3063521722733336863063042063 / 114064588800000000000000000000 : ℚ),
  (6786599906574669201632087 / 222782400000000000000000000 : ℚ),
  (119733468479988962209665923 / 3520512000000000000000000000 : ℚ),
  (534675554601906734628479297 / 14258073600000000000000000000 : ℚ),
  (5836083971992360757229918977 / 142580736000000000000000000000 : ℚ),
  (194975357474722637402837 / 4400640000000000000000000 : ℚ),
  (1086419235090456342547665401 / 22812917760000000000000000000 : ℚ),
  (3627426366355319806813959877 / 71290368000000000000000000000 : ℚ),
  (228486310298429980996699727 / 4224614400000000000000000000 : ℚ),
  (1593714020286790141743983 / 27847800000000000000000000 : ℚ),
  (3440030799863224998026648719 / 57032294400000000000000000000 : ℚ),
  (11150880782962204263478601 / 176025600000000000000000000 : ℚ),
  (420277461129644278139753941 / 6336921600000000000000000000 : ℚ),
  (24680460192923847809785423 / 356451840000000000000000000 : ℚ),
  (380742842629715107483895483 / 5280768000000000000000000000 : ℚ),
  (1067988155752157060927462827 / 14258073600000000000000000000 : ℚ),
  (1107168009749109597293592517 / 14258073600000000000000000000 : ℚ),
  (220977525122380778687327 / 2750400000000000000000000 : ℚ),
  (1893006307940458340329917683 / 22812917760000000000000000000 : ℚ),
  (3137640953641832616057227 / 36672000000000000000000000 : ℚ),
  (20673376091763303729864397 / 234700800000000000000000000 : ℚ),
  (40347185694928808955635021 / 445564800000000000000000000 : ℚ),
  (13255245400169767468649446573 / 142580736000000000000000000000 : ℚ),
  (10067808747394863673809829 / 105615360000000000000000000 : ℚ),
  (27840034808616419221497104131 / 285161472000000000000000000000 : ℚ),
  (115891127810098415628337 / 1160325000000000000000000 : ℚ),
  (13475579057948383131544921 / 132019200000000000000000000 : ℚ),
  (7429409722817948222117873767 / 71290368000000000000000000000 : ℚ),
  (4041684274679427659779512469 / 38021529600000000000000000000 : ℚ),
  (238366481241946605532169 / 2200320000000000000000000 : ℚ),
  (503307165998257377160596331 / 4562583552000000000000000000 : ℚ),
  (160029532837282499190274231 / 1425807360000000000000000000 : ℚ),
  (53563773401906573224751027 / 469401600000000000000000000 : ℚ),
  (57394144044906229232803 / 495072000000000000000000 : ℚ),
  (11187694557931092839984548723 / 95053824000000000000000000000 : ℚ),
  (12611939665197509197955569 / 105615360000000000000000000 : ℚ),
  (215791020445058299076074447 / 1782259200000000000000000000 : ℚ),
  (68332303899826788969531073 / 556956000000000000000000000 : ℚ),
  (174968122486942442318356219 / 1408204800000000000000000000 : ℚ),
  (8965339731656860988419681433 / 71290368000000000000000000000 : ℚ),
  (2902173061966243908907979183 / 22812917760000000000000000000 : ℚ),
  (16582818106292189523277 / 128925000000000000000000 : ℚ),
  (74131148139857460256290882719 / 570322944000000000000000000000 : ℚ),
  (4159816581487940263159633 / 31684608000000000000000000 : ℚ),
  (933258073903244489947419799 / 7041024000000000000000000000 : ℚ),
  (238384184835224101510677841 / 1782259200000000000000000000 : ℚ),
  (15388796116440548740989671219 / 114064588800000000000000000000 : ℚ),
  (39905970701987804079788449 / 293376000000000000000000000 : ℚ),
  (1737395541068929806134720323 / 12673843200000000000000000000 : ℚ),
  (153829961531630581645156843 / 1113912000000000000000000000 : ℚ),
  (48957910284933663570507101 / 352051200000000000000000000 : ℚ),
  (1995890226100196466386451677 / 14258073600000000000000000000 : ℚ),
  (6694375990756817271714765223 / 47526912000000000000000000000 : ℚ),
  (1558694316883706590105577 / 11001600000000000000000000 : ℚ),
  (2708213514018800893340877901 / 19010764800000000000000000000 : ℚ),
  (252048708339860125425239 / 1760256000000000000000000 : ℚ),
  (2026050289272239148969707 / 14082048000000000000000000 : ℚ),
  (2515270008992834413802629 / 17404875000000000000000000 : ℚ),
  (16551994472813465557032947723 / 114064588800000000000000000000 : ℚ),
  (6410034743783513081963269 / 44006400000000000000000000 : ℚ),
  (16672560433765977290528657189 / 114064588800000000000000000000 : ℚ),
  (261332593981072986866022409 / 1782259200000000000000000000 : ℚ),
  (3106116194540448290943789817 / 21123072000000000000000000000 : ℚ),
  (15570208911262140165007937 / 105615360000000000000000000 : ℚ),
  (3370744327857889398191168137 / 22812917760000000000000000000 : ℚ),
  (407184529526018721080207 / 2750400000000000000000000 : ℚ),
  (939720702355178241911988323 / 6336921600000000000000000000 : ℚ),
  (1176278530453018791191820163 / 7921152000000000000000000000 : ℚ),
  (7850515403036642259716359 / 52807680000000000000000000 : ℚ),
  (441956301500192686645637743 / 2970432000000000000000000000 : ℚ),
  (132659993387669092635322373 / 891129600000000000000000000 : ℚ),
  (78635310819634337038855661 / 528076800000000000000000000 : ℚ),
  (42463521001230560002335527491 / 285161472000000000000000000000 : ℚ),
  (4145767954292452137900593 / 27847800000000000000000000 : ℚ),
  (14550961307344196032487467 / 97792000000000000000000000 : ℚ),
  (2119872300037401859774729789 / 14258073600000000000000000000 : ℚ),
  (28235533075702240708018787 / 190107648000000000000000000 : ℚ),
  (16318777584998847660091163 / 110016000000000000000000000 : ℚ),
  (2111623467079169145609530513 / 14258073600000000000000000000 : ℚ),
  (14052000328643717733319463 / 95053824000000000000000000 : ℚ),
  (124648813120282870771715159 / 844922880000000000000000000 : ℚ),
  (121445306096885770341649 / 825120000000000000000000 : ℚ),
  (16745471714085250563955559677 / 114064588800000000000000000000 : ℚ),
  (5153781139164494163311879 / 35205120000000000000000000 : ℚ),
  (83234899960438282543278282481 / 570322944000000000000000000000 : ℚ),
  (25924534971078290216031823 / 178225920000000000000000000 : ℚ),
  (25513057765838663347257769 / 176025600000000000000000000 : ℚ),
  (343110427486560214126122377 / 2376345600000000000000000000 : ℚ),
  (3280452602447723075544983107 / 22812917760000000000000000000 : ℚ),
  (36918114031099930185073 / 257850000000000000000000 : ℚ),
  (5418910541028836287960296643 / 38021529600000000000000000000 : ℚ),
  (14043684365754847343850253 / 99014400000000000000000000 : ℚ),
  (993593447205085389038753393 / 7041024000000000000000000000 : ℚ),
  (625407938603685089985977 / 4455648000000000000000000 : ℚ),
  (19901319667134783279853680311 / 142580736000000000000000000000 : ℚ),
  (2714007973864678368964031 / 19558400000000000000000000 : ℚ),
  (7865801311678972787635226627 / 57032294400000000000000000000 : ℚ),
  (50884189830408590365890173 / 371304000000000000000000000 : ℚ),
  (2130068441163321269783249 / 15646720000000000000000000 : ℚ),
  (240958952586361430660975329 / 1782259200000000000000000000 : ℚ),
  (3062237601529106302831367633 / 22812917760000000000000000000 : ℚ),
  (122152189289828401037419 / 916800000000000000000000 : ℚ),
  (25134853205171560911539563889 / 190107648000000000000000000000 : ℚ),
  (311685541021582691030727007 / 2376345600000000000000000000 : ℚ),
  (305302702962121449669474487 / 2347008000000000000000000000 : ℚ),
  (71832863527787137196881 / 556956000000000000000000 : ℚ),
  (1458192546636048339991887641 / 11406458880000000000000000000 : ℚ),
  (41809660128891683645065423 / 330048000000000000000000000 : ℚ),
  (1431389168954495816191610279 / 11406458880000000000000000000 : ℚ),
  (13843151185349660214363929 / 111391200000000000000000000 : ℚ),
  (86629294409085870475437547 / 704102400000000000000000000 : ℚ),
  (347240249728143337022956339 / 2851614720000000000000000000 : ℚ),
  (34356053076375298404633569977 / 285161472000000000000000000000 : ℚ),
  (327749344659379009291841 / 2750400000000000000000000 : ℚ),
  (22399416723106585896396570427 / 190107648000000000000000000000 : ℚ),
  (51891210950961199873215031 / 445564800000000000000000000 : ℚ),
  (121536682680385584923191207 / 1056153600000000000000000000 : ℚ),
  (506450237142008606632532359 / 4455648000000000000000000000 : ℚ),
  (256033674876097603072754377 / 2281291776000000000000000000 : ℚ),
  (12187186843763913782583593 / 110016000000000000000000000 : ℚ),
  (3116785305519070285687836529 / 28516147200000000000000000000 : ℚ),
  (750495710772488035421639 / 6961950000000000000000000 : ℚ),
  (748312157497856623880950513 / 7041024000000000000000000000 : ℚ),
  (37333708964596943747329379 / 356451840000000000000000000 : ℚ),
  (58842756443784886823223560317 / 570322944000000000000000000000 : ℚ),
  (6706012653506853040753117 / 66009600000000000000000000 : ℚ),
  (2281028418268871256189197233 / 22812917760000000000000000000 : ℚ),
  (3506264780554492845725364757 / 35645184000000000000000000000 : ℚ),
  (9080448272316034253685701 / 93880320000000000000000000 : ℚ),
  (105891339360128692659824893 / 1113912000000000000000000000 : ℚ),
  (177527860466341130275120631 / 1901076480000000000000000000 : ℚ),
  (1075923739118668493408713 / 11735040000000000000000000 : ℚ),
  (5131116493737614642544934693 / 57032294400000000000000000000 : ℚ),
  (5824347610668446727279467 / 66009600000000000000000000 : ℚ),
  (913401475204387317413069333 / 10561536000000000000000000000 : ℚ),
  (1207882590998654950978578973 / 14258073600000000000000000000 : ℚ),
  (9459484834860868106433744139 / 114064588800000000000000000000 : ℚ),
  (139462255337996556448543 / 1719000000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1719_k0 : checkTariffAt (1719 / 1000) tar1719 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k1 : checkTariffAt (1719 / 1000) tar1719 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k2 : checkTariffAt (1719 / 1000) tar1719 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k3 : checkTariffAt (1719 / 1000) tar1719 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k4 : checkTariffAt (1719 / 1000) tar1719 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k5 : checkTariffAt (1719 / 1000) tar1719 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k6 : checkTariffAt (1719 / 1000) tar1719 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k7 : checkTariffAt (1719 / 1000) tar1719 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k8 : checkTariffAt (1719 / 1000) tar1719 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k9 : checkTariffAt (1719 / 1000) tar1719 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k10 : checkTariffAt (1719 / 1000) tar1719 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k11 : checkTariffAt (1719 / 1000) tar1719 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k12 : checkTariffAt (1719 / 1000) tar1719 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k13 : checkTariffAt (1719 / 1000) tar1719 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k14 : checkTariffAt (1719 / 1000) tar1719 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k15 : checkTariffAt (1719 / 1000) tar1719 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k16 : checkTariffAt (1719 / 1000) tar1719 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k17 : checkTariffAt (1719 / 1000) tar1719 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k18 : checkTariffAt (1719 / 1000) tar1719 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k19 : checkTariffAt (1719 / 1000) tar1719 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k20 : checkTariffAt (1719 / 1000) tar1719 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k21 : checkTariffAt (1719 / 1000) tar1719 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k22 : checkTariffAt (1719 / 1000) tar1719 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k23 : checkTariffAt (1719 / 1000) tar1719 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k24 : checkTariffAt (1719 / 1000) tar1719 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k25 : checkTariffAt (1719 / 1000) tar1719 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k26 : checkTariffAt (1719 / 1000) tar1719 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k27 : checkTariffAt (1719 / 1000) tar1719 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k28 : checkTariffAt (1719 / 1000) tar1719 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k29 : checkTariffAt (1719 / 1000) tar1719 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k30 : checkTariffAt (1719 / 1000) tar1719 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k31 : checkTariffAt (1719 / 1000) tar1719 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k32 : checkTariffAt (1719 / 1000) tar1719 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k33 : checkTariffAt (1719 / 1000) tar1719 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k34 : checkTariffAt (1719 / 1000) tar1719 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k35 : checkTariffAt (1719 / 1000) tar1719 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k36 : checkTariffAt (1719 / 1000) tar1719 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k37 : checkTariffAt (1719 / 1000) tar1719 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k38 : checkTariffAt (1719 / 1000) tar1719 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k39 : checkTariffAt (1719 / 1000) tar1719 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k40 : checkTariffAt (1719 / 1000) tar1719 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k41 : checkTariffAt (1719 / 1000) tar1719 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k42 : checkTariffAt (1719 / 1000) tar1719 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k43 : checkTariffAt (1719 / 1000) tar1719 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k44 : checkTariffAt (1719 / 1000) tar1719 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k45 : checkTariffAt (1719 / 1000) tar1719 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k46 : checkTariffAt (1719 / 1000) tar1719 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k47 : checkTariffAt (1719 / 1000) tar1719 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k48 : checkTariffAt (1719 / 1000) tar1719 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k49 : checkTariffAt (1719 / 1000) tar1719 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k50 : checkTariffAt (1719 / 1000) tar1719 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k51 : checkTariffAt (1719 / 1000) tar1719 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k52 : checkTariffAt (1719 / 1000) tar1719 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k53 : checkTariffAt (1719 / 1000) tar1719 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k54 : checkTariffAt (1719 / 1000) tar1719 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k55 : checkTariffAt (1719 / 1000) tar1719 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k56 : checkTariffAt (1719 / 1000) tar1719 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k57 : checkTariffAt (1719 / 1000) tar1719 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k58 : checkTariffAt (1719 / 1000) tar1719 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k59 : checkTariffAt (1719 / 1000) tar1719 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k60 : checkTariffAt (1719 / 1000) tar1719 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k61 : checkTariffAt (1719 / 1000) tar1719 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k62 : checkTariffAt (1719 / 1000) tar1719 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k63 : checkTariffAt (1719 / 1000) tar1719 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k64 : checkTariffAt (1719 / 1000) tar1719 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k65 : checkTariffAt (1719 / 1000) tar1719 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k66 : checkTariffAt (1719 / 1000) tar1719 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k67 : checkTariffAt (1719 / 1000) tar1719 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k68 : checkTariffAt (1719 / 1000) tar1719 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k69 : checkTariffAt (1719 / 1000) tar1719 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k70 : checkTariffAt (1719 / 1000) tar1719 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k71 : checkTariffAt (1719 / 1000) tar1719 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k72 : checkTariffAt (1719 / 1000) tar1719 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k73 : checkTariffAt (1719 / 1000) tar1719 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k74 : checkTariffAt (1719 / 1000) tar1719 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k75 : checkTariffAt (1719 / 1000) tar1719 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k76 : checkTariffAt (1719 / 1000) tar1719 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k77 : checkTariffAt (1719 / 1000) tar1719 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k78 : checkTariffAt (1719 / 1000) tar1719 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k79 : checkTariffAt (1719 / 1000) tar1719 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k80 : checkTariffAt (1719 / 1000) tar1719 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k81 : checkTariffAt (1719 / 1000) tar1719 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k82 : checkTariffAt (1719 / 1000) tar1719 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k83 : checkTariffAt (1719 / 1000) tar1719 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k84 : checkTariffAt (1719 / 1000) tar1719 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k85 : checkTariffAt (1719 / 1000) tar1719 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k86 : checkTariffAt (1719 / 1000) tar1719 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k87 : checkTariffAt (1719 / 1000) tar1719 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k88 : checkTariffAt (1719 / 1000) tar1719 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k89 : checkTariffAt (1719 / 1000) tar1719 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k90 : checkTariffAt (1719 / 1000) tar1719 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k91 : checkTariffAt (1719 / 1000) tar1719 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k92 : checkTariffAt (1719 / 1000) tar1719 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k93 : checkTariffAt (1719 / 1000) tar1719 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k94 : checkTariffAt (1719 / 1000) tar1719 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k95 : checkTariffAt (1719 / 1000) tar1719 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k96 : checkTariffAt (1719 / 1000) tar1719 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k97 : checkTariffAt (1719 / 1000) tar1719 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k98 : checkTariffAt (1719 / 1000) tar1719 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k99 : checkTariffAt (1719 / 1000) tar1719 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k100 : checkTariffAt (1719 / 1000) tar1719 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k101 : checkTariffAt (1719 / 1000) tar1719 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k102 : checkTariffAt (1719 / 1000) tar1719 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k103 : checkTariffAt (1719 / 1000) tar1719 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k104 : checkTariffAt (1719 / 1000) tar1719 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k105 : checkTariffAt (1719 / 1000) tar1719 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k106 : checkTariffAt (1719 / 1000) tar1719 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k107 : checkTariffAt (1719 / 1000) tar1719 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k108 : checkTariffAt (1719 / 1000) tar1719 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k109 : checkTariffAt (1719 / 1000) tar1719 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k110 : checkTariffAt (1719 / 1000) tar1719 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k111 : checkTariffAt (1719 / 1000) tar1719 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k112 : checkTariffAt (1719 / 1000) tar1719 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k113 : checkTariffAt (1719 / 1000) tar1719 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k114 : checkTariffAt (1719 / 1000) tar1719 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k115 : checkTariffAt (1719 / 1000) tar1719 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k116 : checkTariffAt (1719 / 1000) tar1719 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k117 : checkTariffAt (1719 / 1000) tar1719 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k118 : checkTariffAt (1719 / 1000) tar1719 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k119 : checkTariffAt (1719 / 1000) tar1719 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k120 : checkTariffAt (1719 / 1000) tar1719 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k121 : checkTariffAt (1719 / 1000) tar1719 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k122 : checkTariffAt (1719 / 1000) tar1719 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k123 : checkTariffAt (1719 / 1000) tar1719 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k124 : checkTariffAt (1719 / 1000) tar1719 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k125 : checkTariffAt (1719 / 1000) tar1719 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k126 : checkTariffAt (1719 / 1000) tar1719 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k127 : checkTariffAt (1719 / 1000) tar1719 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k128 : checkTariffAt (1719 / 1000) tar1719 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k129 : checkTariffAt (1719 / 1000) tar1719 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k130 : checkTariffAt (1719 / 1000) tar1719 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k131 : checkTariffAt (1719 / 1000) tar1719 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k132 : checkTariffAt (1719 / 1000) tar1719 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k133 : checkTariffAt (1719 / 1000) tar1719 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k134 : checkTariffAt (1719 / 1000) tar1719 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k135 : checkTariffAt (1719 / 1000) tar1719 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k136 : checkTariffAt (1719 / 1000) tar1719 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k137 : checkTariffAt (1719 / 1000) tar1719 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k138 : checkTariffAt (1719 / 1000) tar1719 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k139 : checkTariffAt (1719 / 1000) tar1719 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k140 : checkTariffAt (1719 / 1000) tar1719 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k141 : checkTariffAt (1719 / 1000) tar1719 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k142 : checkTariffAt (1719 / 1000) tar1719 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k143 : checkTariffAt (1719 / 1000) tar1719 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1719_k144 : checkTariffAt (1719 / 1000) tar1719 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1719_ok : checkTariffs (1719 / 1000) tar1719 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1719_k0
    tar1719_k1)
    tar1719_k2)
    tar1719_k3)
    tar1719_k4)
    tar1719_k5)
    tar1719_k6)
    tar1719_k7)
    tar1719_k8)
    tar1719_k9)
    tar1719_k10)
    tar1719_k11)
    tar1719_k12)
    tar1719_k13)
    tar1719_k14)
    tar1719_k15)
    tar1719_k16)
    tar1719_k17)
    tar1719_k18)
    tar1719_k19)
    tar1719_k20)
    tar1719_k21)
    tar1719_k22)
    tar1719_k23)
    tar1719_k24)
    tar1719_k25)
    tar1719_k26)
    tar1719_k27)
    tar1719_k28)
    tar1719_k29)
    tar1719_k30)
    tar1719_k31)
    tar1719_k32)
    tar1719_k33)
    tar1719_k34)
    tar1719_k35)
    tar1719_k36)
    tar1719_k37)
    tar1719_k38)
    tar1719_k39)
    tar1719_k40)
    tar1719_k41)
    tar1719_k42)
    tar1719_k43)
    tar1719_k44)
    tar1719_k45)
    tar1719_k46)
    tar1719_k47)
    tar1719_k48)
    tar1719_k49)
    tar1719_k50)
    tar1719_k51)
    tar1719_k52)
    tar1719_k53)
    tar1719_k54)
    tar1719_k55)
    tar1719_k56)
    tar1719_k57)
    tar1719_k58)
    tar1719_k59)
    tar1719_k60)
    tar1719_k61)
    tar1719_k62)
    tar1719_k63)
    tar1719_k64)
    tar1719_k65)
    tar1719_k66)
    tar1719_k67)
    tar1719_k68)
    tar1719_k69)
    tar1719_k70)
    tar1719_k71)
    tar1719_k72)
    tar1719_k73)
    tar1719_k74)
    tar1719_k75)
    tar1719_k76)
    tar1719_k77)
    tar1719_k78)
    tar1719_k79)
    tar1719_k80)
    tar1719_k81)
    tar1719_k82)
    tar1719_k83)
    tar1719_k84)
    tar1719_k85)
    tar1719_k86)
    tar1719_k87)
    tar1719_k88)
    tar1719_k89)
    tar1719_k90)
    tar1719_k91)
    tar1719_k92)
    tar1719_k93)
    tar1719_k94)
    tar1719_k95)
    tar1719_k96)
    tar1719_k97)
    tar1719_k98)
    tar1719_k99)
    tar1719_k100)
    tar1719_k101)
    tar1719_k102)
    tar1719_k103)
    tar1719_k104)
    tar1719_k105)
    tar1719_k106)
    tar1719_k107)
    tar1719_k108)
    tar1719_k109)
    tar1719_k110)
    tar1719_k111)
    tar1719_k112)
    tar1719_k113)
    tar1719_k114)
    tar1719_k115)
    tar1719_k116)
    tar1719_k117)
    tar1719_k118)
    tar1719_k119)
    tar1719_k120)
    tar1719_k121)
    tar1719_k122)
    tar1719_k123)
    tar1719_k124)
    tar1719_k125)
    tar1719_k126)
    tar1719_k127)
    tar1719_k128)
    tar1719_k129)
    tar1719_k130)
    tar1719_k131)
    tar1719_k132)
    tar1719_k133)
    tar1719_k134)
    tar1719_k135)
    tar1719_k136)
    tar1719_k137)
    tar1719_k138)
    tar1719_k139)
    tar1719_k140)
    tar1719_k141)
    tar1719_k142)
    tar1719_k143)
    tar1719_k144)

end Selector
