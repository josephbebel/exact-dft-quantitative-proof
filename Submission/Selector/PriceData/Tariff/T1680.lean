-- Tariff table `tar1680`: the values `tariff (κ/144) (1680/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1680_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1680/1000`. -/
def tar1680 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (4288254316249769129577977 / 1045094400000000000000000000 : ℚ),
  (1418836907045845605669773 / 174182400000000000000000000 : ℚ),
  (26078835200352304929551 / 2150400000000000000000000 : ℚ),
  (2620648841706476563467851 / 163296000000000000000000000 : ℚ),
  (83226266771167793857162097 / 4180377600000000000000000000 : ℚ),
  (382370274066464612109971 / 16128000000000000000000000 : ℚ),
  (16391588357947705902868901 / 597196800000000000000000000 : ℚ),
  (28237568069577459071743 / 907200000000000000000000 : ℚ),
  (2988547531625908848726983 / 86016000000000000000000000 : ℚ),
  (370637708471673520806193 / 9676800000000000000000000 : ℚ),
  (291225448249321153819178101 / 6967296000000000000000000000 : ℚ),
  (10943466120320035500683 / 241920000000000000000000 : ℚ),
  (40643869442278055426485283 / 836075520000000000000000000 : ℚ),
  (19382539243088347380255763 / 373248000000000000000000000 : ℚ),
  (170888012009601825261817 / 3096576000000000000000000 : ℚ),
  (16551578362142813170829 / 283500000000000000000000 : ℚ),
  (85725786954313975891273337 / 1393459200000000000000000000 : ℚ),
  (111128632445088297629 / 1720320000000000000000 : ℚ),
  (117774655314375505950198689 / 1741824000000000000000000000 : ℚ),
  (57622607510406026878831 / 816480000000000000000000 : ℚ),
  (2031408349503690958810997 / 27648000000000000000000000 : ℚ),
  (39877926450425548141876439 / 522547200000000000000000000 : ℚ),
  (330651850868809527843810457 / 4180377600000000000000000000 : ℚ),
  (61855284819190581405493 / 756000000000000000000000 : ℚ),
  (70634711985387254560752611 / 836075520000000000000000000 : ℚ),
  (113771363455346170955781091 / 1306368000000000000000000000 : ℚ),
  (257009740935593854632559 / 2867200000000000000000000 : ℚ),
  (859664990965127478589729 / 9331200000000000000000000 : ℚ),
  (247061481512533589264011517 / 2612736000000000000000000000 : ℚ),
  (938024212224976312888337 / 9676800000000000000000000 : ℚ),
  (2074575524875114547540326747 / 20901888000000000000000000000 : ℚ),
  (12950599804259359083581 / 127575000000000000000000 : ℚ),
  (501826252818828900481027 / 4838400000000000000000000 : ℚ),
  (34574530442611624973465551 / 326592000000000000000000000 : ℚ),
  (32235328729293391764221243 / 298598400000000000000000000 : ℚ),
  (73913447042968571439427 / 672000000000000000000000 : ℚ),
  (93614714628414719350899019 / 836075520000000000000000000 : ℚ),
  (11902852695623713905304607 / 104509440000000000000000000 : ℚ),
  (14935910478708003972942493 / 129024000000000000000000000 : ℚ),
  (239991648265445547443737 / 2041200000000000000000000 : ℚ),
  (124713366642897105582290629 / 1045094400000000000000000000 : ℚ),
  (41830059939556524975923 / 345600000000000000000000 : ℚ),
  (512872925698484928844925521 / 4180377600000000000000000000 : ℚ),
  (10147348920125483324063047 / 81648000000000000000000000 : ℚ),
  (541143702837651559304321 / 4300800000000000000000000 : ℚ),
  (27719606594113711753456013 / 217728000000000000000000000 : ℚ),
  (22425827691634740803330759 / 174182400000000000000000000 : ℚ),
  (409917572517494653117 / 3150000000000000000000 : ℚ),
  (26169901870801213584575509 / 199065600000000000000000000 : ℚ),
  (13872882161614409477410183 / 104509440000000000000000000 : ℚ),
  (103712345212302650143894747 / 774144000000000000000000000 : ℚ),
  (8827554097705052247852323 / 65318400000000000000000000 : ℚ),
  (94944514611471640573052527 / 696729600000000000000000000 : ℚ),
  (492248768631534991582273 / 3584000000000000000000000 : ℚ),
  (578440529726592973224843503 / 4180377600000000000000000000 : ℚ),
  (812657980439889728396239 / 5832000000000000000000000 : ℚ),
  (7239241547519063108320993 / 51609600000000000000000000 : ℚ),
  (18438687147594785622603127 / 130636800000000000000000000 : ℚ),
  (54953056343860204539682577 / 387072000000000000000000000 : ℚ),
  (172669310229471614897087 / 1209600000000000000000000 : ℚ),
  (2998979479973513338530199067 / 20901888000000000000000000000 : ℚ),
  (1506617062038822538721179 / 10450944000000000000000000 : ℚ),
  (14233967579484150211381 / 98304000000000000000000 : ℚ),
  (61824075890938833610813 / 425250000000000000000000 : ℚ),
  (610016168860291080768471331 / 4180377600000000000000000000 : ℚ),
  (393572127395355499799443 / 2688000000000000000000000 : ℚ),
  (40930573210192479097181399 / 278691840000000000000000000 : ℚ),
  (133603178550804536099383 / 907200000000000000000000 : ℚ),
  (1058195350480399758190247 / 7168000000000000000000000 : ℚ),
  (5521861264932644449626529 / 37324800000000000000000000 : ℚ),
  (3097859366402458618963283233 / 20901888000000000000000000000 : ℚ),
  (1246848069305339999989 / 8400000000000000000000 : ℚ),
  (124253735208662988532072657 / 836075520000000000000000000 : ℚ),
  (64775558019210358457241751 / 435456000000000000000000000 : ℚ),
  (768201351785087936184479 / 5160960000000000000000000 : ℚ),
  (2026248536294088310897093 / 13608000000000000000000000 : ℚ),
  (9881085540531259921565459 / 66355200000000000000000000 : ℚ),
  (2881385564474953863206233 / 19353600000000000000000000 : ℚ),
  (14399951491569807393650509 / 96768000000000000000000000 : ℚ),
  (30351852355365850603489 / 204120000000000000000000 : ℚ),
  (425901962124103273266261 / 2867200000000000000000000 : ℚ),
  (38759810305694972713789721 / 261273600000000000000000000 : ℚ),
  (206394446141964411465157169 / 1393459200000000000000000000 : ℚ),
  (7983603487901958019271 / 54000000000000000000000 : ℚ),
  (4818330202371688596193367 / 32659200000000000000000000 : ℚ),
  (96138470499246726343477073 / 653184000000000000000000000 : ℚ),
  (4545684502840721499610471 / 30965760000000000000000000 : ℚ),
  (59755034698158571595749 / 408240000000000000000000 : ℚ),
  (1016600589428053983744476663 / 6967296000000000000000000000 : ℚ),
  (39086645037628891222399 / 268800000000000000000000 : ℚ),
  (216299537891468724554042599 / 1492992000000000000000000000 : ℚ),
  (3141935738659415511501689 / 21772800000000000000000000 : ℚ),
  (22248743374721112680399221 / 154828800000000000000000000 : ℚ),
  (93442755242298311431027501 / 653184000000000000000000000 : ℚ),
  (33067002647653324277292221 / 232243200000000000000000000 : ℚ),
  (6693917854072742918321 / 47250000000000000000000 : ℚ),
  (117824443631164203599985107 / 836075520000000000000000000 : ℚ),
  (2092390585402623759217037 / 14929920000000000000000000 : ℚ),
  (1498143363025977716124443 / 10752000000000000000000000 : ℚ),
  (4711509068102202512149 / 34020000000000000000000 : ℚ),
  (575287334751127362327847039 / 4180377600000000000000000000 : ℚ),
  (6614480609634329790199 / 48384000000000000000000 : ℚ),
  (283781642346574442295759517 / 2090188800000000000000000000 : ℚ),
  (114645485866774773113099 / 850500000000000000000000 : ℚ),
  (5780003934876462635539 / 43200000000000000000000 : ℚ),
  (173439606450411357330506999 / 1306368000000000000000000000 : ℚ),
  (275284558915822350583339087 / 2090188800000000000000000000 : ℚ),
  (1462856369719889422413 / 11200000000000000000000 : ℚ),
  (2706628438078747806927729017 / 20901888000000000000000000000 : ℚ),
  (67065398865858450704363977 / 522547200000000000000000000 : ℚ),
  (98444883821746264719975283 / 774144000000000000000000000 : ℚ),
  (1836512542947916483243 / 14580000000000000000000 : ℚ),
  (20856493620390516106226753 / 167215104000000000000000000 : ℚ),
  (995652775095489535615193 / 8064000000000000000000000 : ℚ),
  (85128113113316662314263581 / 696729600000000000000000000 : ℚ),
  (6579177126650155998501793 / 54432000000000000000000000 : ℚ),
  (1028157180155970066718367 / 8601600000000000000000000 : ℚ),
  (6860847897787443829759219 / 58060800000000000000000000 : ℚ),
  (348694561426006810728369707 / 2985984000000000000000000000 : ℚ),
  (11628568698252610656481 / 100800000000000000000000 : ℚ),
  (476245487145133905844510963 / 4180377600000000000000000000 : ℚ),
  (6529589324819656001754653 / 58060800000000000000000000 : ℚ),
  (17182089428618511694646827 / 154828800000000000000000000 : ℚ),
  (17875195744755698214613537 / 163296000000000000000000000 : ℚ),
  (18047911547902295922866767 / 167215104000000000000000000 : ℚ),
  (163395175143414053263001 / 1536000000000000000000000 : ℚ),
  (146034041819532342274838621 / 1393459200000000000000000000 : ℚ),
  (731433082950986829131 / 7087500000000000000000 : ℚ),
  (13106229419624150118149711 / 129024000000000000000000000 : ℚ),
  (52222349829824460230618273 / 522547200000000000000000000 : ℚ),
  (684715349516736128382050893 / 6967296000000000000000000000 : ℚ),
  (3651209724977805813763 / 37800000000000000000000 : ℚ),
  (3148225710017713166526133 / 33177600000000000000000000 : ℚ),
  (243422672054783596539140159 / 2612736000000000000000000000 : ℚ),
  (524273787197629573913101 / 5734400000000000000000000 : ℚ),
  (366050660337519589063829 / 4082400000000000000000000 : ℚ),
  (9184965341166160990116149 / 104509440000000000000000000 : ℚ),
  (333227109248069433823087 / 3870720000000000000000000 : ℚ),
  (1761486680993590262069530129 / 20901888000000000000000000000 : ℚ),
  (256425779341464328679231 / 3110400000000000000000000 : ℚ),
  (62389530172929890579558503 / 774144000000000000000000000 : ℚ),
  (41137553240517991948487873 / 522547200000000000000000000 : ℚ),
  (64245714307494723381140741 / 836075520000000000000000000 : ℚ),
  (786899712242976212761 / 10500000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1680_k0 : checkTariffAt (1680 / 1000) tar1680 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k1 : checkTariffAt (1680 / 1000) tar1680 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k2 : checkTariffAt (1680 / 1000) tar1680 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k3 : checkTariffAt (1680 / 1000) tar1680 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k4 : checkTariffAt (1680 / 1000) tar1680 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k5 : checkTariffAt (1680 / 1000) tar1680 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k6 : checkTariffAt (1680 / 1000) tar1680 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k7 : checkTariffAt (1680 / 1000) tar1680 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k8 : checkTariffAt (1680 / 1000) tar1680 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k9 : checkTariffAt (1680 / 1000) tar1680 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k10 : checkTariffAt (1680 / 1000) tar1680 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k11 : checkTariffAt (1680 / 1000) tar1680 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k12 : checkTariffAt (1680 / 1000) tar1680 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k13 : checkTariffAt (1680 / 1000) tar1680 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k14 : checkTariffAt (1680 / 1000) tar1680 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k15 : checkTariffAt (1680 / 1000) tar1680 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k16 : checkTariffAt (1680 / 1000) tar1680 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k17 : checkTariffAt (1680 / 1000) tar1680 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k18 : checkTariffAt (1680 / 1000) tar1680 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k19 : checkTariffAt (1680 / 1000) tar1680 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k20 : checkTariffAt (1680 / 1000) tar1680 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k21 : checkTariffAt (1680 / 1000) tar1680 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k22 : checkTariffAt (1680 / 1000) tar1680 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k23 : checkTariffAt (1680 / 1000) tar1680 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k24 : checkTariffAt (1680 / 1000) tar1680 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k25 : checkTariffAt (1680 / 1000) tar1680 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k26 : checkTariffAt (1680 / 1000) tar1680 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k27 : checkTariffAt (1680 / 1000) tar1680 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k28 : checkTariffAt (1680 / 1000) tar1680 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k29 : checkTariffAt (1680 / 1000) tar1680 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k30 : checkTariffAt (1680 / 1000) tar1680 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k31 : checkTariffAt (1680 / 1000) tar1680 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k32 : checkTariffAt (1680 / 1000) tar1680 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k33 : checkTariffAt (1680 / 1000) tar1680 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k34 : checkTariffAt (1680 / 1000) tar1680 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k35 : checkTariffAt (1680 / 1000) tar1680 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k36 : checkTariffAt (1680 / 1000) tar1680 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k37 : checkTariffAt (1680 / 1000) tar1680 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k38 : checkTariffAt (1680 / 1000) tar1680 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k39 : checkTariffAt (1680 / 1000) tar1680 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k40 : checkTariffAt (1680 / 1000) tar1680 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k41 : checkTariffAt (1680 / 1000) tar1680 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k42 : checkTariffAt (1680 / 1000) tar1680 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k43 : checkTariffAt (1680 / 1000) tar1680 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k44 : checkTariffAt (1680 / 1000) tar1680 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k45 : checkTariffAt (1680 / 1000) tar1680 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k46 : checkTariffAt (1680 / 1000) tar1680 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k47 : checkTariffAt (1680 / 1000) tar1680 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k48 : checkTariffAt (1680 / 1000) tar1680 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k49 : checkTariffAt (1680 / 1000) tar1680 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k50 : checkTariffAt (1680 / 1000) tar1680 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k51 : checkTariffAt (1680 / 1000) tar1680 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k52 : checkTariffAt (1680 / 1000) tar1680 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k53 : checkTariffAt (1680 / 1000) tar1680 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k54 : checkTariffAt (1680 / 1000) tar1680 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k55 : checkTariffAt (1680 / 1000) tar1680 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k56 : checkTariffAt (1680 / 1000) tar1680 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k57 : checkTariffAt (1680 / 1000) tar1680 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k58 : checkTariffAt (1680 / 1000) tar1680 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k59 : checkTariffAt (1680 / 1000) tar1680 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k60 : checkTariffAt (1680 / 1000) tar1680 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k61 : checkTariffAt (1680 / 1000) tar1680 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k62 : checkTariffAt (1680 / 1000) tar1680 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k63 : checkTariffAt (1680 / 1000) tar1680 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k64 : checkTariffAt (1680 / 1000) tar1680 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k65 : checkTariffAt (1680 / 1000) tar1680 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k66 : checkTariffAt (1680 / 1000) tar1680 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k67 : checkTariffAt (1680 / 1000) tar1680 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k68 : checkTariffAt (1680 / 1000) tar1680 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k69 : checkTariffAt (1680 / 1000) tar1680 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k70 : checkTariffAt (1680 / 1000) tar1680 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k71 : checkTariffAt (1680 / 1000) tar1680 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k72 : checkTariffAt (1680 / 1000) tar1680 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k73 : checkTariffAt (1680 / 1000) tar1680 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k74 : checkTariffAt (1680 / 1000) tar1680 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k75 : checkTariffAt (1680 / 1000) tar1680 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k76 : checkTariffAt (1680 / 1000) tar1680 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k77 : checkTariffAt (1680 / 1000) tar1680 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k78 : checkTariffAt (1680 / 1000) tar1680 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k79 : checkTariffAt (1680 / 1000) tar1680 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k80 : checkTariffAt (1680 / 1000) tar1680 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k81 : checkTariffAt (1680 / 1000) tar1680 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k82 : checkTariffAt (1680 / 1000) tar1680 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k83 : checkTariffAt (1680 / 1000) tar1680 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k84 : checkTariffAt (1680 / 1000) tar1680 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k85 : checkTariffAt (1680 / 1000) tar1680 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k86 : checkTariffAt (1680 / 1000) tar1680 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k87 : checkTariffAt (1680 / 1000) tar1680 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k88 : checkTariffAt (1680 / 1000) tar1680 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k89 : checkTariffAt (1680 / 1000) tar1680 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k90 : checkTariffAt (1680 / 1000) tar1680 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k91 : checkTariffAt (1680 / 1000) tar1680 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k92 : checkTariffAt (1680 / 1000) tar1680 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k93 : checkTariffAt (1680 / 1000) tar1680 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k94 : checkTariffAt (1680 / 1000) tar1680 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k95 : checkTariffAt (1680 / 1000) tar1680 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k96 : checkTariffAt (1680 / 1000) tar1680 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k97 : checkTariffAt (1680 / 1000) tar1680 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k98 : checkTariffAt (1680 / 1000) tar1680 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k99 : checkTariffAt (1680 / 1000) tar1680 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k100 : checkTariffAt (1680 / 1000) tar1680 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k101 : checkTariffAt (1680 / 1000) tar1680 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k102 : checkTariffAt (1680 / 1000) tar1680 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k103 : checkTariffAt (1680 / 1000) tar1680 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k104 : checkTariffAt (1680 / 1000) tar1680 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k105 : checkTariffAt (1680 / 1000) tar1680 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k106 : checkTariffAt (1680 / 1000) tar1680 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k107 : checkTariffAt (1680 / 1000) tar1680 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k108 : checkTariffAt (1680 / 1000) tar1680 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k109 : checkTariffAt (1680 / 1000) tar1680 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k110 : checkTariffAt (1680 / 1000) tar1680 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k111 : checkTariffAt (1680 / 1000) tar1680 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k112 : checkTariffAt (1680 / 1000) tar1680 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k113 : checkTariffAt (1680 / 1000) tar1680 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k114 : checkTariffAt (1680 / 1000) tar1680 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k115 : checkTariffAt (1680 / 1000) tar1680 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k116 : checkTariffAt (1680 / 1000) tar1680 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k117 : checkTariffAt (1680 / 1000) tar1680 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k118 : checkTariffAt (1680 / 1000) tar1680 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k119 : checkTariffAt (1680 / 1000) tar1680 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k120 : checkTariffAt (1680 / 1000) tar1680 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k121 : checkTariffAt (1680 / 1000) tar1680 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k122 : checkTariffAt (1680 / 1000) tar1680 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k123 : checkTariffAt (1680 / 1000) tar1680 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k124 : checkTariffAt (1680 / 1000) tar1680 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k125 : checkTariffAt (1680 / 1000) tar1680 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k126 : checkTariffAt (1680 / 1000) tar1680 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k127 : checkTariffAt (1680 / 1000) tar1680 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k128 : checkTariffAt (1680 / 1000) tar1680 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k129 : checkTariffAt (1680 / 1000) tar1680 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k130 : checkTariffAt (1680 / 1000) tar1680 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k131 : checkTariffAt (1680 / 1000) tar1680 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k132 : checkTariffAt (1680 / 1000) tar1680 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k133 : checkTariffAt (1680 / 1000) tar1680 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k134 : checkTariffAt (1680 / 1000) tar1680 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k135 : checkTariffAt (1680 / 1000) tar1680 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k136 : checkTariffAt (1680 / 1000) tar1680 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k137 : checkTariffAt (1680 / 1000) tar1680 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k138 : checkTariffAt (1680 / 1000) tar1680 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k139 : checkTariffAt (1680 / 1000) tar1680 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k140 : checkTariffAt (1680 / 1000) tar1680 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k141 : checkTariffAt (1680 / 1000) tar1680 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k142 : checkTariffAt (1680 / 1000) tar1680 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k143 : checkTariffAt (1680 / 1000) tar1680 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1680_k144 : checkTariffAt (1680 / 1000) tar1680 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1680_ok : checkTariffs (1680 / 1000) tar1680 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1680_k0
    tar1680_k1)
    tar1680_k2)
    tar1680_k3)
    tar1680_k4)
    tar1680_k5)
    tar1680_k6)
    tar1680_k7)
    tar1680_k8)
    tar1680_k9)
    tar1680_k10)
    tar1680_k11)
    tar1680_k12)
    tar1680_k13)
    tar1680_k14)
    tar1680_k15)
    tar1680_k16)
    tar1680_k17)
    tar1680_k18)
    tar1680_k19)
    tar1680_k20)
    tar1680_k21)
    tar1680_k22)
    tar1680_k23)
    tar1680_k24)
    tar1680_k25)
    tar1680_k26)
    tar1680_k27)
    tar1680_k28)
    tar1680_k29)
    tar1680_k30)
    tar1680_k31)
    tar1680_k32)
    tar1680_k33)
    tar1680_k34)
    tar1680_k35)
    tar1680_k36)
    tar1680_k37)
    tar1680_k38)
    tar1680_k39)
    tar1680_k40)
    tar1680_k41)
    tar1680_k42)
    tar1680_k43)
    tar1680_k44)
    tar1680_k45)
    tar1680_k46)
    tar1680_k47)
    tar1680_k48)
    tar1680_k49)
    tar1680_k50)
    tar1680_k51)
    tar1680_k52)
    tar1680_k53)
    tar1680_k54)
    tar1680_k55)
    tar1680_k56)
    tar1680_k57)
    tar1680_k58)
    tar1680_k59)
    tar1680_k60)
    tar1680_k61)
    tar1680_k62)
    tar1680_k63)
    tar1680_k64)
    tar1680_k65)
    tar1680_k66)
    tar1680_k67)
    tar1680_k68)
    tar1680_k69)
    tar1680_k70)
    tar1680_k71)
    tar1680_k72)
    tar1680_k73)
    tar1680_k74)
    tar1680_k75)
    tar1680_k76)
    tar1680_k77)
    tar1680_k78)
    tar1680_k79)
    tar1680_k80)
    tar1680_k81)
    tar1680_k82)
    tar1680_k83)
    tar1680_k84)
    tar1680_k85)
    tar1680_k86)
    tar1680_k87)
    tar1680_k88)
    tar1680_k89)
    tar1680_k90)
    tar1680_k91)
    tar1680_k92)
    tar1680_k93)
    tar1680_k94)
    tar1680_k95)
    tar1680_k96)
    tar1680_k97)
    tar1680_k98)
    tar1680_k99)
    tar1680_k100)
    tar1680_k101)
    tar1680_k102)
    tar1680_k103)
    tar1680_k104)
    tar1680_k105)
    tar1680_k106)
    tar1680_k107)
    tar1680_k108)
    tar1680_k109)
    tar1680_k110)
    tar1680_k111)
    tar1680_k112)
    tar1680_k113)
    tar1680_k114)
    tar1680_k115)
    tar1680_k116)
    tar1680_k117)
    tar1680_k118)
    tar1680_k119)
    tar1680_k120)
    tar1680_k121)
    tar1680_k122)
    tar1680_k123)
    tar1680_k124)
    tar1680_k125)
    tar1680_k126)
    tar1680_k127)
    tar1680_k128)
    tar1680_k129)
    tar1680_k130)
    tar1680_k131)
    tar1680_k132)
    tar1680_k133)
    tar1680_k134)
    tar1680_k135)
    tar1680_k136)
    tar1680_k137)
    tar1680_k138)
    tar1680_k139)
    tar1680_k140)
    tar1680_k141)
    tar1680_k142)
    tar1680_k143)
    tar1680_k144)

end Selector
