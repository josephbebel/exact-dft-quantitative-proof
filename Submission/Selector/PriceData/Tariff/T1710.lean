-- Tariff table `tar1710`: the values `tariff (κ/144) (1710/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1710_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1710/1000`. -/
def tar1710 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (76245533265373033500343097 / 18911232000000000000000000000 : ℚ),
  (11353665262983646993953403 / 1418342400000000000000000000 : ℚ),
  (5009116044477459134958271 / 420249600000000000000000000 : ℚ),
  (6992107986774333448782583 / 443232000000000000000000000 : ℚ),
  (222085111451381670259839359 / 11346739200000000000000000000 : ℚ),
  (2040956434792901199330131 / 87552000000000000000000000 : ℚ),
  (945268382027914960353907 / 35020800000000000000000000 : ℚ),
  (135688540855052164640773 / 4432320000000000000000000 : ℚ),
  (2992250861255354843124437 / 87552000000000000000000000 : ℚ),
  (10689170284928489565753047 / 283668480000000000000000000 : ℚ),
  (2333383807121008753892656639 / 56733696000000000000000000000 : ℚ),
  (1217993927980018498129 / 27360000000000000000000 : ℚ),
  (108583362976104597098615711 / 2269347840000000000000000000 : ℚ),
  (72506115591114139440141853 / 1418342400000000000000000000 : ℚ),
  (4566843679745388739202003 / 84049920000000000000000000 : ℚ),
  (398158531004388336324109 / 6925500000000000000000000 : ℚ),
  (687507332495955122119425971 / 11346739200000000000000000000 : ℚ),
  (139278250157959942572121 / 2188800000000000000000000 : ℚ),
  (3108049882412472242151013 / 46656000000000000000000000 : ℚ),
  (1232947974876729400430663 / 17729280000000000000000000 : ℚ),
  (50718948630424599147969683 / 700416000000000000000000000 : ℚ),
  (21339005039322545874815363 / 283668480000000000000000000 : ℚ),
  (294942720005904142223230211 / 3782246400000000000000000000 : ℚ),
  (165554953978564731734119 / 2052000000000000000000000 : ℚ),
  (10504840524478511668097951 / 126074880000000000000000000 : ℚ),
  (121847382516139148649049433 / 1418342400000000000000000000 : ℚ),
  (4129567754858100075749879 / 46694400000000000000000000 : ℚ),
  (16118054444353126755997643 / 177292800000000000000000000 : ℚ),
  (2647482039435917576698303073 / 28366848000000000000000000000 : ℚ),
  (872716712005827960263 / 9120000000000000000000 : ℚ),
  (5559885228570440685797052833 / 56733696000000000000000000000 : ℚ),
  (34714620467450396661023 / 346275000000000000000000 : ℚ),
  (1594590684354373527998823 / 15564800000000000000000000 : ℚ),
  (185431774929232937010449243 / 1772928000000000000000000000 : ℚ),
  (80696769223539864911854631 / 756449280000000000000000000 : ℚ),
  (1189741331501547590781619 / 10944000000000000000000000 : ℚ),
  (251196582472029372535290929 / 2269347840000000000000000000 : ℚ),
  (840678704197564213364047 / 7464960000000000000000000 : ℚ),
  (240569040734418130428035417 / 2101248000000000000000000000 : ℚ),
  (2577557410825170866186101 / 22161600000000000000000000 : ℚ),
  (2232907209001470528527679779 / 18911232000000000000000000000 : ℚ),
  (65546905986182367276677 / 547200000000000000000000 : ℚ),
  (229670238573341826953462521 / 1891123200000000000000000000 : ℚ),
  (109083580700593518960377023 / 886464000000000000000000000 : ℚ),
  (4363978524300661645554463 / 35020800000000000000000000 : ℚ),
  (11179705512731722725661291 / 88646400000000000000000000 : ℚ),
  (18093661540008322923070061 / 141834240000000000000000000 : ℚ),
  (2646492049707699710231 / 20520000000000000000000 : ℚ),
  (231053072764473367171419433 / 1772928000000000000000000000 : ℚ),
  (37337565872096818157593039 / 283668480000000000000000000 : ℚ),
  (2585213724168175024726051 / 19456000000000000000000000 : ℚ),
  (3961784454907195892408683 / 29548800000000000000000000 : ℚ),
  (15343919769936335033634119 / 113467392000000000000000000 : ℚ),
  (397865356864973281094131 / 2918400000000000000000000 : ℚ),
  (259809081386402386836117353 / 1891123200000000000000000000 : ℚ),
  (5111515709197531542859697 / 36936000000000000000000000 : ℚ),
  (3082092915247125495141133 / 22118400000000000000000000 : ℚ),
  (49732074700340886589743157 / 354585600000000000000000000 : ℚ),
  (1601199620143216262078399531 / 11346739200000000000000000000 : ℚ),
  (931965977757836620055737 / 6566400000000000000000000 : ℚ),
  (8095715237575938223951081111 / 56733696000000000000000000000 : ℚ),
  (2712201759299932377476827 / 18911232000000000000000000 : ℚ),
  (50462197125351747877931 / 350208000000000000000000 : ℚ),
  (55681336288565724853073 / 384750000000000000000000 : ℚ),
  (164872778171447382307266581 / 1134673920000000000000000000 : ℚ),
  (3830634949224997234982317 / 26265600000000000000000000 : ℚ),
  (332086608155380631846289749 / 2269347840000000000000000000 : ℚ),
  (26023876598237746004252059 / 177292800000000000000000000 : ℚ),
  (154641074010389647753683193 / 1050624000000000000000000000 : ℚ),
  (26159744869991963487231053 / 177292800000000000000000000 : ℚ),
  (1677832481167707115850689561 / 11346739200000000000000000000 : ℚ),
  (40532267803893739077599 / 273600000000000000000000 : ℚ),
  (1683593061520409375042286923 / 11346739200000000000000000000 : ℚ),
  (35119859488502436140845447 / 236390400000000000000000000 : ℚ),
  (347209677038169378256721 / 2334720000000000000000000 : ℚ),
  (1388696250827133425790739 / 9331200000000000000000000 : ℚ),
  (1689404357147382101296216841 / 11346739200000000000000000000 : ℚ),
  (977831286429760425649351 / 6566400000000000000000000 : ℚ),
  (8447616278568654947245511921 / 56733696000000000000000000000 : ℚ),
  (137443118888038431817309 / 923400000000000000000000 : ℚ),
  (1447042310610266680676381 / 9728000000000000000000000 : ℚ),
  (210789363133212670848673637 / 1418342400000000000000000000 : ℚ),
  (842179823368920230765284079 / 5673369600000000000000000000 : ℚ),
  (4866807651241115295956599 / 32832000000000000000000000 : ℚ),
  (1679146493100984787768975277 / 11346739200000000000000000000 : ℚ),
  (20948716438025424428867213 / 141834240000000000000000000 : ℚ),
  (12386855980512223471747943 / 84049920000000000000000000 : ℚ),
  (16290386640102219078871 / 110808000000000000000000 : ℚ),
  (69317991431723651099574883 / 472780800000000000000000000 : ℚ),
  (51195016761960325471877 / 350208000000000000000000 : ℚ),
  (1653400218656288346201385487 / 11346739200000000000000000000 : ℚ),
  (12872509397364396782486063 / 88646400000000000000000000 : ℚ),
  (60798736221201946649600489 / 420249600000000000000000000 : ℚ),
  (28386434478633777691666259 / 196992000000000000000000000 : ℚ),
  (85692833042260064938071203 / 597196800000000000000000000 : ℚ),
  (3664111921909932351133 / 25650000000000000000000 : ℚ),
  (268871517886335826981673771 / 1891123200000000000000000000 : ℚ),
  (100324870959070335048602771 / 709171200000000000000000000 : ℚ),
  (24641924638139641812571949 / 175104000000000000000000000 : ℚ),
  (2481296587950049675443431 / 17729280000000000000000000 : ℚ),
  (1315751329028903092098752903 / 9455616000000000000000000000 : ℚ),
  (1816454174528697181638971 / 13132800000000000000000000 : ℚ),
  (1559578600502126644325767999 / 11346739200000000000000000000 : ℚ),
  (5043595434472837590517087 / 36936000000000000000000000 : ℚ),
  (9499151184105881060215561 / 70041600000000000000000000 : ℚ),
  (477497765559331185660274039 / 3545856000000000000000000000 : ℚ),
  (20223838788848247533565037 / 151289856000000000000000000 : ℚ),
  (96788321684325428420777 / 729600000000000000000000 : ℚ),
  (1866736697872743342074249711 / 14183424000000000000000000000 : ℚ),
  (61716847383484200021460259 / 472780800000000000000000000 : ℚ),
  (67995425690188253974924349 / 525312000000000000000000000 : ℚ),
  (3949338650315824881899 / 30780000000000000000000 : ℚ),
  (96183840676888407550232933 / 756449280000000000000000000 : ℚ),
  (1741381178372732940817699 / 13824000000000000000000000 : ℚ),
  (117966051442855538566570537 / 945561600000000000000000000 : ℚ),
  (36499027872684994660101031 / 295488000000000000000000000 : ℚ),
  (17126420239792224725968031 / 140083200000000000000000000 : ℚ),
  (171578615116202605245229157 / 1418342400000000000000000000 : ℚ),
  (6788667489190611615657125969 / 56733696000000000000000000000 : ℚ),
  (1348859812622177503487 / 11400000000000000000000 : ℚ),
  (3317766004235068571498067253 / 28366848000000000000000000000 : ℚ),
  (163922878196053292926540597 / 1418342400000000000000000000 : ℚ),
  (1999061632931499907258087 / 17510400000000000000000000 : ℚ),
  (260241140062333967766217 / 2308500000000000000000000 : ℚ),
  (25252461266255903768799443 / 226934784000000000000000000 : ℚ),
  (1922613356816377214778833 / 17510400000000000000000000 : ℚ),
  (1228832493934941408375495731 / 11346739200000000000000000000 : ℚ),
  (73948012106915012779541 / 692550000000000000000000 : ℚ),
  (14741391351462144368470237 / 140083200000000000000000000 : ℚ),
  (2450629000200406472412757 / 23639040000000000000000000 : ℚ),
  (1930526491198493592452026781 / 18911232000000000000000000000 : ℚ),
  (659779287755245012234477 / 6566400000000000000000000 : ℚ),
  (14758605694554766753746091 / 149299200000000000000000000 : ℚ),
  (689366323428566064426249307 / 7091712000000000000000000000 : ℚ),
  (892262385410959102758989 / 9338880000000000000000000 : ℚ),
  (10400351491036928689093759 / 110808000000000000000000000 : ℚ),
  (10456816006268442850687243 / 113467392000000000000000000 : ℚ),
  (316715896359939314378603 / 3502080000000000000000000 : ℚ),
  (1258041959358710065174329581 / 14183424000000000000000000000 : ℚ),
  (15414181816992760819766389 / 177292800000000000000000000 : ℚ),
  (29826714134557550617049033 / 350208000000000000000000000 : ℚ),
  (2956472128644973533471869 / 35458560000000000000000000 : ℚ),
  (308522685216247959773068447 / 3782246400000000000000000000 : ℚ),
  (13636915147336964889079 / 171000000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1710_k0 : checkTariffAt (1710 / 1000) tar1710 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k1 : checkTariffAt (1710 / 1000) tar1710 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k2 : checkTariffAt (1710 / 1000) tar1710 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k3 : checkTariffAt (1710 / 1000) tar1710 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k4 : checkTariffAt (1710 / 1000) tar1710 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k5 : checkTariffAt (1710 / 1000) tar1710 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k6 : checkTariffAt (1710 / 1000) tar1710 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k7 : checkTariffAt (1710 / 1000) tar1710 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k8 : checkTariffAt (1710 / 1000) tar1710 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k9 : checkTariffAt (1710 / 1000) tar1710 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k10 : checkTariffAt (1710 / 1000) tar1710 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k11 : checkTariffAt (1710 / 1000) tar1710 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k12 : checkTariffAt (1710 / 1000) tar1710 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k13 : checkTariffAt (1710 / 1000) tar1710 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k14 : checkTariffAt (1710 / 1000) tar1710 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k15 : checkTariffAt (1710 / 1000) tar1710 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k16 : checkTariffAt (1710 / 1000) tar1710 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k17 : checkTariffAt (1710 / 1000) tar1710 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k18 : checkTariffAt (1710 / 1000) tar1710 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k19 : checkTariffAt (1710 / 1000) tar1710 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k20 : checkTariffAt (1710 / 1000) tar1710 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k21 : checkTariffAt (1710 / 1000) tar1710 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k22 : checkTariffAt (1710 / 1000) tar1710 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k23 : checkTariffAt (1710 / 1000) tar1710 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k24 : checkTariffAt (1710 / 1000) tar1710 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k25 : checkTariffAt (1710 / 1000) tar1710 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k26 : checkTariffAt (1710 / 1000) tar1710 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k27 : checkTariffAt (1710 / 1000) tar1710 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k28 : checkTariffAt (1710 / 1000) tar1710 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k29 : checkTariffAt (1710 / 1000) tar1710 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k30 : checkTariffAt (1710 / 1000) tar1710 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k31 : checkTariffAt (1710 / 1000) tar1710 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k32 : checkTariffAt (1710 / 1000) tar1710 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k33 : checkTariffAt (1710 / 1000) tar1710 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k34 : checkTariffAt (1710 / 1000) tar1710 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k35 : checkTariffAt (1710 / 1000) tar1710 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k36 : checkTariffAt (1710 / 1000) tar1710 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k37 : checkTariffAt (1710 / 1000) tar1710 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k38 : checkTariffAt (1710 / 1000) tar1710 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k39 : checkTariffAt (1710 / 1000) tar1710 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k40 : checkTariffAt (1710 / 1000) tar1710 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k41 : checkTariffAt (1710 / 1000) tar1710 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k42 : checkTariffAt (1710 / 1000) tar1710 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k43 : checkTariffAt (1710 / 1000) tar1710 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k44 : checkTariffAt (1710 / 1000) tar1710 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k45 : checkTariffAt (1710 / 1000) tar1710 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k46 : checkTariffAt (1710 / 1000) tar1710 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k47 : checkTariffAt (1710 / 1000) tar1710 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k48 : checkTariffAt (1710 / 1000) tar1710 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k49 : checkTariffAt (1710 / 1000) tar1710 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k50 : checkTariffAt (1710 / 1000) tar1710 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k51 : checkTariffAt (1710 / 1000) tar1710 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k52 : checkTariffAt (1710 / 1000) tar1710 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k53 : checkTariffAt (1710 / 1000) tar1710 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k54 : checkTariffAt (1710 / 1000) tar1710 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k55 : checkTariffAt (1710 / 1000) tar1710 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k56 : checkTariffAt (1710 / 1000) tar1710 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k57 : checkTariffAt (1710 / 1000) tar1710 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k58 : checkTariffAt (1710 / 1000) tar1710 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k59 : checkTariffAt (1710 / 1000) tar1710 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k60 : checkTariffAt (1710 / 1000) tar1710 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k61 : checkTariffAt (1710 / 1000) tar1710 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k62 : checkTariffAt (1710 / 1000) tar1710 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k63 : checkTariffAt (1710 / 1000) tar1710 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k64 : checkTariffAt (1710 / 1000) tar1710 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k65 : checkTariffAt (1710 / 1000) tar1710 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k66 : checkTariffAt (1710 / 1000) tar1710 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k67 : checkTariffAt (1710 / 1000) tar1710 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k68 : checkTariffAt (1710 / 1000) tar1710 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k69 : checkTariffAt (1710 / 1000) tar1710 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k70 : checkTariffAt (1710 / 1000) tar1710 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k71 : checkTariffAt (1710 / 1000) tar1710 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k72 : checkTariffAt (1710 / 1000) tar1710 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k73 : checkTariffAt (1710 / 1000) tar1710 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k74 : checkTariffAt (1710 / 1000) tar1710 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k75 : checkTariffAt (1710 / 1000) tar1710 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k76 : checkTariffAt (1710 / 1000) tar1710 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k77 : checkTariffAt (1710 / 1000) tar1710 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k78 : checkTariffAt (1710 / 1000) tar1710 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k79 : checkTariffAt (1710 / 1000) tar1710 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k80 : checkTariffAt (1710 / 1000) tar1710 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k81 : checkTariffAt (1710 / 1000) tar1710 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k82 : checkTariffAt (1710 / 1000) tar1710 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k83 : checkTariffAt (1710 / 1000) tar1710 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k84 : checkTariffAt (1710 / 1000) tar1710 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k85 : checkTariffAt (1710 / 1000) tar1710 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k86 : checkTariffAt (1710 / 1000) tar1710 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k87 : checkTariffAt (1710 / 1000) tar1710 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k88 : checkTariffAt (1710 / 1000) tar1710 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k89 : checkTariffAt (1710 / 1000) tar1710 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k90 : checkTariffAt (1710 / 1000) tar1710 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k91 : checkTariffAt (1710 / 1000) tar1710 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k92 : checkTariffAt (1710 / 1000) tar1710 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k93 : checkTariffAt (1710 / 1000) tar1710 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k94 : checkTariffAt (1710 / 1000) tar1710 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k95 : checkTariffAt (1710 / 1000) tar1710 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k96 : checkTariffAt (1710 / 1000) tar1710 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k97 : checkTariffAt (1710 / 1000) tar1710 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k98 : checkTariffAt (1710 / 1000) tar1710 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k99 : checkTariffAt (1710 / 1000) tar1710 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k100 : checkTariffAt (1710 / 1000) tar1710 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k101 : checkTariffAt (1710 / 1000) tar1710 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k102 : checkTariffAt (1710 / 1000) tar1710 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k103 : checkTariffAt (1710 / 1000) tar1710 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k104 : checkTariffAt (1710 / 1000) tar1710 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k105 : checkTariffAt (1710 / 1000) tar1710 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k106 : checkTariffAt (1710 / 1000) tar1710 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k107 : checkTariffAt (1710 / 1000) tar1710 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k108 : checkTariffAt (1710 / 1000) tar1710 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k109 : checkTariffAt (1710 / 1000) tar1710 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k110 : checkTariffAt (1710 / 1000) tar1710 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k111 : checkTariffAt (1710 / 1000) tar1710 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k112 : checkTariffAt (1710 / 1000) tar1710 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k113 : checkTariffAt (1710 / 1000) tar1710 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k114 : checkTariffAt (1710 / 1000) tar1710 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k115 : checkTariffAt (1710 / 1000) tar1710 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k116 : checkTariffAt (1710 / 1000) tar1710 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k117 : checkTariffAt (1710 / 1000) tar1710 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k118 : checkTariffAt (1710 / 1000) tar1710 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k119 : checkTariffAt (1710 / 1000) tar1710 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k120 : checkTariffAt (1710 / 1000) tar1710 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k121 : checkTariffAt (1710 / 1000) tar1710 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k122 : checkTariffAt (1710 / 1000) tar1710 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k123 : checkTariffAt (1710 / 1000) tar1710 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k124 : checkTariffAt (1710 / 1000) tar1710 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k125 : checkTariffAt (1710 / 1000) tar1710 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k126 : checkTariffAt (1710 / 1000) tar1710 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k127 : checkTariffAt (1710 / 1000) tar1710 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k128 : checkTariffAt (1710 / 1000) tar1710 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k129 : checkTariffAt (1710 / 1000) tar1710 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k130 : checkTariffAt (1710 / 1000) tar1710 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k131 : checkTariffAt (1710 / 1000) tar1710 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k132 : checkTariffAt (1710 / 1000) tar1710 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k133 : checkTariffAt (1710 / 1000) tar1710 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k134 : checkTariffAt (1710 / 1000) tar1710 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k135 : checkTariffAt (1710 / 1000) tar1710 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k136 : checkTariffAt (1710 / 1000) tar1710 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k137 : checkTariffAt (1710 / 1000) tar1710 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k138 : checkTariffAt (1710 / 1000) tar1710 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k139 : checkTariffAt (1710 / 1000) tar1710 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k140 : checkTariffAt (1710 / 1000) tar1710 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k141 : checkTariffAt (1710 / 1000) tar1710 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k142 : checkTariffAt (1710 / 1000) tar1710 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k143 : checkTariffAt (1710 / 1000) tar1710 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1710_k144 : checkTariffAt (1710 / 1000) tar1710 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1710_ok : checkTariffs (1710 / 1000) tar1710 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1710_k0
    tar1710_k1)
    tar1710_k2)
    tar1710_k3)
    tar1710_k4)
    tar1710_k5)
    tar1710_k6)
    tar1710_k7)
    tar1710_k8)
    tar1710_k9)
    tar1710_k10)
    tar1710_k11)
    tar1710_k12)
    tar1710_k13)
    tar1710_k14)
    tar1710_k15)
    tar1710_k16)
    tar1710_k17)
    tar1710_k18)
    tar1710_k19)
    tar1710_k20)
    tar1710_k21)
    tar1710_k22)
    tar1710_k23)
    tar1710_k24)
    tar1710_k25)
    tar1710_k26)
    tar1710_k27)
    tar1710_k28)
    tar1710_k29)
    tar1710_k30)
    tar1710_k31)
    tar1710_k32)
    tar1710_k33)
    tar1710_k34)
    tar1710_k35)
    tar1710_k36)
    tar1710_k37)
    tar1710_k38)
    tar1710_k39)
    tar1710_k40)
    tar1710_k41)
    tar1710_k42)
    tar1710_k43)
    tar1710_k44)
    tar1710_k45)
    tar1710_k46)
    tar1710_k47)
    tar1710_k48)
    tar1710_k49)
    tar1710_k50)
    tar1710_k51)
    tar1710_k52)
    tar1710_k53)
    tar1710_k54)
    tar1710_k55)
    tar1710_k56)
    tar1710_k57)
    tar1710_k58)
    tar1710_k59)
    tar1710_k60)
    tar1710_k61)
    tar1710_k62)
    tar1710_k63)
    tar1710_k64)
    tar1710_k65)
    tar1710_k66)
    tar1710_k67)
    tar1710_k68)
    tar1710_k69)
    tar1710_k70)
    tar1710_k71)
    tar1710_k72)
    tar1710_k73)
    tar1710_k74)
    tar1710_k75)
    tar1710_k76)
    tar1710_k77)
    tar1710_k78)
    tar1710_k79)
    tar1710_k80)
    tar1710_k81)
    tar1710_k82)
    tar1710_k83)
    tar1710_k84)
    tar1710_k85)
    tar1710_k86)
    tar1710_k87)
    tar1710_k88)
    tar1710_k89)
    tar1710_k90)
    tar1710_k91)
    tar1710_k92)
    tar1710_k93)
    tar1710_k94)
    tar1710_k95)
    tar1710_k96)
    tar1710_k97)
    tar1710_k98)
    tar1710_k99)
    tar1710_k100)
    tar1710_k101)
    tar1710_k102)
    tar1710_k103)
    tar1710_k104)
    tar1710_k105)
    tar1710_k106)
    tar1710_k107)
    tar1710_k108)
    tar1710_k109)
    tar1710_k110)
    tar1710_k111)
    tar1710_k112)
    tar1710_k113)
    tar1710_k114)
    tar1710_k115)
    tar1710_k116)
    tar1710_k117)
    tar1710_k118)
    tar1710_k119)
    tar1710_k120)
    tar1710_k121)
    tar1710_k122)
    tar1710_k123)
    tar1710_k124)
    tar1710_k125)
    tar1710_k126)
    tar1710_k127)
    tar1710_k128)
    tar1710_k129)
    tar1710_k130)
    tar1710_k131)
    tar1710_k132)
    tar1710_k133)
    tar1710_k134)
    tar1710_k135)
    tar1710_k136)
    tar1710_k137)
    tar1710_k138)
    tar1710_k139)
    tar1710_k140)
    tar1710_k141)
    tar1710_k142)
    tar1710_k143)
    tar1710_k144)

end Selector
