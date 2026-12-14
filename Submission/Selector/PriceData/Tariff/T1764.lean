-- Tariff table `tar1764`: the values `tariff (κ/144) (1764/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1764_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1764/1000`. -/
def tar1764 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (114393759590591725149541103 / 29262643200000000000000000000 : ℚ),
  (28396891827642061592436349 / 3657830400000000000000000000 : ℚ),
  (696181921368237961510139 / 60211200000000000000000000 : ℚ),
  (34992349851228842045844613 / 2286144000000000000000000000 : ℚ),
  (555848800696495014233811589 / 29262643200000000000000000000 : ℚ),
  (15328366818320832937155287 / 677376000000000000000000000 : ℚ),
  (36519670099150007986901477 / 1393459200000000000000000000 : ℚ),
  (35401730334885846102991 / 1190700000000000000000000 : ℚ),
  (3748250163285346206196489 / 112896000000000000000000000 : ℚ),
  (26786381316332352684875701 / 731566080000000000000000000 : ℚ),
  (5848805862914248000631782891 / 146313216000000000000000000000 : ℚ),
  (73290868482382496259479 / 1693440000000000000000000 : ℚ),
  (272314509960216077863768283 / 5852528640000000000000000000 : ℚ),
  (21653014571695884504423383 / 435456000000000000000000000 : ℚ),
  (57296254094392286015650343 / 1083801600000000000000000000 : ℚ),
  (133245779883126581539817 / 2381400000000000000000000 : ℚ),
  (1726061359902679185427268819 / 29262643200000000000000000000 : ℚ),
  (2798169175084739044916669 / 45158400000000000000000000 : ℚ),
  (9493921177155676212977899807 / 146313216000000000000000000000 : ℚ),
  (10326961795785327250655333 / 152409600000000000000000000 : ℚ),
  (3414673555596245753153543 / 48384000000000000000000000 : ℚ),
  (268255221205108994546110399 / 3657830400000000000000000000 : ℚ),
  (2225322278547976989533543669 / 29262643200000000000000000000 : ℚ),
  (277662069641914324919137 / 3528000000000000000000000 : ℚ),
  (2065277859404290825253 / 25401600000000000000000 : ℚ),
  (255604819554313629660486769 / 3048192000000000000000000000 : ℚ),
  (2599653783632271536935841 / 30105600000000000000000000 : ℚ),
  (1449986928595404753609803 / 16329600000000000000000000 : ℚ),
  (13341752894131276765960805711 / 146313216000000000000000000000 : ℚ),
  (6335163574068945271391989 / 67737600000000000000000000 : ℚ),
  (116820923723838134399640733 / 1219276800000000000000000000 : ℚ),
  (43778848121347277138303 / 446512500000000000000000 : ℚ),
  (108628206607577982942793979 / 1083801600000000000000000000 : ℚ),
  (1872075585958707020742561079 / 18289152000000000000000000000 : ℚ),
  (18191515614916384531240999 / 174182400000000000000000000 : ℚ),
  (300494670127541111479837 / 2822400000000000000000000 : ℚ),
  (158669476889343227240494007 / 1463132160000000000000000000 : ℚ),
  (20186021322019956958612249 / 182891520000000000000000000 : ℚ),
  (304134897879599977488344833 / 2709504000000000000000000000 : ℚ),
  (724408999475423693127649 / 6350400000000000000000000 : ℚ),
  (2825024617148007274534156499 / 24385536000000000000000000000 : ℚ),
  (2275477814602174316974391 / 19353600000000000000000000 : ℚ),
  (3489562491906315682779470387 / 29262643200000000000000000000 : ℚ),
  (3454254741309493648842041 / 28576800000000000000000000 : ℚ),
  (44238430583905496943930787 / 361267200000000000000000000 : ℚ),
  (125973542155056692063590177 / 1016064000000000000000000000 : ℚ),
  (3671339841853517417577782833 / 29262643200000000000000000000 : ℚ),
  (33575901107662285297393 / 264600000000000000000000 : ℚ),
  (95757766951373643666688879 / 746496000000000000000000000 : ℚ),
  (5267754155945983676796361 / 40642560000000000000000000 : ℚ),
  (236448745155641646468180481 / 1806336000000000000000000000 : ℚ),
  (60418322536486959290828593 / 457228800000000000000000000 : ℚ),
  (3901700149346718855890729377 / 29262643200000000000000000000 : ℚ),
  (404862195363054176625049 / 3010560000000000000000000 : ℚ),
  (1322487418809036644668960489 / 9754214400000000000000000000 : ℚ),
  (1115600960767760186395171 / 8164800000000000000000000 : ℚ),
  (24863110708726735321342549 / 180633600000000000000000000 : ℚ),
  (101400031408712492310551467 / 731566080000000000000000000 : ℚ),
  (6804757702584334934589681493 / 48771072000000000000000000000 : ℚ),
  (396257034058101766871611 / 2822400000000000000000000 : ℚ),
  (113377919344887056089169 / 802816000000000000000000 : ℚ),
  (6925933958834713584625601 / 48771072000000000000000000 : ℚ),
  (294688374764835309831719 / 2064384000000000000000000 : ℚ),
  (640499326006931882440721 / 4465125000000000000000000 : ℚ),
  (4216675670495938790180261401 / 29262643200000000000000000000 : ℚ),
  (12252647358594272876968961 / 84672000000000000000000000 : ℚ),
  (1417034523687438701803531691 / 9754214400000000000000000000 : ℚ),
  (66663298187394037708410757 / 457228800000000000000000000 : ℚ),
  (5504844403909496045110043 / 37632000000000000000000000 : ℚ),
  (25556315150650388300968057 / 174182400000000000000000000 : ℚ),
  (2152571275460695771368259681 / 14631321600000000000000000000 : ℚ),
  (52030545125031360202789 / 352800000000000000000000 : ℚ),
  (2162453828600345965798196701 / 14631321600000000000000000000 : ℚ),
  (902710567946751801723666689 / 6096384000000000000000000000 : ℚ),
  (1339487838095791763936723 / 9031680000000000000000000 : ℚ),
  (339508372029627521390108003 / 2286144000000000000000000000 : ℚ),
  (20715811254484488202258483 / 139345920000000000000000000 : ℚ),
  (6718811999754419257702483 / 45158400000000000000000000 : ℚ),
  (3630105509359337662141240931 / 24385536000000000000000000000 : ℚ),
  (16621931897689549711403 / 111628125000000000000000 : ℚ),
  (14943208386654723084992079 / 100352000000000000000000000 : ℚ),
  (10084343213349546377048749 / 67737600000000000000000000 : ℚ),
  (1451446652246978057339462351 / 9754214400000000000000000000 : ℚ),
  (14988290859390557036689 / 100800000000000000000000 : ℚ),
  (869381789603906171874079901 / 5852528640000000000000000000 : ℚ),
  (2713496646066864630195540839 / 18289152000000000000000000000 : ℚ),
  (1338033354080347674892033 / 9031680000000000000000000 : ℚ),
  (563518162205319384048709 / 3810240000000000000000000 : ℚ),
  (3599482617650938142648863441 / 24385536000000000000000000000 : ℚ),
  (3325553470904992349274197 / 22579200000000000000000000 : ℚ),
  (1535515797425912254196980231 / 10450944000000000000000000000 : ℚ),
  (4466635655779873163107351 / 30481920000000000000000000 : ℚ),
  (26392009758099771434409479 / 180633600000000000000000000 : ℚ),
  (887929288434527088930408181 / 6096384000000000000000000000 : ℚ),
  (1061911385612105429057196091 / 7315660800000000000000000000 : ℚ),
  (15945512781624474046409 / 110250000000000000000000 : ℚ),
  (351328878234885246097456337 / 2438553600000000000000000000 : ℚ),
  (1338865811961900208835077 / 9331200000000000000000000 : ℚ),
  (258055000198681016515681739 / 1806336000000000000000000000 : ℚ),
  (1444923710968964747059949 / 10160640000000000000000000 : ℚ),
  (6902268887150131240663497491 / 48771072000000000000000000000 : ℚ),
  (238451644885417887209929 / 1693440000000000000000000 : ℚ),
  (4098639839998125887339667809 / 29262643200000000000000000000 : ℚ),
  (19902137942688855048581539 / 142884000000000000000000000 : ℚ),
  (21441315949477487908560913 / 154828800000000000000000000 : ℚ),
  (839167224704267332054261027 / 6096384000000000000000000000 : ℚ),
  (66712499625105121672845509 / 487710720000000000000000000 : ℚ),
  (255700927970793297722273 / 1881600000000000000000000 : ℚ),
  (9874363617718824337198788833 / 73156608000000000000000000000 : ℚ),
  (61281468952955701489681 / 457228800000000000000000 : ℚ),
  (721014204103478505430180679 / 5419008000000000000000000000 : ℚ),
  (26954127157543624743223 / 204120000000000000000000 : ℚ),
  (28400185557630130972072033 / 216760320000000000000000000 : ℚ),
  (17607087783351814742884843 / 135475200000000000000000000 : ℚ),
  (23280688256845176181572391 / 180633600000000000000000000 : ℚ),
  (146056903657889977027721821 / 1143072000000000000000000000 : ℚ),
  (9150362274751482606728569 / 72253440000000000000000000 : ℚ),
  (57375023274448607822661841 / 457228800000000000000000000 : ℚ),
  (288681035233849789292495933 / 2322432000000000000000000000 : ℚ),
  (130282312121722396850953 / 1058400000000000000000000 : ℚ),
  (3566004410502101667616653127 / 29262643200000000000000000000 : ℚ),
  (110289628418396109366675391 / 914457600000000000000000000 : ℚ),
  (8082977700390573039366001 / 67737600000000000000000000 : ℚ),
  (89941381761125062220172079 / 762048000000000000000000000 : ℚ),
  (9106629436847538680536909 / 78033715200000000000000000 : ℚ),
  (465107904339510978103637 / 4032000000000000000000000 : ℚ),
  (1111834038926833581710531917 / 9754214400000000000000000000 : ℚ),
  (4021973601904792138867 / 35721000000000000000000 : ℚ),
  (602494969627460957086676981 / 5419008000000000000000000000 : ℚ),
  (401441000828093381155225711 / 3657830400000000000000000000 : ℚ),
  (15844879811024237117906869747 / 146313216000000000000000000000 : ℚ),
  (113057955280754479141639 / 1058400000000000000000000 : ℚ),
  (4586441631694640933490071 / 43545600000000000000000000 : ℚ),
  (379721603868596173917671581 / 3657830400000000000000000000 : ℚ),
  (2463282354682326956665799 / 24084480000000000000000000 : ℚ),
  (28783632655817042541039809 / 285768000000000000000000000 : ℚ),
  (16119167136403897735205927 / 162570240000000000000000000 : ℚ),
  (2643440568426804723187801 / 27095040000000000000000000 : ℚ),
  (73121109097696092605058653 / 762048000000000000000000000 : ℚ),
  (770162888940967561316369 / 8164800000000000000000000 : ℚ),
  (251126368152682808991180779 / 2709504000000000000000000000 : ℚ),
  (166472678042228945085171409 / 1828915200000000000000000000 : ℚ),
  (435744548194795745527551947 / 4877107200000000000000000000 : ℚ),
  (301983602381995133321 / 3445312500000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1764_k0 : checkTariffAt (1764 / 1000) tar1764 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k1 : checkTariffAt (1764 / 1000) tar1764 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k2 : checkTariffAt (1764 / 1000) tar1764 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k3 : checkTariffAt (1764 / 1000) tar1764 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k4 : checkTariffAt (1764 / 1000) tar1764 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k5 : checkTariffAt (1764 / 1000) tar1764 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k6 : checkTariffAt (1764 / 1000) tar1764 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k7 : checkTariffAt (1764 / 1000) tar1764 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k8 : checkTariffAt (1764 / 1000) tar1764 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k9 : checkTariffAt (1764 / 1000) tar1764 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k10 : checkTariffAt (1764 / 1000) tar1764 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k11 : checkTariffAt (1764 / 1000) tar1764 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k12 : checkTariffAt (1764 / 1000) tar1764 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k13 : checkTariffAt (1764 / 1000) tar1764 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k14 : checkTariffAt (1764 / 1000) tar1764 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k15 : checkTariffAt (1764 / 1000) tar1764 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k16 : checkTariffAt (1764 / 1000) tar1764 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k17 : checkTariffAt (1764 / 1000) tar1764 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k18 : checkTariffAt (1764 / 1000) tar1764 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k19 : checkTariffAt (1764 / 1000) tar1764 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k20 : checkTariffAt (1764 / 1000) tar1764 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k21 : checkTariffAt (1764 / 1000) tar1764 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k22 : checkTariffAt (1764 / 1000) tar1764 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k23 : checkTariffAt (1764 / 1000) tar1764 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k24 : checkTariffAt (1764 / 1000) tar1764 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k25 : checkTariffAt (1764 / 1000) tar1764 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k26 : checkTariffAt (1764 / 1000) tar1764 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k27 : checkTariffAt (1764 / 1000) tar1764 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k28 : checkTariffAt (1764 / 1000) tar1764 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k29 : checkTariffAt (1764 / 1000) tar1764 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k30 : checkTariffAt (1764 / 1000) tar1764 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k31 : checkTariffAt (1764 / 1000) tar1764 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k32 : checkTariffAt (1764 / 1000) tar1764 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k33 : checkTariffAt (1764 / 1000) tar1764 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k34 : checkTariffAt (1764 / 1000) tar1764 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k35 : checkTariffAt (1764 / 1000) tar1764 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k36 : checkTariffAt (1764 / 1000) tar1764 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k37 : checkTariffAt (1764 / 1000) tar1764 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k38 : checkTariffAt (1764 / 1000) tar1764 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k39 : checkTariffAt (1764 / 1000) tar1764 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k40 : checkTariffAt (1764 / 1000) tar1764 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k41 : checkTariffAt (1764 / 1000) tar1764 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k42 : checkTariffAt (1764 / 1000) tar1764 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k43 : checkTariffAt (1764 / 1000) tar1764 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k44 : checkTariffAt (1764 / 1000) tar1764 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k45 : checkTariffAt (1764 / 1000) tar1764 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k46 : checkTariffAt (1764 / 1000) tar1764 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k47 : checkTariffAt (1764 / 1000) tar1764 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k48 : checkTariffAt (1764 / 1000) tar1764 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k49 : checkTariffAt (1764 / 1000) tar1764 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k50 : checkTariffAt (1764 / 1000) tar1764 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k51 : checkTariffAt (1764 / 1000) tar1764 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k52 : checkTariffAt (1764 / 1000) tar1764 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k53 : checkTariffAt (1764 / 1000) tar1764 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k54 : checkTariffAt (1764 / 1000) tar1764 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k55 : checkTariffAt (1764 / 1000) tar1764 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k56 : checkTariffAt (1764 / 1000) tar1764 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k57 : checkTariffAt (1764 / 1000) tar1764 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k58 : checkTariffAt (1764 / 1000) tar1764 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k59 : checkTariffAt (1764 / 1000) tar1764 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k60 : checkTariffAt (1764 / 1000) tar1764 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k61 : checkTariffAt (1764 / 1000) tar1764 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k62 : checkTariffAt (1764 / 1000) tar1764 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k63 : checkTariffAt (1764 / 1000) tar1764 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k64 : checkTariffAt (1764 / 1000) tar1764 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k65 : checkTariffAt (1764 / 1000) tar1764 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k66 : checkTariffAt (1764 / 1000) tar1764 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k67 : checkTariffAt (1764 / 1000) tar1764 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k68 : checkTariffAt (1764 / 1000) tar1764 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k69 : checkTariffAt (1764 / 1000) tar1764 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k70 : checkTariffAt (1764 / 1000) tar1764 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k71 : checkTariffAt (1764 / 1000) tar1764 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k72 : checkTariffAt (1764 / 1000) tar1764 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k73 : checkTariffAt (1764 / 1000) tar1764 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k74 : checkTariffAt (1764 / 1000) tar1764 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k75 : checkTariffAt (1764 / 1000) tar1764 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k76 : checkTariffAt (1764 / 1000) tar1764 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k77 : checkTariffAt (1764 / 1000) tar1764 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k78 : checkTariffAt (1764 / 1000) tar1764 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k79 : checkTariffAt (1764 / 1000) tar1764 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k80 : checkTariffAt (1764 / 1000) tar1764 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k81 : checkTariffAt (1764 / 1000) tar1764 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k82 : checkTariffAt (1764 / 1000) tar1764 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k83 : checkTariffAt (1764 / 1000) tar1764 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k84 : checkTariffAt (1764 / 1000) tar1764 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k85 : checkTariffAt (1764 / 1000) tar1764 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k86 : checkTariffAt (1764 / 1000) tar1764 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k87 : checkTariffAt (1764 / 1000) tar1764 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k88 : checkTariffAt (1764 / 1000) tar1764 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k89 : checkTariffAt (1764 / 1000) tar1764 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k90 : checkTariffAt (1764 / 1000) tar1764 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k91 : checkTariffAt (1764 / 1000) tar1764 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k92 : checkTariffAt (1764 / 1000) tar1764 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k93 : checkTariffAt (1764 / 1000) tar1764 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k94 : checkTariffAt (1764 / 1000) tar1764 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k95 : checkTariffAt (1764 / 1000) tar1764 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k96 : checkTariffAt (1764 / 1000) tar1764 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k97 : checkTariffAt (1764 / 1000) tar1764 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k98 : checkTariffAt (1764 / 1000) tar1764 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k99 : checkTariffAt (1764 / 1000) tar1764 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k100 : checkTariffAt (1764 / 1000) tar1764 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k101 : checkTariffAt (1764 / 1000) tar1764 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k102 : checkTariffAt (1764 / 1000) tar1764 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k103 : checkTariffAt (1764 / 1000) tar1764 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k104 : checkTariffAt (1764 / 1000) tar1764 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k105 : checkTariffAt (1764 / 1000) tar1764 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k106 : checkTariffAt (1764 / 1000) tar1764 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k107 : checkTariffAt (1764 / 1000) tar1764 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k108 : checkTariffAt (1764 / 1000) tar1764 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k109 : checkTariffAt (1764 / 1000) tar1764 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k110 : checkTariffAt (1764 / 1000) tar1764 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k111 : checkTariffAt (1764 / 1000) tar1764 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k112 : checkTariffAt (1764 / 1000) tar1764 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k113 : checkTariffAt (1764 / 1000) tar1764 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k114 : checkTariffAt (1764 / 1000) tar1764 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k115 : checkTariffAt (1764 / 1000) tar1764 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k116 : checkTariffAt (1764 / 1000) tar1764 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k117 : checkTariffAt (1764 / 1000) tar1764 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k118 : checkTariffAt (1764 / 1000) tar1764 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k119 : checkTariffAt (1764 / 1000) tar1764 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k120 : checkTariffAt (1764 / 1000) tar1764 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k121 : checkTariffAt (1764 / 1000) tar1764 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k122 : checkTariffAt (1764 / 1000) tar1764 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k123 : checkTariffAt (1764 / 1000) tar1764 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k124 : checkTariffAt (1764 / 1000) tar1764 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k125 : checkTariffAt (1764 / 1000) tar1764 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k126 : checkTariffAt (1764 / 1000) tar1764 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k127 : checkTariffAt (1764 / 1000) tar1764 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k128 : checkTariffAt (1764 / 1000) tar1764 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k129 : checkTariffAt (1764 / 1000) tar1764 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k130 : checkTariffAt (1764 / 1000) tar1764 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k131 : checkTariffAt (1764 / 1000) tar1764 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k132 : checkTariffAt (1764 / 1000) tar1764 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k133 : checkTariffAt (1764 / 1000) tar1764 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k134 : checkTariffAt (1764 / 1000) tar1764 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k135 : checkTariffAt (1764 / 1000) tar1764 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k136 : checkTariffAt (1764 / 1000) tar1764 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k137 : checkTariffAt (1764 / 1000) tar1764 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k138 : checkTariffAt (1764 / 1000) tar1764 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k139 : checkTariffAt (1764 / 1000) tar1764 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k140 : checkTariffAt (1764 / 1000) tar1764 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k141 : checkTariffAt (1764 / 1000) tar1764 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k142 : checkTariffAt (1764 / 1000) tar1764 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k143 : checkTariffAt (1764 / 1000) tar1764 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1764_k144 : checkTariffAt (1764 / 1000) tar1764 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1764_ok : checkTariffs (1764 / 1000) tar1764 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1764_k0
    tar1764_k1)
    tar1764_k2)
    tar1764_k3)
    tar1764_k4)
    tar1764_k5)
    tar1764_k6)
    tar1764_k7)
    tar1764_k8)
    tar1764_k9)
    tar1764_k10)
    tar1764_k11)
    tar1764_k12)
    tar1764_k13)
    tar1764_k14)
    tar1764_k15)
    tar1764_k16)
    tar1764_k17)
    tar1764_k18)
    tar1764_k19)
    tar1764_k20)
    tar1764_k21)
    tar1764_k22)
    tar1764_k23)
    tar1764_k24)
    tar1764_k25)
    tar1764_k26)
    tar1764_k27)
    tar1764_k28)
    tar1764_k29)
    tar1764_k30)
    tar1764_k31)
    tar1764_k32)
    tar1764_k33)
    tar1764_k34)
    tar1764_k35)
    tar1764_k36)
    tar1764_k37)
    tar1764_k38)
    tar1764_k39)
    tar1764_k40)
    tar1764_k41)
    tar1764_k42)
    tar1764_k43)
    tar1764_k44)
    tar1764_k45)
    tar1764_k46)
    tar1764_k47)
    tar1764_k48)
    tar1764_k49)
    tar1764_k50)
    tar1764_k51)
    tar1764_k52)
    tar1764_k53)
    tar1764_k54)
    tar1764_k55)
    tar1764_k56)
    tar1764_k57)
    tar1764_k58)
    tar1764_k59)
    tar1764_k60)
    tar1764_k61)
    tar1764_k62)
    tar1764_k63)
    tar1764_k64)
    tar1764_k65)
    tar1764_k66)
    tar1764_k67)
    tar1764_k68)
    tar1764_k69)
    tar1764_k70)
    tar1764_k71)
    tar1764_k72)
    tar1764_k73)
    tar1764_k74)
    tar1764_k75)
    tar1764_k76)
    tar1764_k77)
    tar1764_k78)
    tar1764_k79)
    tar1764_k80)
    tar1764_k81)
    tar1764_k82)
    tar1764_k83)
    tar1764_k84)
    tar1764_k85)
    tar1764_k86)
    tar1764_k87)
    tar1764_k88)
    tar1764_k89)
    tar1764_k90)
    tar1764_k91)
    tar1764_k92)
    tar1764_k93)
    tar1764_k94)
    tar1764_k95)
    tar1764_k96)
    tar1764_k97)
    tar1764_k98)
    tar1764_k99)
    tar1764_k100)
    tar1764_k101)
    tar1764_k102)
    tar1764_k103)
    tar1764_k104)
    tar1764_k105)
    tar1764_k106)
    tar1764_k107)
    tar1764_k108)
    tar1764_k109)
    tar1764_k110)
    tar1764_k111)
    tar1764_k112)
    tar1764_k113)
    tar1764_k114)
    tar1764_k115)
    tar1764_k116)
    tar1764_k117)
    tar1764_k118)
    tar1764_k119)
    tar1764_k120)
    tar1764_k121)
    tar1764_k122)
    tar1764_k123)
    tar1764_k124)
    tar1764_k125)
    tar1764_k126)
    tar1764_k127)
    tar1764_k128)
    tar1764_k129)
    tar1764_k130)
    tar1764_k131)
    tar1764_k132)
    tar1764_k133)
    tar1764_k134)
    tar1764_k135)
    tar1764_k136)
    tar1764_k137)
    tar1764_k138)
    tar1764_k139)
    tar1764_k140)
    tar1764_k141)
    tar1764_k142)
    tar1764_k143)
    tar1764_k144)

end Selector
