-- Tariff table `tar1725`: the values `tariff (κ/144) (1725/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1725_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1725/1000`. -/
def tar1725 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (68625319153300029967375579 / 17169408000000000000000000000 : ℚ),
  (13626133837865545364898713 / 1716940800000000000000000000 : ℚ),
  (240483843456894916405043 / 20348928000000000000000000 : ℚ),
  (209817454232289307990339 / 13413600000000000000000000 : ℚ),
  (53317770526627870512032687 / 2747105280000000000000000000 : ℚ),
  (3675166398338904609022051 / 158976000000000000000000000 : ℚ),
  (36769018792954269621638819 / 1373552640000000000000000000 : ℚ),
  (407282154524305725107117 / 13413600000000000000000000 : ℚ),
  (9580973862342570173122651 / 282624000000000000000000000 : ℚ),
  (32089139609229765514490671 / 858470400000000000000000000 : ℚ),
  (2802152853783405308395399931 / 68677632000000000000000000000 : ℚ),
  (17553511856382192130141 / 397440000000000000000000 : ℚ),
  (16302093897911927054603951 / 343388160000000000000000000 : ℚ),
  (217729671894001062707688773 / 4292352000000000000000000000 : ℚ),
  (1371489385414937016492757 / 25436160000000000000000000 : ℚ),
  (318885547107947203647419 / 5589000000000000000000000 : ℚ),
  (826003011778936399313098403 / 13735526400000000000000000000 : ℚ),
  (223131568766211346882363 / 3532800000000000000000000 : ℚ),
  (252303442636875046333931209 / 3815424000000000000000000000 : ℚ),
  (92605015248510705356093 / 1341360000000000000000000 : ℚ),
  (45716958348445567060433123 / 635904000000000000000000000 : ℚ),
  (128240898658892947985913163 / 1716940800000000000000000000 : ℚ),
  (5780435193361565505527647 / 74649600000000000000000000 : ℚ),
  (1842788006136183007707 / 23000000000000000000000 : ℚ),
  (113665049222535365012108537 / 1373552640000000000000000000 : ℚ),
  (29300814162686062524025873 / 343388160000000000000000000 : ℚ),
  (413805118007611034772141 / 4710400000000000000000000 : ℚ),
  (5384212025055269754367 / 59616000000000000000000 : ℚ),
  (141515035001370309227330297 / 1526169600000000000000000000 : ℚ),
  (2015427421364084474320639 / 21196800000000000000000000 : ℚ),
  (6688050728397303636898762369 / 68677632000000000000000000000 : ℚ),
  (5568349846178287334303 / 55890000000000000000000 : ℚ),
  (2877782713951687352821883 / 28262400000000000000000000 : ℚ),
  (49582893692266623684780787 / 476928000000000000000000000 : ℚ),
  (6743682978200350795419577 / 63590400000000000000000000 : ℚ),
  (9545718083512519037009 / 88320000000000000000000 : ℚ),
  (33594093205493879897509283 / 305233920000000000000000000 : ℚ),
  (9613694666763862439798959 / 85847040000000000000000000 : ℚ),
  (502804872367404327782767 / 4416000000000000000000000 : ℚ),
  (206892837362268018688151 / 1788480000000000000000000 : ℚ),
  (1008270484499236114630840309 / 8584704000000000000000000000 : ℚ),
  (1894462009465709850288991 / 15897600000000000000000000 : ℚ),
  (165968780858675999996620831 / 1373552640000000000000000000 : ℚ),
  (131394871254655805081439313 / 1073088000000000000000000000 : ℚ),
  (3504770678560328822724407 / 28262400000000000000000000 : ℚ),
  (4685011432247397965933641 / 37324800000000000000000000 : ℚ),
  (34883103799456666051669267 / 274710528000000000000000000 : ℚ),
  (5315440007268631643779 / 41400000000000000000000 : ℚ),
  (1485190743283078009827499187 / 11446272000000000000000000000 : ℚ),
  (45005990847790111386774251 / 343388160000000000000000000 : ℚ),
  (112195786693449252846447091 / 847872000000000000000000000 : ℚ),
  (28659833933207939524743439 / 214617600000000000000000000 : ℚ),
  (370043343220532913777263239 / 2747105280000000000000000000 : ℚ),
  (799699086298591787016503 / 5888000000000000000000000 : ℚ),
  (1880197609109101992369409679 / 13735526400000000000000000000 : ℚ),
  (18498044977968568786379729 / 134136000000000000000000000 : ℚ),
  (2207811357132131707147537 / 15897600000000000000000000 : ℚ),
  (4445022380816624758847363 / 31795200000000000000000000 : ℚ),
  (9661531279580348115025910471 / 68677632000000000000000000000 : ℚ),
  (562419936054648792379847 / 3974400000000000000000000 : ℚ),
  (3257508937470942346097764141 / 22892544000000000000000000000 : ℚ),
  (1091476138937414894620121 / 7630848000000000000000000 : ℚ),
  (324968395581555053360789 / 2260992000000000000000000 : ℚ),
  (18912199966555421031199 / 130992187500000000000000 : ℚ),
  (663792150176537161830678463 / 4578508800000000000000000000 : ℚ),
  (856933043014884708637897 / 5888000000000000000000000 : ℚ),
  (1003061766726630652425733697 / 6867763200000000000000000000 : ℚ),
  (6289348908823535168703197 / 42923520000000000000000000 : ℚ),
  (601915247877128026942569 / 4096000000000000000000000 : ℚ),
  (252967652860837263545583157 / 1716940800000000000000000000 : ℚ),
  (375635636018910173476132057 / 2543616000000000000000000000 : ℚ),
  (816832699953575956159 / 5520000000000000000000 : ℚ),
  (339345381990366694318382903 / 2289254400000000000000000000 : ℚ),
  (637197138045059199655848679 / 4292352000000000000000000000 : ℚ),
  (3780410699760618736853429 / 25436160000000000000000000 : ℚ),
  (159628914439737361149285283 / 1073088000000000000000000000 : ℚ),
  (2044520845862131784160156767 / 13735526400000000000000000000 : ℚ),
  (3156233089064969291464853 / 21196800000000000000000000 : ℚ),
  (2045409749424374794008184097 / 13735526400000000000000000000 : ℚ),
  (499276865508242774305907 / 3353400000000000000000000 : ℚ),
  (14020089182814450956794637 / 94208000000000000000000000 : ℚ),
  (51067193335834341534885431 / 343388160000000000000000000 : ℚ),
  (37791098949910036931942387 / 254361600000000000000000000 : ℚ),
  (1179530644323730163810957 / 7948800000000000000000000 : ℚ),
  (2035221694088762996861452969 / 13735526400000000000000000000 : ℚ),
  (1269814190066959361797808789 / 8584704000000000000000000000 : ℚ),
  (15019830588572390487733829 / 101744640000000000000000000 : ℚ),
  (197573254143177445332617 / 1341360000000000000000000 : ℚ),
  (1261329275350843807656838199 / 8584704000000000000000000000 : ℚ),
  (1035294467949776578955089 / 7065600000000000000000000 : ℚ),
  (5016530257447037529468044809 / 34338816000000000000000000000 : ℚ),
  (452928211039507187181643 / 3110400000000000000000000 : ℚ),
  (36910634178112707425301379 / 254361600000000000000000000 : ℚ),
  (16547892246390054558930823 / 114462720000000000000000000 : ℚ),
  (1977854621093305466795072033 / 13735526400000000000000000000 : ℚ),
  (22260901199497908001367 / 155250000000000000000000 : ℚ),
  (78427783103380913078399743 / 549421056000000000000000000 : ℚ),
  (24392966402594426101465033 / 171694080000000000000000000 : ℚ),
  (2497087747113477409734203 / 17664000000000000000000000 : ℚ),
  (251509647535055558280373 / 1788480000000000000000000 : ℚ),
  (600318264241709084816046859 / 4292352000000000000000000000 : ℚ),
  (353706228624546408255907 / 2543616000000000000000000 : ℚ),
  (949292399282316383793546521 / 6867763200000000000000000000 : ℚ),
  (6141722229762906414000473 / 44712000000000000000000000 : ℚ),
  (69425021094193665261736357 / 508723200000000000000000000 : ℚ),
  (96969032064453594434542381 / 715392000000000000000000000 : ℚ),
  (369746342746234117124939801 / 2747105280000000000000000000 : ℚ),
  (39335981669699896636641 / 294400000000000000000000 : ℚ),
  (4553485109223412093283875559 / 34338816000000000000000000000 : ℚ),
  (225892529844589238854278113 / 1716940800000000000000000000 : ℚ),
  (55324173184453309546711943 / 423936000000000000000000000 : ℚ),
  (43395703479682611596771 / 335340000000000000000000 : ℚ),
  (176209969030662737548893629 / 1373552640000000000000000000 : ℚ),
  (40424612672694015088852763 / 317952000000000000000000000 : ℚ),
  (940339001060566562546899 / 7464960000000000000000000 : ℚ),
  (22314403337596316975355809 / 178848000000000000000000000 : ℚ),
  (6983191355214838597303379 / 56524800000000000000000000 : ℚ),
  (1399780587865674022255313 / 11446272000000000000000000 : ℚ),
  (1662214754621547056192146571 / 13735526400000000000000000000 : ℚ),
  (4956219231805432965331 / 41400000000000000000000 : ℚ),
  (4065402867030105411518039683 / 34338816000000000000000000000 : ℚ),
  (200954916695741090287067279 / 1716940800000000000000000000 : ℚ),
  (29422112041057319588304473 / 254361600000000000000000000 : ℚ),
  (122627357704417530000748937 / 1073088000000000000000000000 : ℚ),
  (861195880029732842752111 / 7630848000000000000000000 : ℚ),
  (787225367784837553696307 / 7065600000000000000000000 : ℚ),
  (1510275602694740398476328181 / 13735526400000000000000000000 : ℚ),
  (22733854082337983180501 / 209587500000000000000000 : ℚ),
  (13603719320135338498342021 / 127180800000000000000000000 : ℚ),
  (1810284821682783821458973 / 17169408000000000000000000 : ℚ),
  (7134845668184510226988453811 / 68677632000000000000000000000 : ℚ),
  (406663847574709384406261 / 3974400000000000000000000 : ℚ),
  (28825332316672276826145779 / 286156800000000000000000000 : ℚ),
  (5318480155480938337999307 / 53654400000000000000000000 : ℚ),
  (1837009393833176302470277 / 18841600000000000000000000 : ℚ),
  (1428567059259102930913571 / 14904000000000000000000000 : ℚ),
  (28748849489368384440783509 / 305233920000000000000000000 : ℚ),
  (1136676462664457347549 / 12288000000000000000000 : ℚ),
  (64958759207599806315611273 / 715392000000000000000000000 : ℚ),
  (9559347603633546951986497 / 107308800000000000000000000 : ℚ),
  (222175271220181264985024987 / 2543616000000000000000000000 : ℚ),
  (146957829384568538714422247 / 1716940800000000000000000000 : ℚ),
  (230269905582166936286393101 / 2747105280000000000000000000 : ℚ),
  (5660504099459811183613 / 69000000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1725_k0 : checkTariffAt (1725 / 1000) tar1725 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k1 : checkTariffAt (1725 / 1000) tar1725 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k2 : checkTariffAt (1725 / 1000) tar1725 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k3 : checkTariffAt (1725 / 1000) tar1725 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k4 : checkTariffAt (1725 / 1000) tar1725 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k5 : checkTariffAt (1725 / 1000) tar1725 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k6 : checkTariffAt (1725 / 1000) tar1725 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k7 : checkTariffAt (1725 / 1000) tar1725 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k8 : checkTariffAt (1725 / 1000) tar1725 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k9 : checkTariffAt (1725 / 1000) tar1725 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k10 : checkTariffAt (1725 / 1000) tar1725 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k11 : checkTariffAt (1725 / 1000) tar1725 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k12 : checkTariffAt (1725 / 1000) tar1725 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k13 : checkTariffAt (1725 / 1000) tar1725 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k14 : checkTariffAt (1725 / 1000) tar1725 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k15 : checkTariffAt (1725 / 1000) tar1725 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k16 : checkTariffAt (1725 / 1000) tar1725 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k17 : checkTariffAt (1725 / 1000) tar1725 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k18 : checkTariffAt (1725 / 1000) tar1725 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k19 : checkTariffAt (1725 / 1000) tar1725 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k20 : checkTariffAt (1725 / 1000) tar1725 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k21 : checkTariffAt (1725 / 1000) tar1725 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k22 : checkTariffAt (1725 / 1000) tar1725 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k23 : checkTariffAt (1725 / 1000) tar1725 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k24 : checkTariffAt (1725 / 1000) tar1725 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k25 : checkTariffAt (1725 / 1000) tar1725 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k26 : checkTariffAt (1725 / 1000) tar1725 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k27 : checkTariffAt (1725 / 1000) tar1725 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k28 : checkTariffAt (1725 / 1000) tar1725 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k29 : checkTariffAt (1725 / 1000) tar1725 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k30 : checkTariffAt (1725 / 1000) tar1725 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k31 : checkTariffAt (1725 / 1000) tar1725 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k32 : checkTariffAt (1725 / 1000) tar1725 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k33 : checkTariffAt (1725 / 1000) tar1725 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k34 : checkTariffAt (1725 / 1000) tar1725 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k35 : checkTariffAt (1725 / 1000) tar1725 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k36 : checkTariffAt (1725 / 1000) tar1725 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k37 : checkTariffAt (1725 / 1000) tar1725 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k38 : checkTariffAt (1725 / 1000) tar1725 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k39 : checkTariffAt (1725 / 1000) tar1725 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k40 : checkTariffAt (1725 / 1000) tar1725 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k41 : checkTariffAt (1725 / 1000) tar1725 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k42 : checkTariffAt (1725 / 1000) tar1725 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k43 : checkTariffAt (1725 / 1000) tar1725 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k44 : checkTariffAt (1725 / 1000) tar1725 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k45 : checkTariffAt (1725 / 1000) tar1725 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k46 : checkTariffAt (1725 / 1000) tar1725 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k47 : checkTariffAt (1725 / 1000) tar1725 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k48 : checkTariffAt (1725 / 1000) tar1725 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k49 : checkTariffAt (1725 / 1000) tar1725 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k50 : checkTariffAt (1725 / 1000) tar1725 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k51 : checkTariffAt (1725 / 1000) tar1725 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k52 : checkTariffAt (1725 / 1000) tar1725 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k53 : checkTariffAt (1725 / 1000) tar1725 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k54 : checkTariffAt (1725 / 1000) tar1725 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k55 : checkTariffAt (1725 / 1000) tar1725 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k56 : checkTariffAt (1725 / 1000) tar1725 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k57 : checkTariffAt (1725 / 1000) tar1725 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k58 : checkTariffAt (1725 / 1000) tar1725 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k59 : checkTariffAt (1725 / 1000) tar1725 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k60 : checkTariffAt (1725 / 1000) tar1725 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k61 : checkTariffAt (1725 / 1000) tar1725 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k62 : checkTariffAt (1725 / 1000) tar1725 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k63 : checkTariffAt (1725 / 1000) tar1725 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k64 : checkTariffAt (1725 / 1000) tar1725 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k65 : checkTariffAt (1725 / 1000) tar1725 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k66 : checkTariffAt (1725 / 1000) tar1725 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k67 : checkTariffAt (1725 / 1000) tar1725 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k68 : checkTariffAt (1725 / 1000) tar1725 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k69 : checkTariffAt (1725 / 1000) tar1725 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k70 : checkTariffAt (1725 / 1000) tar1725 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k71 : checkTariffAt (1725 / 1000) tar1725 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k72 : checkTariffAt (1725 / 1000) tar1725 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k73 : checkTariffAt (1725 / 1000) tar1725 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k74 : checkTariffAt (1725 / 1000) tar1725 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k75 : checkTariffAt (1725 / 1000) tar1725 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k76 : checkTariffAt (1725 / 1000) tar1725 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k77 : checkTariffAt (1725 / 1000) tar1725 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k78 : checkTariffAt (1725 / 1000) tar1725 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k79 : checkTariffAt (1725 / 1000) tar1725 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k80 : checkTariffAt (1725 / 1000) tar1725 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k81 : checkTariffAt (1725 / 1000) tar1725 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k82 : checkTariffAt (1725 / 1000) tar1725 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k83 : checkTariffAt (1725 / 1000) tar1725 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k84 : checkTariffAt (1725 / 1000) tar1725 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k85 : checkTariffAt (1725 / 1000) tar1725 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k86 : checkTariffAt (1725 / 1000) tar1725 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k87 : checkTariffAt (1725 / 1000) tar1725 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k88 : checkTariffAt (1725 / 1000) tar1725 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k89 : checkTariffAt (1725 / 1000) tar1725 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k90 : checkTariffAt (1725 / 1000) tar1725 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k91 : checkTariffAt (1725 / 1000) tar1725 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k92 : checkTariffAt (1725 / 1000) tar1725 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k93 : checkTariffAt (1725 / 1000) tar1725 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k94 : checkTariffAt (1725 / 1000) tar1725 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k95 : checkTariffAt (1725 / 1000) tar1725 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k96 : checkTariffAt (1725 / 1000) tar1725 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k97 : checkTariffAt (1725 / 1000) tar1725 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k98 : checkTariffAt (1725 / 1000) tar1725 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k99 : checkTariffAt (1725 / 1000) tar1725 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k100 : checkTariffAt (1725 / 1000) tar1725 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k101 : checkTariffAt (1725 / 1000) tar1725 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k102 : checkTariffAt (1725 / 1000) tar1725 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k103 : checkTariffAt (1725 / 1000) tar1725 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k104 : checkTariffAt (1725 / 1000) tar1725 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k105 : checkTariffAt (1725 / 1000) tar1725 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k106 : checkTariffAt (1725 / 1000) tar1725 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k107 : checkTariffAt (1725 / 1000) tar1725 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k108 : checkTariffAt (1725 / 1000) tar1725 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k109 : checkTariffAt (1725 / 1000) tar1725 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k110 : checkTariffAt (1725 / 1000) tar1725 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k111 : checkTariffAt (1725 / 1000) tar1725 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k112 : checkTariffAt (1725 / 1000) tar1725 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k113 : checkTariffAt (1725 / 1000) tar1725 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k114 : checkTariffAt (1725 / 1000) tar1725 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k115 : checkTariffAt (1725 / 1000) tar1725 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k116 : checkTariffAt (1725 / 1000) tar1725 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k117 : checkTariffAt (1725 / 1000) tar1725 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k118 : checkTariffAt (1725 / 1000) tar1725 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k119 : checkTariffAt (1725 / 1000) tar1725 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k120 : checkTariffAt (1725 / 1000) tar1725 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k121 : checkTariffAt (1725 / 1000) tar1725 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k122 : checkTariffAt (1725 / 1000) tar1725 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k123 : checkTariffAt (1725 / 1000) tar1725 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k124 : checkTariffAt (1725 / 1000) tar1725 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k125 : checkTariffAt (1725 / 1000) tar1725 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k126 : checkTariffAt (1725 / 1000) tar1725 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k127 : checkTariffAt (1725 / 1000) tar1725 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k128 : checkTariffAt (1725 / 1000) tar1725 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k129 : checkTariffAt (1725 / 1000) tar1725 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k130 : checkTariffAt (1725 / 1000) tar1725 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k131 : checkTariffAt (1725 / 1000) tar1725 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k132 : checkTariffAt (1725 / 1000) tar1725 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k133 : checkTariffAt (1725 / 1000) tar1725 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k134 : checkTariffAt (1725 / 1000) tar1725 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k135 : checkTariffAt (1725 / 1000) tar1725 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k136 : checkTariffAt (1725 / 1000) tar1725 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k137 : checkTariffAt (1725 / 1000) tar1725 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k138 : checkTariffAt (1725 / 1000) tar1725 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k139 : checkTariffAt (1725 / 1000) tar1725 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k140 : checkTariffAt (1725 / 1000) tar1725 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k141 : checkTariffAt (1725 / 1000) tar1725 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k142 : checkTariffAt (1725 / 1000) tar1725 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k143 : checkTariffAt (1725 / 1000) tar1725 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1725_k144 : checkTariffAt (1725 / 1000) tar1725 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1725_ok : checkTariffs (1725 / 1000) tar1725 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1725_k0
    tar1725_k1)
    tar1725_k2)
    tar1725_k3)
    tar1725_k4)
    tar1725_k5)
    tar1725_k6)
    tar1725_k7)
    tar1725_k8)
    tar1725_k9)
    tar1725_k10)
    tar1725_k11)
    tar1725_k12)
    tar1725_k13)
    tar1725_k14)
    tar1725_k15)
    tar1725_k16)
    tar1725_k17)
    tar1725_k18)
    tar1725_k19)
    tar1725_k20)
    tar1725_k21)
    tar1725_k22)
    tar1725_k23)
    tar1725_k24)
    tar1725_k25)
    tar1725_k26)
    tar1725_k27)
    tar1725_k28)
    tar1725_k29)
    tar1725_k30)
    tar1725_k31)
    tar1725_k32)
    tar1725_k33)
    tar1725_k34)
    tar1725_k35)
    tar1725_k36)
    tar1725_k37)
    tar1725_k38)
    tar1725_k39)
    tar1725_k40)
    tar1725_k41)
    tar1725_k42)
    tar1725_k43)
    tar1725_k44)
    tar1725_k45)
    tar1725_k46)
    tar1725_k47)
    tar1725_k48)
    tar1725_k49)
    tar1725_k50)
    tar1725_k51)
    tar1725_k52)
    tar1725_k53)
    tar1725_k54)
    tar1725_k55)
    tar1725_k56)
    tar1725_k57)
    tar1725_k58)
    tar1725_k59)
    tar1725_k60)
    tar1725_k61)
    tar1725_k62)
    tar1725_k63)
    tar1725_k64)
    tar1725_k65)
    tar1725_k66)
    tar1725_k67)
    tar1725_k68)
    tar1725_k69)
    tar1725_k70)
    tar1725_k71)
    tar1725_k72)
    tar1725_k73)
    tar1725_k74)
    tar1725_k75)
    tar1725_k76)
    tar1725_k77)
    tar1725_k78)
    tar1725_k79)
    tar1725_k80)
    tar1725_k81)
    tar1725_k82)
    tar1725_k83)
    tar1725_k84)
    tar1725_k85)
    tar1725_k86)
    tar1725_k87)
    tar1725_k88)
    tar1725_k89)
    tar1725_k90)
    tar1725_k91)
    tar1725_k92)
    tar1725_k93)
    tar1725_k94)
    tar1725_k95)
    tar1725_k96)
    tar1725_k97)
    tar1725_k98)
    tar1725_k99)
    tar1725_k100)
    tar1725_k101)
    tar1725_k102)
    tar1725_k103)
    tar1725_k104)
    tar1725_k105)
    tar1725_k106)
    tar1725_k107)
    tar1725_k108)
    tar1725_k109)
    tar1725_k110)
    tar1725_k111)
    tar1725_k112)
    tar1725_k113)
    tar1725_k114)
    tar1725_k115)
    tar1725_k116)
    tar1725_k117)
    tar1725_k118)
    tar1725_k119)
    tar1725_k120)
    tar1725_k121)
    tar1725_k122)
    tar1725_k123)
    tar1725_k124)
    tar1725_k125)
    tar1725_k126)
    tar1725_k127)
    tar1725_k128)
    tar1725_k129)
    tar1725_k130)
    tar1725_k131)
    tar1725_k132)
    tar1725_k133)
    tar1725_k134)
    tar1725_k135)
    tar1725_k136)
    tar1725_k137)
    tar1725_k138)
    tar1725_k139)
    tar1725_k140)
    tar1725_k141)
    tar1725_k142)
    tar1725_k143)
    tar1725_k144)

end Selector
