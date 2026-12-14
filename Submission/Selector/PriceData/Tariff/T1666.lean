-- Tariff table `tar1666`: the values `tariff (κ/144) (1666/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1666_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1666/1000`. -/
def tar1666 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (142932918385635636225123923 / 34546176000000000000000000000 : ℚ),
  (170239089786922540708281967 / 20727705600000000000000000000 : ℚ),
  (56319616259960554975647757 / 4606156800000000000000000000 : ℚ),
  (314397871144510278556049033 / 19432224000000000000000000000 : ℚ),
  (51999757114424397300672389 / 2590963200000000000000000000 : ℚ),
  (275200014371281704557442829 / 11515392000000000000000000000 : ℚ),
  (983047844508917097048548569 / 35533209600000000000000000000 : ℚ),
  (3810075099108899590146481 / 121451400000000000000000000 : ℚ),
  (29867737766496195161843727 / 852992000000000000000000000 : ℚ),
  (80004565608190666299294523 / 2072770560000000000000000000 : ℚ),
  (4190559924790750874440644169 / 99492986880000000000000000000 : ℚ),
  (2624307764919533839730231 / 57576960000000000000000000 : ℚ),
  (4872960184696912085638857631 / 99492986880000000000000000000 : ℚ),
  (464735640738120930724573103 / 8883302400000000000000000000 : ℚ),
  (28451912204445610464718943 / 511795200000000000000000000 : ℚ),
  (4463966047535849287931437 / 75907125000000000000000000 : ℚ),
  (100734072142265656482518087 / 1625702400000000000000000000 : ℚ),
  (2774696467850481427034501 / 42649600000000000000000000 : ℚ),
  (6272855310716840499422723789 / 92123136000000000000000000000 : ℚ),
  (6819594390222717224229599 / 95961600000000000000000000 : ℚ),
  (486801763265956754108789123 / 6580224000000000000000000000 : ℚ),
  (2388863008681109648246818747 / 31091558400000000000000000000 : ℚ),
  (39611647028408305724444173511 / 497464934400000000000000000000 : ℚ),
  (14819089563982926918071443 / 179928000000000000000000000 : ℚ),
  (470026844457478132724130919 / 5527388160000000000000000000 : ℚ),
  (27252209119674322354415923741 / 310915584000000000000000000000 : ℚ),
  (3847331461223800779792957 / 42649600000000000000000000 : ℚ),
  (25735344735985010774868307 / 277603200000000000000000000 : ℚ),
  (118327579716755351900076345811 / 1243662336000000000000000000000 : ℚ),
  (44921542960848990279729049 / 460615680000000000000000000 : ℚ),
  (124176386287774284099986985227 / 1243662336000000000000000000000 : ℚ),
  (38755045123770402516083 / 379535625000000000000000 : ℚ),
  (106779343274924991027527483 / 1023590400000000000000000000 : ℚ),
  (486800751002126410202024767 / 4572288000000000000000000000 : ℚ),
  (7714945920625752718955131871 / 71066419200000000000000000000 : ℚ),
  (5896025075599526846061133 / 53312000000000000000000000 : ℚ),
  (933352618423675808082743723 / 8291082240000000000000000000 : ℚ),
  (7416309941032635991308011 / 64774080000000000000000000 : ℚ),
  (198509728963997934637163557 / 1705984000000000000000000000 : ℚ),
  (114816070063326245997975901 / 971611200000000000000000000 : ℚ),
  (298292883871382414075982172027 / 2487324672000000000000000000000 : ℚ),
  (2500985041216705279502299 / 20563200000000000000000000 : ℚ),
  (7665217128133263130488710713 / 62183116800000000000000000000 : ℚ),
  (485253509692765518981137011 / 3886444800000000000000000000 : ℚ),
  (86249823133270270070455819 / 682393600000000000000000000 : ℚ),
  (662634471795286567904635001 / 5181926400000000000000000000 : ℚ),
  (64322973157289274665865324481 / 497464934400000000000000000000 : ℚ),
  (293902245479745534773531 / 2249100000000000000000000 : ℚ),
  (3350182475989088022735889681 / 25380864000000000000000000000 : ℚ),
  (552453717647314230692990713 / 4145541120000000000000000000 : ℚ),
  (728750015032432760882319319 / 5419008000000000000000000000 : ℚ),
  (70289752906499615477053109 / 518192640000000000000000000 : ℚ),
  (68031352882745961744178065053 / 497464934400000000000000000000 : ℚ),
  (73472861142100814887037 / 533120000000000000000000 : ℚ),
  (1151021152909484760650988277 / 8291082240000000000000000000 : ℚ),
  (16168701213000820747619957 / 115668000000000000000000000 : ℚ),
  (2592237753377634528886291793 / 18424627200000000000000000000 : ℚ),
  (24450575888575477038485299 / 172730880000000000000000000 : ℚ),
  (354101257024815051101574500153 / 2487324672000000000000000000000 : ℚ),
  (5150345997841625324691061 / 35985600000000000000000000 : ℚ),
  (89440300401175703620215449353 / 621831168000000000000000000000 : ℚ),
  (69330643708097921976283 / 479808000000000000000000 : ℚ),
  (565846646974563235302047 / 3899392000000000000000000 : ℚ),
  (22116105699492544519787107 / 151814250000000000000000000 : ℚ),
  (24242903759039810304857933503 / 165821644800000000000000000000 : ℚ),
  (70374274672114132300545817 / 479808000000000000000000000 : ℚ),
  (3658813004433717978180586871 / 24873246720000000000000000000 : ℚ),
  (22477188591187166015047117 / 152409600000000000000000000 : ℚ),
  (2269509118348733511146792167 / 15353856000000000000000000000 : ℚ),
  (657822444298132015519694897 / 4441651200000000000000000000 : ℚ),
  (368988987789428522642074924837 / 2487324672000000000000000000000 : ℚ),
  (197984575254302391600541 / 1332800000000000000000000 : ℚ),
  (616458017422028703563468773 / 4145541120000000000000000000 : ℚ),
  (46269278224558421328775456541 / 310915584000000000000000000000 : ℚ),
  (548631098169494147642089553 / 3684925440000000000000000000 : ℚ),
  (5787361278075918677740518109 / 38864448000000000000000000000 : ℚ),
  (15676217375560169274833473 / 105283584000000000000000000 : ℚ),
  (342782919790351164292970197 / 2303078400000000000000000000 : ℚ),
  (23122306192429285080567492907 / 155457792000000000000000000000 : ℚ),
  (902357662753724808474527 / 6072570000000000000000000 : ℚ),
  (253191344530968349424478219 / 1705984000000000000000000000 : ℚ),
  (575937147140514978731443171 / 3886444800000000000000000000 : ℚ),
  (73589422393075086355854872243 / 497464934400000000000000000000 : ℚ),
  (10118938131513767267760443 / 68544000000000000000000000 : ℚ),
  (43099712168409254493789749 / 292626432000000000000000000 : ℚ),
  (45675340862337385115322223309 / 310915584000000000000000000000 : ℚ),
  (19992459998196753435324879 / 136478720000000000000000000 : ℚ),
  (630604444151570613506339 / 4318272000000000000000000 : ℚ),
  (2262503081390821327437887881 / 15545779200000000000000000000 : ℚ),
  (12369019897208988238423279 / 85299200000000000000000000 : ℚ),
  (5132422549502288147770456537 / 35533209600000000000000000000 : ℚ),
  (1118026264499721231331502227 / 7772889600000000000000000000 : ℚ),
  (879452185439864846980221553 / 6141542400000000000000000000 : ℚ),
  (4923608410995730666202483671 / 34546176000000000000000000000 : ℚ),
  (35273445102374726279360622307 / 248732467200000000000000000000 : ℚ),
  (26439759455385445905269 / 187425000000000000000000 : ℚ),
  (13957872049902517296643044197 / 99492986880000000000000000000 : ℚ),
  (177003352156752930687634213 / 1269043200000000000000000000 : ℚ),
  (473008837036647054480368851 / 3411968000000000000000000000 : ℚ),
  (107074514205261066184222049 / 777288960000000000000000000 : ℚ),
  (340372606492464447220784720167 / 2487324672000000000000000000000 : ℚ),
  (18411053913798106634512379 / 135475200000000000000000000 : ℚ),
  (33560249801723752852483115633 / 248732467200000000000000000000 : ℚ),
  (650586467217589410602449333 / 4858056000000000000000000000 : ℚ),
  (349757976021892735098690403 / 2632089600000000000000000000 : ℚ),
  (40983320225039982812965531261 / 310915584000000000000000000000 : ℚ),
  (65027421479018113360216225561 / 497464934400000000000000000000 : ℚ),
  (276349394892062181833933 / 2132480000000000000000000 : ℚ),
  (17747669414334526989682019143 / 138184704000000000000000000000 : ℚ),
  (7912761436253189176945248371 / 62183116800000000000000000000 : ℚ),
  (725676294926844966551874521 / 5757696000000000000000000000 : ℚ),
  (433041508654878736850423 / 3470040000000000000000000 : ℚ),
  (12289897369985956371722731319 / 99492986880000000000000000000 : ℚ),
  (140751385835708025715976909 / 1151539200000000000000000000 : ℚ),
  (30073181888551561457150257183 / 248732467200000000000000000000 : ℚ),
  (4646482737093820950789683687 / 38864448000000000000000000000 : ℚ),
  (40322798784137137664583149 / 341196800000000000000000000 : ℚ),
  (113463953101796737960302689 / 971611200000000000000000000 : ℚ),
  (2411087554441141739762014823 / 20901888000000000000000000000 : ℚ),
  (4098803093033607983545357 / 35985600000000000000000000 : ℚ),
  (279638237992714518251048033111 / 2487324672000000000000000000000 : ℚ),
  (6897682130225124451861349557 / 62183116800000000000000000000 : ℚ),
  (12598026342675545852881183 / 115153920000000000000000000 : ℚ),
  (4191710043885263126954199947 / 38864448000000000000000000000 : ℚ),
  (1057457823517886072867741279 / 9949298688000000000000000000 : ℚ),
  (6378682961377158254272223 / 60928000000000000000000000 : ℚ),
  (51277415102162057752031282071 / 497464934400000000000000000000 : ℚ),
  (38500451522338637436049 / 379535625000000000000000 : ℚ),
  (3064107850418503653433776379 / 30707712000000000000000000000 : ℚ),
  (6100413332760932882750228677 / 62183116800000000000000000000 : ℚ),
  (29973609285901477761409710451 / 310915584000000000000000000000 : ℚ),
  (27258180225446358012975629 / 287884800000000000000000000 : ℚ),
  (264208977823003797926211907 / 2842656768000000000000000000 : ℚ),
  (3543848728937772487017736721 / 38864448000000000000000000000 : ℚ),
  (61010142828940295144082011 / 682393600000000000000000000 : ℚ),
  (25035697493682351205997401 / 285768000000000000000000000 : ℚ),
  (1707147475629229612762480441 / 19898597376000000000000000000 : ℚ),
  (38672413114288406515021733 / 460615680000000000000000000 : ℚ),
  (5105609623588254122561249461 / 62183116800000000000000000000 : ℚ),
  (9899522654595256028471113 / 123379200000000000000000000 : ℚ),
  (2405949147967172110772481679 / 30707712000000000000000000000 : ℚ),
  (396141182309365264796985503 / 5181926400000000000000000000 : ℚ),
  (3707458018027714080466564553 / 49746493440000000000000000000 : ℚ),
  (15117138988270285809907 / 208250000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1666_k0 : checkTariffAt (1666 / 1000) tar1666 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k1 : checkTariffAt (1666 / 1000) tar1666 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k2 : checkTariffAt (1666 / 1000) tar1666 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k3 : checkTariffAt (1666 / 1000) tar1666 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k4 : checkTariffAt (1666 / 1000) tar1666 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k5 : checkTariffAt (1666 / 1000) tar1666 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k6 : checkTariffAt (1666 / 1000) tar1666 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k7 : checkTariffAt (1666 / 1000) tar1666 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k8 : checkTariffAt (1666 / 1000) tar1666 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k9 : checkTariffAt (1666 / 1000) tar1666 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k10 : checkTariffAt (1666 / 1000) tar1666 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k11 : checkTariffAt (1666 / 1000) tar1666 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k12 : checkTariffAt (1666 / 1000) tar1666 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k13 : checkTariffAt (1666 / 1000) tar1666 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k14 : checkTariffAt (1666 / 1000) tar1666 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k15 : checkTariffAt (1666 / 1000) tar1666 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k16 : checkTariffAt (1666 / 1000) tar1666 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k17 : checkTariffAt (1666 / 1000) tar1666 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k18 : checkTariffAt (1666 / 1000) tar1666 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k19 : checkTariffAt (1666 / 1000) tar1666 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k20 : checkTariffAt (1666 / 1000) tar1666 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k21 : checkTariffAt (1666 / 1000) tar1666 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k22 : checkTariffAt (1666 / 1000) tar1666 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k23 : checkTariffAt (1666 / 1000) tar1666 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k24 : checkTariffAt (1666 / 1000) tar1666 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k25 : checkTariffAt (1666 / 1000) tar1666 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k26 : checkTariffAt (1666 / 1000) tar1666 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k27 : checkTariffAt (1666 / 1000) tar1666 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k28 : checkTariffAt (1666 / 1000) tar1666 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k29 : checkTariffAt (1666 / 1000) tar1666 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k30 : checkTariffAt (1666 / 1000) tar1666 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k31 : checkTariffAt (1666 / 1000) tar1666 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k32 : checkTariffAt (1666 / 1000) tar1666 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k33 : checkTariffAt (1666 / 1000) tar1666 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k34 : checkTariffAt (1666 / 1000) tar1666 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k35 : checkTariffAt (1666 / 1000) tar1666 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k36 : checkTariffAt (1666 / 1000) tar1666 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k37 : checkTariffAt (1666 / 1000) tar1666 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k38 : checkTariffAt (1666 / 1000) tar1666 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k39 : checkTariffAt (1666 / 1000) tar1666 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k40 : checkTariffAt (1666 / 1000) tar1666 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k41 : checkTariffAt (1666 / 1000) tar1666 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k42 : checkTariffAt (1666 / 1000) tar1666 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k43 : checkTariffAt (1666 / 1000) tar1666 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k44 : checkTariffAt (1666 / 1000) tar1666 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k45 : checkTariffAt (1666 / 1000) tar1666 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k46 : checkTariffAt (1666 / 1000) tar1666 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k47 : checkTariffAt (1666 / 1000) tar1666 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k48 : checkTariffAt (1666 / 1000) tar1666 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k49 : checkTariffAt (1666 / 1000) tar1666 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k50 : checkTariffAt (1666 / 1000) tar1666 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k51 : checkTariffAt (1666 / 1000) tar1666 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k52 : checkTariffAt (1666 / 1000) tar1666 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k53 : checkTariffAt (1666 / 1000) tar1666 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k54 : checkTariffAt (1666 / 1000) tar1666 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k55 : checkTariffAt (1666 / 1000) tar1666 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k56 : checkTariffAt (1666 / 1000) tar1666 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k57 : checkTariffAt (1666 / 1000) tar1666 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k58 : checkTariffAt (1666 / 1000) tar1666 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k59 : checkTariffAt (1666 / 1000) tar1666 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k60 : checkTariffAt (1666 / 1000) tar1666 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k61 : checkTariffAt (1666 / 1000) tar1666 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k62 : checkTariffAt (1666 / 1000) tar1666 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k63 : checkTariffAt (1666 / 1000) tar1666 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k64 : checkTariffAt (1666 / 1000) tar1666 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k65 : checkTariffAt (1666 / 1000) tar1666 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k66 : checkTariffAt (1666 / 1000) tar1666 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k67 : checkTariffAt (1666 / 1000) tar1666 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k68 : checkTariffAt (1666 / 1000) tar1666 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k69 : checkTariffAt (1666 / 1000) tar1666 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k70 : checkTariffAt (1666 / 1000) tar1666 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k71 : checkTariffAt (1666 / 1000) tar1666 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k72 : checkTariffAt (1666 / 1000) tar1666 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k73 : checkTariffAt (1666 / 1000) tar1666 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k74 : checkTariffAt (1666 / 1000) tar1666 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k75 : checkTariffAt (1666 / 1000) tar1666 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k76 : checkTariffAt (1666 / 1000) tar1666 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k77 : checkTariffAt (1666 / 1000) tar1666 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k78 : checkTariffAt (1666 / 1000) tar1666 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k79 : checkTariffAt (1666 / 1000) tar1666 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k80 : checkTariffAt (1666 / 1000) tar1666 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k81 : checkTariffAt (1666 / 1000) tar1666 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k82 : checkTariffAt (1666 / 1000) tar1666 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k83 : checkTariffAt (1666 / 1000) tar1666 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k84 : checkTariffAt (1666 / 1000) tar1666 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k85 : checkTariffAt (1666 / 1000) tar1666 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k86 : checkTariffAt (1666 / 1000) tar1666 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k87 : checkTariffAt (1666 / 1000) tar1666 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k88 : checkTariffAt (1666 / 1000) tar1666 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k89 : checkTariffAt (1666 / 1000) tar1666 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k90 : checkTariffAt (1666 / 1000) tar1666 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k91 : checkTariffAt (1666 / 1000) tar1666 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k92 : checkTariffAt (1666 / 1000) tar1666 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k93 : checkTariffAt (1666 / 1000) tar1666 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k94 : checkTariffAt (1666 / 1000) tar1666 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k95 : checkTariffAt (1666 / 1000) tar1666 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k96 : checkTariffAt (1666 / 1000) tar1666 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k97 : checkTariffAt (1666 / 1000) tar1666 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k98 : checkTariffAt (1666 / 1000) tar1666 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k99 : checkTariffAt (1666 / 1000) tar1666 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k100 : checkTariffAt (1666 / 1000) tar1666 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k101 : checkTariffAt (1666 / 1000) tar1666 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k102 : checkTariffAt (1666 / 1000) tar1666 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k103 : checkTariffAt (1666 / 1000) tar1666 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k104 : checkTariffAt (1666 / 1000) tar1666 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k105 : checkTariffAt (1666 / 1000) tar1666 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k106 : checkTariffAt (1666 / 1000) tar1666 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k107 : checkTariffAt (1666 / 1000) tar1666 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k108 : checkTariffAt (1666 / 1000) tar1666 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k109 : checkTariffAt (1666 / 1000) tar1666 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k110 : checkTariffAt (1666 / 1000) tar1666 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k111 : checkTariffAt (1666 / 1000) tar1666 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k112 : checkTariffAt (1666 / 1000) tar1666 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k113 : checkTariffAt (1666 / 1000) tar1666 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k114 : checkTariffAt (1666 / 1000) tar1666 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k115 : checkTariffAt (1666 / 1000) tar1666 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k116 : checkTariffAt (1666 / 1000) tar1666 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k117 : checkTariffAt (1666 / 1000) tar1666 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k118 : checkTariffAt (1666 / 1000) tar1666 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k119 : checkTariffAt (1666 / 1000) tar1666 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k120 : checkTariffAt (1666 / 1000) tar1666 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k121 : checkTariffAt (1666 / 1000) tar1666 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k122 : checkTariffAt (1666 / 1000) tar1666 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k123 : checkTariffAt (1666 / 1000) tar1666 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k124 : checkTariffAt (1666 / 1000) tar1666 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k125 : checkTariffAt (1666 / 1000) tar1666 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k126 : checkTariffAt (1666 / 1000) tar1666 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k127 : checkTariffAt (1666 / 1000) tar1666 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k128 : checkTariffAt (1666 / 1000) tar1666 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k129 : checkTariffAt (1666 / 1000) tar1666 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k130 : checkTariffAt (1666 / 1000) tar1666 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k131 : checkTariffAt (1666 / 1000) tar1666 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k132 : checkTariffAt (1666 / 1000) tar1666 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k133 : checkTariffAt (1666 / 1000) tar1666 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k134 : checkTariffAt (1666 / 1000) tar1666 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k135 : checkTariffAt (1666 / 1000) tar1666 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k136 : checkTariffAt (1666 / 1000) tar1666 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k137 : checkTariffAt (1666 / 1000) tar1666 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k138 : checkTariffAt (1666 / 1000) tar1666 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k139 : checkTariffAt (1666 / 1000) tar1666 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k140 : checkTariffAt (1666 / 1000) tar1666 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k141 : checkTariffAt (1666 / 1000) tar1666 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k142 : checkTariffAt (1666 / 1000) tar1666 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k143 : checkTariffAt (1666 / 1000) tar1666 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1666_k144 : checkTariffAt (1666 / 1000) tar1666 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1666_ok : checkTariffs (1666 / 1000) tar1666 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1666_k0
    tar1666_k1)
    tar1666_k2)
    tar1666_k3)
    tar1666_k4)
    tar1666_k5)
    tar1666_k6)
    tar1666_k7)
    tar1666_k8)
    tar1666_k9)
    tar1666_k10)
    tar1666_k11)
    tar1666_k12)
    tar1666_k13)
    tar1666_k14)
    tar1666_k15)
    tar1666_k16)
    tar1666_k17)
    tar1666_k18)
    tar1666_k19)
    tar1666_k20)
    tar1666_k21)
    tar1666_k22)
    tar1666_k23)
    tar1666_k24)
    tar1666_k25)
    tar1666_k26)
    tar1666_k27)
    tar1666_k28)
    tar1666_k29)
    tar1666_k30)
    tar1666_k31)
    tar1666_k32)
    tar1666_k33)
    tar1666_k34)
    tar1666_k35)
    tar1666_k36)
    tar1666_k37)
    tar1666_k38)
    tar1666_k39)
    tar1666_k40)
    tar1666_k41)
    tar1666_k42)
    tar1666_k43)
    tar1666_k44)
    tar1666_k45)
    tar1666_k46)
    tar1666_k47)
    tar1666_k48)
    tar1666_k49)
    tar1666_k50)
    tar1666_k51)
    tar1666_k52)
    tar1666_k53)
    tar1666_k54)
    tar1666_k55)
    tar1666_k56)
    tar1666_k57)
    tar1666_k58)
    tar1666_k59)
    tar1666_k60)
    tar1666_k61)
    tar1666_k62)
    tar1666_k63)
    tar1666_k64)
    tar1666_k65)
    tar1666_k66)
    tar1666_k67)
    tar1666_k68)
    tar1666_k69)
    tar1666_k70)
    tar1666_k71)
    tar1666_k72)
    tar1666_k73)
    tar1666_k74)
    tar1666_k75)
    tar1666_k76)
    tar1666_k77)
    tar1666_k78)
    tar1666_k79)
    tar1666_k80)
    tar1666_k81)
    tar1666_k82)
    tar1666_k83)
    tar1666_k84)
    tar1666_k85)
    tar1666_k86)
    tar1666_k87)
    tar1666_k88)
    tar1666_k89)
    tar1666_k90)
    tar1666_k91)
    tar1666_k92)
    tar1666_k93)
    tar1666_k94)
    tar1666_k95)
    tar1666_k96)
    tar1666_k97)
    tar1666_k98)
    tar1666_k99)
    tar1666_k100)
    tar1666_k101)
    tar1666_k102)
    tar1666_k103)
    tar1666_k104)
    tar1666_k105)
    tar1666_k106)
    tar1666_k107)
    tar1666_k108)
    tar1666_k109)
    tar1666_k110)
    tar1666_k111)
    tar1666_k112)
    tar1666_k113)
    tar1666_k114)
    tar1666_k115)
    tar1666_k116)
    tar1666_k117)
    tar1666_k118)
    tar1666_k119)
    tar1666_k120)
    tar1666_k121)
    tar1666_k122)
    tar1666_k123)
    tar1666_k124)
    tar1666_k125)
    tar1666_k126)
    tar1666_k127)
    tar1666_k128)
    tar1666_k129)
    tar1666_k130)
    tar1666_k131)
    tar1666_k132)
    tar1666_k133)
    tar1666_k134)
    tar1666_k135)
    tar1666_k136)
    tar1666_k137)
    tar1666_k138)
    tar1666_k139)
    tar1666_k140)
    tar1666_k141)
    tar1666_k142)
    tar1666_k143)
    tar1666_k144)

end Selector
