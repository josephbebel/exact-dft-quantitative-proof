-- Tariff table `tar1695`: the values `tariff (κ/144) (1695/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1695_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1695/1000`. -/
def tar1695 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (1372331278537152981496290331 / 337416192000000000000000000000 : ℚ),
  (681131603987855177262761 / 84354048000000000000000000 : ℚ),
  (15024404876605934053596593 / 1249689600000000000000000000 : ℚ),
  (83883226345259078996701519 / 5272128000000000000000000000 : ℚ),
  (666034702753119753968707361 / 33741619200000000000000000000 : ℚ),
  (12240837404373023516356561 / 520704000000000000000000000 : ℚ),
  (1836737520581837153297431967 / 67483238400000000000000000000 : ℚ),
  (1017113163000175884155669 / 32950800000000000000000000 : ℚ),
  (11961662178560815234029977 / 347136000000000000000000000 : ℚ),
  (160227501924152592194668493 / 4217702400000000000000000000 : ℚ),
  (2331609483105343820963285893 / 56236032000000000000000000000 : ℚ),
  (350489189250954717584321 / 7810560000000000000000000 : ℚ),
  (325453160394009297533757737 / 6748323840000000000000000000 : ℚ),
  (2173033022886362974509612529 / 42177024000000000000000000000 : ℚ),
  (136859156448506946344511529 / 2499379200000000000000000000 : ℚ),
  (954485399113797648891617 / 16475400000000000000000000 : ℚ),
  (1029996417725233497873414623 / 16870809600000000000000000000 : ℚ),
  (22255380993938628294841 / 347136000000000000000000 : ℚ),
  (3774135230848376212349087453 / 56236032000000000000000000000 : ℚ),
  (14773574025439183371104653 / 210885120000000000000000000 : ℚ),
  (182303709584999619370342117 / 2499379200000000000000000000 : ℚ),
  (106519625481669417737345351 / 1405900800000000000000000000 : ℚ),
  (70663734460919228807468801 / 899776512000000000000000000 : ℚ),
  (1983046010970037944953311 / 24408000000000000000000000 : ℚ),
  (94363172171995517719499857 / 1124720640000000000000000000 : ℚ),
  (729623303004967881475022647 / 8435404800000000000000000000 : ℚ),
  (4120937258714870933790173 / 46284800000000000000000000 : ℚ),
  (96497245347832015340468059 / 1054425600000000000000000000 : ℚ),
  (7924364341888413494278315921 / 84354048000000000000000000000 : ℚ),
  (6017910908573606868435203 / 62484480000000000000000000 : ℚ),
  (415962187239842954475470683 / 4217702400000000000000000000 : ℚ),
  (415506586149852749245387 / 4118850000000000000000000 : ℚ),
  (2683701280868274799338593 / 26035200000000000000000000 : ℚ),
  (92459531829427083747353291 / 878688000000000000000000000 : ℚ),
  (2413963630877685108169819171 / 22494412800000000000000000000 : ℚ),
  (2372417267914888372647119 / 21696000000000000000000000 : ℚ),
  (12521226949779478971843997 / 112472064000000000000000000 : ℚ),
  (3538248409767353810707549 / 31242240000000000000000000 : ℚ),
  (47955712360087611799519597 / 416563200000000000000000000 : ℚ),
  (3853213180825704908957983 / 32950800000000000000000000 : ℚ),
  (40051502064255904583985945713 / 337416192000000000000000000000 : ℚ),
  (278655812119058596545239 / 2314240000000000000000000 : ℚ),
  (8237308767846889258071652493 / 67483238400000000000000000000 : ℚ),
  (325993577227590187742834119 / 2636064000000000000000000000 : ℚ),
  (34773677132616260628557501 / 277708800000000000000000000 : ℚ),
  (1336098847280784663555731977 / 10544256000000000000000000000 : ℚ),
  (960949231731762340229517541 / 7498137600000000000000000000 : ℚ),
  (79052332078413553927331 / 610200000000000000000000 : ℚ),
  (4416545384723630754380977087 / 33741619200000000000000000000 : ℚ),
  (74334750278148868382030017 / 562360320000000000000000000 : ℚ),
  (555791034043133315088514991 / 4165632000000000000000000000 : ℚ),
  (141938228904981578552195713 / 1054425600000000000000000000 : ℚ),
  (366435508901043737548898057 / 2699329536000000000000000000 : ℚ),
  (7916975499967749004252719 / 57856000000000000000000000 : ℚ),
  (1163060832228643559512878773 / 8435404800000000000000000000 : ℚ),
  (91516501726920977655214537 / 659016000000000000000000000 : ℚ),
  (349436761740654230521392857 / 2499379200000000000000000000 : ℚ),
  (1186877280476501281592435851 / 8435404800000000000000000000 : ℚ),
  (3979995934871222291003468153 / 28118016000000000000000000000 : ℚ),
  (1852957603428150369974377 / 13017600000000000000000000 : ℚ),
  (9656268016219707589700093203 / 67483238400000000000000000000 : ℚ),
  (3234540565495855219616077 / 22494412800000000000000000 : ℚ),
  (1604579012289269123008297 / 11108352000000000000000000 : ℚ),
  (2987329056047377611086567 / 20594250000000000000000000 : ℚ),
  (4913416675026756386849694901 / 33741619200000000000000000000 : ℚ),
  (228280156586901639311602811 / 1562112000000000000000000000 : ℚ),
  (4946756510782904244607415761 / 33741619200000000000000000000 : ℚ),
  (5167858958729913017297507 / 35147520000000000000000000 : ℚ),
  (368446538036726193016499291 / 2499379200000000000000000000 : ℚ),
  (1246355045375624473053226829 / 8435404800000000000000000000 : ℚ),
  (308353895132871393037445911 / 2082816000000000000000000000 : ℚ),
  (80436275575490550071659 / 542400000000000000000000 : ℚ),
  (1252693309480188569190726203 / 8435404800000000000000000000 : ℚ),
  (627040780452738767947854367 / 4217702400000000000000000000 : ℚ),
  (37188532009222149944581739 / 249937920000000000000000000 : ℚ),
  (156973843499412536474310979 / 1054425600000000000000000000 : ℚ),
  (669929709565836378086738801 / 4498882560000000000000000000 : ℚ),
  (2584565029785420133663463 / 17356800000000000000000000 : ℚ),
  (16743136420203097628972104057 / 112472064000000000000000000000 : ℚ),
  (22696603402008194790443 / 152550000000000000000000 : ℚ),
  (68806055321327830926786173 / 462848000000000000000000000 : ℚ),
  (139179496825139922524251321 / 937267200000000000000000000 : ℚ),
  (10007280305094116917683717151 / 67483238400000000000000000000 : ℚ),
  (1606066590700707954526957 / 10848000000000000000000000 : ℚ),
  (1994433323799108842347062749 / 13496647680000000000000000000 : ℚ),
  (194350579584998442966396467 / 1318032000000000000000000000 : ℚ),
  (73531814062790466758870489 / 499875840000000000000000000 : ℚ),
  (3867316014595572660274211 / 26360640000000000000000000 : ℚ),
  (2742049637971713568084790947 / 18745344000000000000000000000 : ℚ),
  (316357083804278708812667 / 2169600000000000000000000 : ℚ),
  (5447851031787541257986966753 / 37490688000000000000000000000 : ℚ),
  (8480806261536536420426417 / 58579200000000000000000000 : ℚ),
  (450521682862523052495881 / 3124224000000000000000000 : ℚ),
  (1009405959075692826352870453 / 7029504000000000000000000000 : ℚ),
  (128626694857183690910003213 / 899776512000000000000000000 : ℚ),
  (2411619532641544201439 / 16950000000000000000000 : ℚ),
  (9553546911914691316082695607 / 67483238400000000000000000000 : ℚ),
  (1187930020629399317619321863 / 8435404800000000000000000000 : ℚ),
  (194467411214901922995598597 / 1388544000000000000000000000 : ℚ),
  (362523209128939394257393 / 2603520000000000000000000 : ℚ),
  (5837451827717227164452356387 / 42177024000000000000000000000 : ℚ),
  (31828212445101111140181 / 231424000000000000000000 : ℚ),
  (3073393181297161646568503263 / 22494412800000000000000000000 : ℚ),
  (89425466322947710925014873 / 659016000000000000000000000 : ℚ),
  (336744361624095750299339429 / 2499379200000000000000000000 : ℚ),
  (282031122488282134334992477 / 2108851200000000000000000000 : ℚ),
  (2985296166893379584395875191 / 22494412800000000000000000000 : ℚ),
  (190432135827299306457271 / 1446400000000000000000000 : ℚ),
  (7343134803800753312642213209 / 56236032000000000000000000000 : ℚ),
  (1092099337610388556053539851 / 8435404800000000000000000000 : ℚ),
  (89093894690665059467165519 / 694272000000000000000000000 : ℚ),
  (419003091243906747401621 / 3295080000000000000000000 : ℚ),
  (7522646740486586886361667 / 59719680000000000000000000 : ℚ),
  (194865159583315041114978101 / 1562112000000000000000000000 : ℚ),
  (260436289631296647130873321 / 2108851200000000000000000000 : ℚ),
  (42958206181043724353272969 / 351475200000000000000000000 : ℚ),
  (33581248619752481136583933 / 277708800000000000000000000 : ℚ),
  (1008848779009092048497259691 / 8435404800000000000000000000 : ℚ),
  (1329940238826795116005385023 / 11247206400000000000000000000 : ℚ),
  (28525833053277420711653 / 244080000000000000000000 : ℚ),
  (38961790579496567196135255427 / 337416192000000000000000000000 : ℚ),
  (13361586694160965790318249 / 117158400000000000000000000 : ℚ),
  (281429437461946589693849023 / 2499379200000000000000000000 : ℚ),
  (585886380972790254214344673 / 5272128000000000000000000000 : ℚ),
  (147971027347173385703532511 / 1349664768000000000000000000 : ℚ),
  (9383020347490217082932689 / 86784000000000000000000000 : ℚ),
  (95899014385846014751375367 / 899776512000000000000000000 : ℚ),
  (86512991625296563261507 / 823770000000000000000000 : ℚ),
  (86177970872992856766493003 / 833126400000000000000000000 : ℚ),
  (859033063550390130349064179 / 8435404800000000000000000000 : ℚ),
  (33813575502623927877621078599 / 337416192000000000000000000000 : ℚ),
  (384941639675979652794163 / 3905280000000000000000000 : ℚ),
  (204359931746024268647542507 / 2108851200000000000000000000 : ℚ),
  (803239730750263314388712917 / 8435404800000000000000000000 : ℚ),
  (8657085612894192130762647 / 92569600000000000000000000 : ℚ),
  (17924867444798336483573 / 195264000000000000000000 : ℚ),
  (202579924654127247737279377 / 2249441280000000000000000000 : ℚ),
  (689667767525913394985957 / 7810560000000000000000000 : ℚ),
  (29194264179178225136872751939 / 337416192000000000000000000000 : ℚ),
  (9926720359418135650719739 / 117158400000000000000000000 : ℚ),
  (1036216088975652697197263141 / 12496896000000000000000000000 : ℚ),
  (684025458945096489556457593 / 8435404800000000000000000000 : ℚ),
  (356514943612931710633550957 / 4498882560000000000000000000 : ℚ),
  (26233317355179538287419 / 339000000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1695_k0 : checkTariffAt (1695 / 1000) tar1695 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k1 : checkTariffAt (1695 / 1000) tar1695 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k2 : checkTariffAt (1695 / 1000) tar1695 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k3 : checkTariffAt (1695 / 1000) tar1695 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k4 : checkTariffAt (1695 / 1000) tar1695 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k5 : checkTariffAt (1695 / 1000) tar1695 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k6 : checkTariffAt (1695 / 1000) tar1695 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k7 : checkTariffAt (1695 / 1000) tar1695 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k8 : checkTariffAt (1695 / 1000) tar1695 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k9 : checkTariffAt (1695 / 1000) tar1695 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k10 : checkTariffAt (1695 / 1000) tar1695 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k11 : checkTariffAt (1695 / 1000) tar1695 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k12 : checkTariffAt (1695 / 1000) tar1695 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k13 : checkTariffAt (1695 / 1000) tar1695 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k14 : checkTariffAt (1695 / 1000) tar1695 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k15 : checkTariffAt (1695 / 1000) tar1695 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k16 : checkTariffAt (1695 / 1000) tar1695 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k17 : checkTariffAt (1695 / 1000) tar1695 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k18 : checkTariffAt (1695 / 1000) tar1695 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k19 : checkTariffAt (1695 / 1000) tar1695 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k20 : checkTariffAt (1695 / 1000) tar1695 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k21 : checkTariffAt (1695 / 1000) tar1695 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k22 : checkTariffAt (1695 / 1000) tar1695 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k23 : checkTariffAt (1695 / 1000) tar1695 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k24 : checkTariffAt (1695 / 1000) tar1695 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k25 : checkTariffAt (1695 / 1000) tar1695 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k26 : checkTariffAt (1695 / 1000) tar1695 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k27 : checkTariffAt (1695 / 1000) tar1695 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k28 : checkTariffAt (1695 / 1000) tar1695 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k29 : checkTariffAt (1695 / 1000) tar1695 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k30 : checkTariffAt (1695 / 1000) tar1695 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k31 : checkTariffAt (1695 / 1000) tar1695 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k32 : checkTariffAt (1695 / 1000) tar1695 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k33 : checkTariffAt (1695 / 1000) tar1695 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k34 : checkTariffAt (1695 / 1000) tar1695 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k35 : checkTariffAt (1695 / 1000) tar1695 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k36 : checkTariffAt (1695 / 1000) tar1695 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k37 : checkTariffAt (1695 / 1000) tar1695 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k38 : checkTariffAt (1695 / 1000) tar1695 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k39 : checkTariffAt (1695 / 1000) tar1695 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k40 : checkTariffAt (1695 / 1000) tar1695 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k41 : checkTariffAt (1695 / 1000) tar1695 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k42 : checkTariffAt (1695 / 1000) tar1695 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k43 : checkTariffAt (1695 / 1000) tar1695 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k44 : checkTariffAt (1695 / 1000) tar1695 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k45 : checkTariffAt (1695 / 1000) tar1695 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k46 : checkTariffAt (1695 / 1000) tar1695 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k47 : checkTariffAt (1695 / 1000) tar1695 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k48 : checkTariffAt (1695 / 1000) tar1695 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k49 : checkTariffAt (1695 / 1000) tar1695 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k50 : checkTariffAt (1695 / 1000) tar1695 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k51 : checkTariffAt (1695 / 1000) tar1695 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k52 : checkTariffAt (1695 / 1000) tar1695 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k53 : checkTariffAt (1695 / 1000) tar1695 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k54 : checkTariffAt (1695 / 1000) tar1695 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k55 : checkTariffAt (1695 / 1000) tar1695 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k56 : checkTariffAt (1695 / 1000) tar1695 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k57 : checkTariffAt (1695 / 1000) tar1695 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k58 : checkTariffAt (1695 / 1000) tar1695 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k59 : checkTariffAt (1695 / 1000) tar1695 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k60 : checkTariffAt (1695 / 1000) tar1695 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k61 : checkTariffAt (1695 / 1000) tar1695 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k62 : checkTariffAt (1695 / 1000) tar1695 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k63 : checkTariffAt (1695 / 1000) tar1695 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k64 : checkTariffAt (1695 / 1000) tar1695 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k65 : checkTariffAt (1695 / 1000) tar1695 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k66 : checkTariffAt (1695 / 1000) tar1695 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k67 : checkTariffAt (1695 / 1000) tar1695 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k68 : checkTariffAt (1695 / 1000) tar1695 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k69 : checkTariffAt (1695 / 1000) tar1695 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k70 : checkTariffAt (1695 / 1000) tar1695 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k71 : checkTariffAt (1695 / 1000) tar1695 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k72 : checkTariffAt (1695 / 1000) tar1695 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k73 : checkTariffAt (1695 / 1000) tar1695 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k74 : checkTariffAt (1695 / 1000) tar1695 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k75 : checkTariffAt (1695 / 1000) tar1695 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k76 : checkTariffAt (1695 / 1000) tar1695 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k77 : checkTariffAt (1695 / 1000) tar1695 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k78 : checkTariffAt (1695 / 1000) tar1695 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k79 : checkTariffAt (1695 / 1000) tar1695 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k80 : checkTariffAt (1695 / 1000) tar1695 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k81 : checkTariffAt (1695 / 1000) tar1695 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k82 : checkTariffAt (1695 / 1000) tar1695 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k83 : checkTariffAt (1695 / 1000) tar1695 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k84 : checkTariffAt (1695 / 1000) tar1695 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k85 : checkTariffAt (1695 / 1000) tar1695 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k86 : checkTariffAt (1695 / 1000) tar1695 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k87 : checkTariffAt (1695 / 1000) tar1695 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k88 : checkTariffAt (1695 / 1000) tar1695 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k89 : checkTariffAt (1695 / 1000) tar1695 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k90 : checkTariffAt (1695 / 1000) tar1695 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k91 : checkTariffAt (1695 / 1000) tar1695 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k92 : checkTariffAt (1695 / 1000) tar1695 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k93 : checkTariffAt (1695 / 1000) tar1695 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k94 : checkTariffAt (1695 / 1000) tar1695 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k95 : checkTariffAt (1695 / 1000) tar1695 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k96 : checkTariffAt (1695 / 1000) tar1695 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k97 : checkTariffAt (1695 / 1000) tar1695 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k98 : checkTariffAt (1695 / 1000) tar1695 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k99 : checkTariffAt (1695 / 1000) tar1695 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k100 : checkTariffAt (1695 / 1000) tar1695 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k101 : checkTariffAt (1695 / 1000) tar1695 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k102 : checkTariffAt (1695 / 1000) tar1695 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k103 : checkTariffAt (1695 / 1000) tar1695 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k104 : checkTariffAt (1695 / 1000) tar1695 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k105 : checkTariffAt (1695 / 1000) tar1695 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k106 : checkTariffAt (1695 / 1000) tar1695 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k107 : checkTariffAt (1695 / 1000) tar1695 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k108 : checkTariffAt (1695 / 1000) tar1695 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k109 : checkTariffAt (1695 / 1000) tar1695 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k110 : checkTariffAt (1695 / 1000) tar1695 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k111 : checkTariffAt (1695 / 1000) tar1695 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k112 : checkTariffAt (1695 / 1000) tar1695 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k113 : checkTariffAt (1695 / 1000) tar1695 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k114 : checkTariffAt (1695 / 1000) tar1695 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k115 : checkTariffAt (1695 / 1000) tar1695 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k116 : checkTariffAt (1695 / 1000) tar1695 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k117 : checkTariffAt (1695 / 1000) tar1695 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k118 : checkTariffAt (1695 / 1000) tar1695 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k119 : checkTariffAt (1695 / 1000) tar1695 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k120 : checkTariffAt (1695 / 1000) tar1695 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k121 : checkTariffAt (1695 / 1000) tar1695 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k122 : checkTariffAt (1695 / 1000) tar1695 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k123 : checkTariffAt (1695 / 1000) tar1695 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k124 : checkTariffAt (1695 / 1000) tar1695 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k125 : checkTariffAt (1695 / 1000) tar1695 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k126 : checkTariffAt (1695 / 1000) tar1695 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k127 : checkTariffAt (1695 / 1000) tar1695 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k128 : checkTariffAt (1695 / 1000) tar1695 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k129 : checkTariffAt (1695 / 1000) tar1695 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k130 : checkTariffAt (1695 / 1000) tar1695 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k131 : checkTariffAt (1695 / 1000) tar1695 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k132 : checkTariffAt (1695 / 1000) tar1695 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k133 : checkTariffAt (1695 / 1000) tar1695 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k134 : checkTariffAt (1695 / 1000) tar1695 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k135 : checkTariffAt (1695 / 1000) tar1695 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k136 : checkTariffAt (1695 / 1000) tar1695 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k137 : checkTariffAt (1695 / 1000) tar1695 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k138 : checkTariffAt (1695 / 1000) tar1695 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k139 : checkTariffAt (1695 / 1000) tar1695 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k140 : checkTariffAt (1695 / 1000) tar1695 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k141 : checkTariffAt (1695 / 1000) tar1695 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k142 : checkTariffAt (1695 / 1000) tar1695 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k143 : checkTariffAt (1695 / 1000) tar1695 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1695_k144 : checkTariffAt (1695 / 1000) tar1695 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1695_ok : checkTariffs (1695 / 1000) tar1695 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1695_k0
    tar1695_k1)
    tar1695_k2)
    tar1695_k3)
    tar1695_k4)
    tar1695_k5)
    tar1695_k6)
    tar1695_k7)
    tar1695_k8)
    tar1695_k9)
    tar1695_k10)
    tar1695_k11)
    tar1695_k12)
    tar1695_k13)
    tar1695_k14)
    tar1695_k15)
    tar1695_k16)
    tar1695_k17)
    tar1695_k18)
    tar1695_k19)
    tar1695_k20)
    tar1695_k21)
    tar1695_k22)
    tar1695_k23)
    tar1695_k24)
    tar1695_k25)
    tar1695_k26)
    tar1695_k27)
    tar1695_k28)
    tar1695_k29)
    tar1695_k30)
    tar1695_k31)
    tar1695_k32)
    tar1695_k33)
    tar1695_k34)
    tar1695_k35)
    tar1695_k36)
    tar1695_k37)
    tar1695_k38)
    tar1695_k39)
    tar1695_k40)
    tar1695_k41)
    tar1695_k42)
    tar1695_k43)
    tar1695_k44)
    tar1695_k45)
    tar1695_k46)
    tar1695_k47)
    tar1695_k48)
    tar1695_k49)
    tar1695_k50)
    tar1695_k51)
    tar1695_k52)
    tar1695_k53)
    tar1695_k54)
    tar1695_k55)
    tar1695_k56)
    tar1695_k57)
    tar1695_k58)
    tar1695_k59)
    tar1695_k60)
    tar1695_k61)
    tar1695_k62)
    tar1695_k63)
    tar1695_k64)
    tar1695_k65)
    tar1695_k66)
    tar1695_k67)
    tar1695_k68)
    tar1695_k69)
    tar1695_k70)
    tar1695_k71)
    tar1695_k72)
    tar1695_k73)
    tar1695_k74)
    tar1695_k75)
    tar1695_k76)
    tar1695_k77)
    tar1695_k78)
    tar1695_k79)
    tar1695_k80)
    tar1695_k81)
    tar1695_k82)
    tar1695_k83)
    tar1695_k84)
    tar1695_k85)
    tar1695_k86)
    tar1695_k87)
    tar1695_k88)
    tar1695_k89)
    tar1695_k90)
    tar1695_k91)
    tar1695_k92)
    tar1695_k93)
    tar1695_k94)
    tar1695_k95)
    tar1695_k96)
    tar1695_k97)
    tar1695_k98)
    tar1695_k99)
    tar1695_k100)
    tar1695_k101)
    tar1695_k102)
    tar1695_k103)
    tar1695_k104)
    tar1695_k105)
    tar1695_k106)
    tar1695_k107)
    tar1695_k108)
    tar1695_k109)
    tar1695_k110)
    tar1695_k111)
    tar1695_k112)
    tar1695_k113)
    tar1695_k114)
    tar1695_k115)
    tar1695_k116)
    tar1695_k117)
    tar1695_k118)
    tar1695_k119)
    tar1695_k120)
    tar1695_k121)
    tar1695_k122)
    tar1695_k123)
    tar1695_k124)
    tar1695_k125)
    tar1695_k126)
    tar1695_k127)
    tar1695_k128)
    tar1695_k129)
    tar1695_k130)
    tar1695_k131)
    tar1695_k132)
    tar1695_k133)
    tar1695_k134)
    tar1695_k135)
    tar1695_k136)
    tar1695_k137)
    tar1695_k138)
    tar1695_k139)
    tar1695_k140)
    tar1695_k141)
    tar1695_k142)
    tar1695_k143)
    tar1695_k144)

end Selector
