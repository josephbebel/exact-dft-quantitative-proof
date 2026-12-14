-- Tariff table `tar1660`: the values `tariff (κ/144) (1660/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1660_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1660/1000`. -/
def tar1660 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (1029089243172524766503992687 / 247836672000000000000000000000 : ℚ),
  (1021379005827342947145197 / 123918336000000000000000000 : ℚ),
  (11262997857703375056719351 / 917913600000000000000000000 : ℚ),
  (20957545129640006164290043 / 1290816000000000000000000000 : ℚ),
  (499128300676400755445231969 / 24783667200000000000000000000 : ℚ),
  (3439422327609028775108473 / 143424000000000000000000000 : ℚ),
  (687997639110246265857605447 / 24783667200000000000000000000 : ℚ),
  (11903778524349124152701 / 378168750000000000000000 : ℚ),
  (11944017836887037032290821 / 339968000000000000000000000 : ℚ),
  (79981500651893240678081651 / 2065305600000000000000000000 : ℚ),
  (5236526557759763382714516991 / 123918336000000000000000000000 : ℚ),
  (262338651373263537947267 / 5736960000000000000000000 : ℚ),
  (12177733591681636236236401 / 247836672000000000000000000 : ℚ),
  (406474697529797877778028587 / 7744896000000000000000000000 : ℚ),
  (34126981653548249775436633 / 611942400000000000000000000 : ℚ),
  (86068959656805294019 / 1458984375000000000000 : ℚ),
  (513478802891934696044929987 / 8261222400000000000000000000 : ℚ),
  (554634035951457680320147 / 8499200000000000000000000 : ℚ),
  (3385360729022368854021557609 / 49567334400000000000000000000 : ℚ),
  (27602229618328403433703447 / 387244800000000000000000000 : ℚ),
  (75675052349584233126349541 / 1019904000000000000000000000 : ℚ),
  (17683034375462674905734467 / 229478400000000000000000000 : ℚ),
  (1319425881256815338968784719 / 16522444800000000000000000000 : ℚ),
  (740386859644514787731861 / 8964000000000000000000000 : ℚ),
  (23482452082145458189280123 / 275374080000000000000000000 : ℚ),
  (680731552373460548103755477 / 7744896000000000000000000000 : ℚ),
  (6150308533286344140429569 / 67993600000000000000000000 : ℚ),
  (4799511191260616818114873 / 51632640000000000000000000 : ℚ),
  (23642800813553770883759277949 / 247836672000000000000000000000 : ℚ),
  (1869858903994753887031313 / 19123200000000000000000000 : ℚ),
  (2067451887985997553066637939 / 20653056000000000000000000000 : ℚ),
  (25808729497542591882557 / 252112500000000000000000 : ℚ),
  (95993349074056057819616881 / 917913600000000000000000000 : ℚ),
  (661276429099525182695188127 / 6195916800000000000000000000 : ℚ),
  (359595144829413232721715869 / 3304488960000000000000000000 : ℚ),
  (588863288175585372565981 / 5312000000000000000000000 : ℚ),
  (1118569322030615996650490119 / 9913466880000000000000000000 : ℚ),
  (35550483182843193635258023 / 309795840000000000000000000 : ℚ),
  (535232144057425447636780027 / 4589568000000000000000000000 : ℚ),
  (2866284365995740373189403 / 24202800000000000000000000 : ℚ),
  (330945638892826918185269611 / 2753740800000000000000000000 : ℚ),
  (776894971819919886543679 / 6374400000000000000000000 : ℚ),
  (680278538147127817995924511 / 5507481600000000000000000000 : ℚ),
  (121116239268771665370886939 / 968112000000000000000000000 : ℚ),
  (8610541431118850706188743 / 67993600000000000000000000 : ℚ),
  (3968951521001099766001165873 / 30979584000000000000000000000 : ℚ),
  (79270132330163252152713989 / 611942400000000000000000000 : ℚ),
  (29336551806666482435057 / 224100000000000000000000 : ℚ),
  (32770122252086076048432798397 / 247836672000000000000000000000 : ℚ),
  (82708040255017792115966743 / 619591680000000000000000000 : ℚ),
  (618208257354840211275349361 / 4589568000000000000000000000 : ℚ),
  (21043936048885253687091991 / 154897920000000000000000000 : ℚ),
  (452592780282654430407721043 / 3304488960000000000000000000 : ℚ),
  (586519487407180081937347 / 4249600000000000000000000 : ℚ),
  (1378178427292577268119307637 / 9913466880000000000000000000 : ℚ),
  (542038766279332847224723 / 3872448000000000000000000 : ℚ),
  (5387958099135298367152319 / 38246400000000000000000000 : ℚ),
  (878125369445092391471144363 / 6195916800000000000000000000 : ℚ),
  (7064742509243673452264079479 / 49567334400000000000000000000 : ℚ),
  (164398866750718486324241 / 1147392000000000000000000 : ℚ),
  (17842218502620293170868473919 / 123918336000000000000000000000 : ℚ),
  (11948884289596713318379387 / 82612224000000000000000000 : ℚ),
  (98756923151376674677859 / 679936000000000000000000 : ℚ),
  (1102760932386625132883377 / 7563375000000000000000000 : ℚ),
  (3626186512461564524377531919 / 24783667200000000000000000000 : ℚ),
  (84205511148327569402234137 / 573696000000000000000000000 : ℚ),
  (3648011555414244506222647663 / 24783667200000000000000000000 : ℚ),
  (19047900079321074932501047 / 129081600000000000000000000 : ℚ),
  (75416539013776702324179671 / 509952000000000000000000000 : ℚ),
  (306013540307968532199786041 / 2065305600000000000000000000 : ℚ),
  (1149363409903757721843530983 / 7744896000000000000000000000 : ℚ),
  (1973302018288043590833 / 13280000000000000000000 : ℚ),
  (245749956342708697842497191 / 1652244480000000000000000000 : ℚ),
  (4610944539133524552574273903 / 30979584000000000000000000000 : ℚ),
  (9111565959820775702650661 / 61194240000000000000000000 : ℚ),
  (57664770669964501464222763 / 387244800000000000000000000 : ℚ),
  (7379698440860706808540718917 / 49567334400000000000000000000 : ℚ),
  (17074565725088034409613773 / 114739200000000000000000000 : ℚ),
  (9213316419099239947935057541 / 61959168000000000000000000000 : ℚ),
  (1797617516166759123664511 / 12101400000000000000000000 : ℚ),
  (10086965359581735776405021 / 67993600000000000000000000 : ℚ),
  (305905962334203947506589737 / 2065305600000000000000000000 : ℚ),
  (3531613582154503903853257 / 23887872000000000000000000 : ℚ),
  (1410587157689038968719131 / 9561600000000000000000000 : ℚ),
  (810546762633233003274945961 / 5507481600000000000000000000 : ℚ),
  (2273571923787808629425049599 / 15489792000000000000000000000 : ℚ),
  (5373357462907203054457961 / 36716544000000000000000000 : ℚ),
  (706127832200840371482451 / 4840560000000000000000000 : ℚ),
  (18014000808451360436831624831 / 123918336000000000000000000000 : ℚ),
  (1230899764702730261967199 / 8499200000000000000000000 : ℚ),
  (35748955998584818277878392923 / 247836672000000000000000000000 : ℚ),
  (37079023527361724526357763 / 258163200000000000000000000 : ℚ),
  (874910154019377338633699 / 6119424000000000000000000 : ℚ),
  (4407882027073390375225191227 / 30979584000000000000000000000 : ℚ),
  (7016710339083603360026858957 / 49567334400000000000000000000 : ℚ),
  (3286804551349564164419 / 23343750000000000000000 : ℚ),
  (6939772056914148977712131993 / 49567334400000000000000000000 : ℚ),
  (107793378531198661113285691 / 774489600000000000000000000 : ℚ),
  (47024167232510319951353207 / 339968000000000000000000000 : ℚ),
  (7095661269942944459574901 / 51632640000000000000000000 : ℚ),
  (11276550984578043285445282081 / 82612224000000000000000000000 : ℚ),
  (31103849589228788030957723 / 229478400000000000000000000 : ℚ),
  (833669768873685874414212707 / 6195916800000000000000000000 : ℚ),
  (10772674208487905533880237 / 80676000000000000000000000 : ℚ),
  (243206319779865930113714083 / 1835827200000000000000000000 : ℚ),
  (2035280429693631943669009543 / 15489792000000000000000000000 : ℚ),
  (6457731625337486824499895311 / 49567334400000000000000000000 : ℚ),
  (2743953059477403401459 / 21248000000000000000000 : ℚ),
  (5285836536389593773783062003 / 41306112000000000000000000000 : ℚ),
  (261811760707242224881462421 / 2065305600000000000000000000 : ℚ),
  (1152323901078903901813933243 / 9179136000000000000000000000 : ℚ),
  (222809039844690781687 / 1792800000000000000000 : ℚ),
  (406435203760087906236171419 / 3304488960000000000000000000 : ℚ),
  (46539198772493668222710227 / 382464000000000000000000000 : ℚ),
  (1193020100559562384609541417 / 9913466880000000000000000000 : ℚ),
  (28795941722642186314353491 / 242028000000000000000000000 : ℚ),
  (7995095960307445497544579 / 67993600000000000000000000 : ℚ),
  (719771050688688500021608123 / 6195916800000000000000000000 : ℚ),
  (14216646925599098004185872717 / 123918336000000000000000000000 : ℚ),
  (203049606627779300985889 / 1792800000000000000000000 : ℚ),
  (1846652686974263211127841311 / 16522444800000000000000000000 : ℚ),
  (683100711586656235453699873 / 6195916800000000000000000000 : ℚ),
  (199573246208845625256108547 / 1835827200000000000000000000 : ℚ),
  (41492133353067603158960933 / 387244800000000000000000000 : ℚ),
  (69764946862478067419286571 / 660897792000000000000000000 : ℚ),
  (552193764374255640380063 / 5312000000000000000000000 : ℚ),
  (1267947567255690947833796807 / 12391833600000000000000000000 : ℚ),
  (15227872470753417155053 / 151267500000000000000000 : ℚ),
  (302894203814121250221993457 / 3059712000000000000000000000 : ℚ),
  (37678589296530306859567739 / 387244800000000000000000000 : ℚ),
  (5922259690012407757481094973 / 61959168000000000000000000000 : ℚ),
  (2691984658719113945025331 / 28684800000000000000000000 : ℚ),
  (228235148601866879911816381 / 2478366720000000000000000000 : ℚ),
  (37305720238339555405575461 / 413061120000000000000000000 : ℚ),
  (6018817550359316077862203 / 67993600000000000000000000 : ℚ),
  (10492714123682311066986751 / 121014000000000000000000000 : ℚ),
  (35058312485809324004336297 / 413061120000000000000000000 : ℚ),
  (1905222782868560728432193 / 22947840000000000000000000 : ℚ),
  (20113422895733866714791648037 / 247836672000000000000000000000 : ℚ),
  (4092942954798389426077261 / 51632640000000000000000000 : ℚ),
  (142034100521398126290160769 / 1835827200000000000000000000 : ℚ),
  (467473554749664786782810011 / 6195916800000000000000000000 : ℚ),
  (1214615243155565489993021597 / 16522444800000000000000000000 : ℚ),
  (5939599480635203572823 / 83000000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1660_k0 : checkTariffAt (1660 / 1000) tar1660 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k1 : checkTariffAt (1660 / 1000) tar1660 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k2 : checkTariffAt (1660 / 1000) tar1660 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k3 : checkTariffAt (1660 / 1000) tar1660 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k4 : checkTariffAt (1660 / 1000) tar1660 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k5 : checkTariffAt (1660 / 1000) tar1660 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k6 : checkTariffAt (1660 / 1000) tar1660 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k7 : checkTariffAt (1660 / 1000) tar1660 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k8 : checkTariffAt (1660 / 1000) tar1660 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k9 : checkTariffAt (1660 / 1000) tar1660 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k10 : checkTariffAt (1660 / 1000) tar1660 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k11 : checkTariffAt (1660 / 1000) tar1660 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k12 : checkTariffAt (1660 / 1000) tar1660 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k13 : checkTariffAt (1660 / 1000) tar1660 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k14 : checkTariffAt (1660 / 1000) tar1660 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k15 : checkTariffAt (1660 / 1000) tar1660 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k16 : checkTariffAt (1660 / 1000) tar1660 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k17 : checkTariffAt (1660 / 1000) tar1660 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k18 : checkTariffAt (1660 / 1000) tar1660 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k19 : checkTariffAt (1660 / 1000) tar1660 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k20 : checkTariffAt (1660 / 1000) tar1660 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k21 : checkTariffAt (1660 / 1000) tar1660 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k22 : checkTariffAt (1660 / 1000) tar1660 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k23 : checkTariffAt (1660 / 1000) tar1660 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k24 : checkTariffAt (1660 / 1000) tar1660 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k25 : checkTariffAt (1660 / 1000) tar1660 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k26 : checkTariffAt (1660 / 1000) tar1660 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k27 : checkTariffAt (1660 / 1000) tar1660 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k28 : checkTariffAt (1660 / 1000) tar1660 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k29 : checkTariffAt (1660 / 1000) tar1660 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k30 : checkTariffAt (1660 / 1000) tar1660 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k31 : checkTariffAt (1660 / 1000) tar1660 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k32 : checkTariffAt (1660 / 1000) tar1660 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k33 : checkTariffAt (1660 / 1000) tar1660 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k34 : checkTariffAt (1660 / 1000) tar1660 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k35 : checkTariffAt (1660 / 1000) tar1660 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k36 : checkTariffAt (1660 / 1000) tar1660 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k37 : checkTariffAt (1660 / 1000) tar1660 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k38 : checkTariffAt (1660 / 1000) tar1660 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k39 : checkTariffAt (1660 / 1000) tar1660 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k40 : checkTariffAt (1660 / 1000) tar1660 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k41 : checkTariffAt (1660 / 1000) tar1660 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k42 : checkTariffAt (1660 / 1000) tar1660 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k43 : checkTariffAt (1660 / 1000) tar1660 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k44 : checkTariffAt (1660 / 1000) tar1660 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k45 : checkTariffAt (1660 / 1000) tar1660 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k46 : checkTariffAt (1660 / 1000) tar1660 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k47 : checkTariffAt (1660 / 1000) tar1660 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k48 : checkTariffAt (1660 / 1000) tar1660 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k49 : checkTariffAt (1660 / 1000) tar1660 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k50 : checkTariffAt (1660 / 1000) tar1660 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k51 : checkTariffAt (1660 / 1000) tar1660 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k52 : checkTariffAt (1660 / 1000) tar1660 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k53 : checkTariffAt (1660 / 1000) tar1660 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k54 : checkTariffAt (1660 / 1000) tar1660 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k55 : checkTariffAt (1660 / 1000) tar1660 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k56 : checkTariffAt (1660 / 1000) tar1660 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k57 : checkTariffAt (1660 / 1000) tar1660 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k58 : checkTariffAt (1660 / 1000) tar1660 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k59 : checkTariffAt (1660 / 1000) tar1660 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k60 : checkTariffAt (1660 / 1000) tar1660 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k61 : checkTariffAt (1660 / 1000) tar1660 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k62 : checkTariffAt (1660 / 1000) tar1660 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k63 : checkTariffAt (1660 / 1000) tar1660 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k64 : checkTariffAt (1660 / 1000) tar1660 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k65 : checkTariffAt (1660 / 1000) tar1660 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k66 : checkTariffAt (1660 / 1000) tar1660 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k67 : checkTariffAt (1660 / 1000) tar1660 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k68 : checkTariffAt (1660 / 1000) tar1660 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k69 : checkTariffAt (1660 / 1000) tar1660 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k70 : checkTariffAt (1660 / 1000) tar1660 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k71 : checkTariffAt (1660 / 1000) tar1660 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k72 : checkTariffAt (1660 / 1000) tar1660 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k73 : checkTariffAt (1660 / 1000) tar1660 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k74 : checkTariffAt (1660 / 1000) tar1660 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k75 : checkTariffAt (1660 / 1000) tar1660 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k76 : checkTariffAt (1660 / 1000) tar1660 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k77 : checkTariffAt (1660 / 1000) tar1660 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k78 : checkTariffAt (1660 / 1000) tar1660 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k79 : checkTariffAt (1660 / 1000) tar1660 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k80 : checkTariffAt (1660 / 1000) tar1660 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k81 : checkTariffAt (1660 / 1000) tar1660 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k82 : checkTariffAt (1660 / 1000) tar1660 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k83 : checkTariffAt (1660 / 1000) tar1660 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k84 : checkTariffAt (1660 / 1000) tar1660 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k85 : checkTariffAt (1660 / 1000) tar1660 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k86 : checkTariffAt (1660 / 1000) tar1660 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k87 : checkTariffAt (1660 / 1000) tar1660 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k88 : checkTariffAt (1660 / 1000) tar1660 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k89 : checkTariffAt (1660 / 1000) tar1660 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k90 : checkTariffAt (1660 / 1000) tar1660 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k91 : checkTariffAt (1660 / 1000) tar1660 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k92 : checkTariffAt (1660 / 1000) tar1660 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k93 : checkTariffAt (1660 / 1000) tar1660 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k94 : checkTariffAt (1660 / 1000) tar1660 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k95 : checkTariffAt (1660 / 1000) tar1660 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k96 : checkTariffAt (1660 / 1000) tar1660 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k97 : checkTariffAt (1660 / 1000) tar1660 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k98 : checkTariffAt (1660 / 1000) tar1660 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k99 : checkTariffAt (1660 / 1000) tar1660 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k100 : checkTariffAt (1660 / 1000) tar1660 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k101 : checkTariffAt (1660 / 1000) tar1660 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k102 : checkTariffAt (1660 / 1000) tar1660 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k103 : checkTariffAt (1660 / 1000) tar1660 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k104 : checkTariffAt (1660 / 1000) tar1660 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k105 : checkTariffAt (1660 / 1000) tar1660 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k106 : checkTariffAt (1660 / 1000) tar1660 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k107 : checkTariffAt (1660 / 1000) tar1660 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k108 : checkTariffAt (1660 / 1000) tar1660 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k109 : checkTariffAt (1660 / 1000) tar1660 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k110 : checkTariffAt (1660 / 1000) tar1660 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k111 : checkTariffAt (1660 / 1000) tar1660 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k112 : checkTariffAt (1660 / 1000) tar1660 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k113 : checkTariffAt (1660 / 1000) tar1660 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k114 : checkTariffAt (1660 / 1000) tar1660 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k115 : checkTariffAt (1660 / 1000) tar1660 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k116 : checkTariffAt (1660 / 1000) tar1660 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k117 : checkTariffAt (1660 / 1000) tar1660 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k118 : checkTariffAt (1660 / 1000) tar1660 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k119 : checkTariffAt (1660 / 1000) tar1660 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k120 : checkTariffAt (1660 / 1000) tar1660 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k121 : checkTariffAt (1660 / 1000) tar1660 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k122 : checkTariffAt (1660 / 1000) tar1660 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k123 : checkTariffAt (1660 / 1000) tar1660 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k124 : checkTariffAt (1660 / 1000) tar1660 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k125 : checkTariffAt (1660 / 1000) tar1660 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k126 : checkTariffAt (1660 / 1000) tar1660 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k127 : checkTariffAt (1660 / 1000) tar1660 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k128 : checkTariffAt (1660 / 1000) tar1660 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k129 : checkTariffAt (1660 / 1000) tar1660 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k130 : checkTariffAt (1660 / 1000) tar1660 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k131 : checkTariffAt (1660 / 1000) tar1660 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k132 : checkTariffAt (1660 / 1000) tar1660 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k133 : checkTariffAt (1660 / 1000) tar1660 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k134 : checkTariffAt (1660 / 1000) tar1660 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k135 : checkTariffAt (1660 / 1000) tar1660 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k136 : checkTariffAt (1660 / 1000) tar1660 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k137 : checkTariffAt (1660 / 1000) tar1660 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k138 : checkTariffAt (1660 / 1000) tar1660 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k139 : checkTariffAt (1660 / 1000) tar1660 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k140 : checkTariffAt (1660 / 1000) tar1660 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k141 : checkTariffAt (1660 / 1000) tar1660 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k142 : checkTariffAt (1660 / 1000) tar1660 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k143 : checkTariffAt (1660 / 1000) tar1660 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1660_k144 : checkTariffAt (1660 / 1000) tar1660 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1660_ok : checkTariffs (1660 / 1000) tar1660 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1660_k0
    tar1660_k1)
    tar1660_k2)
    tar1660_k3)
    tar1660_k4)
    tar1660_k5)
    tar1660_k6)
    tar1660_k7)
    tar1660_k8)
    tar1660_k9)
    tar1660_k10)
    tar1660_k11)
    tar1660_k12)
    tar1660_k13)
    tar1660_k14)
    tar1660_k15)
    tar1660_k16)
    tar1660_k17)
    tar1660_k18)
    tar1660_k19)
    tar1660_k20)
    tar1660_k21)
    tar1660_k22)
    tar1660_k23)
    tar1660_k24)
    tar1660_k25)
    tar1660_k26)
    tar1660_k27)
    tar1660_k28)
    tar1660_k29)
    tar1660_k30)
    tar1660_k31)
    tar1660_k32)
    tar1660_k33)
    tar1660_k34)
    tar1660_k35)
    tar1660_k36)
    tar1660_k37)
    tar1660_k38)
    tar1660_k39)
    tar1660_k40)
    tar1660_k41)
    tar1660_k42)
    tar1660_k43)
    tar1660_k44)
    tar1660_k45)
    tar1660_k46)
    tar1660_k47)
    tar1660_k48)
    tar1660_k49)
    tar1660_k50)
    tar1660_k51)
    tar1660_k52)
    tar1660_k53)
    tar1660_k54)
    tar1660_k55)
    tar1660_k56)
    tar1660_k57)
    tar1660_k58)
    tar1660_k59)
    tar1660_k60)
    tar1660_k61)
    tar1660_k62)
    tar1660_k63)
    tar1660_k64)
    tar1660_k65)
    tar1660_k66)
    tar1660_k67)
    tar1660_k68)
    tar1660_k69)
    tar1660_k70)
    tar1660_k71)
    tar1660_k72)
    tar1660_k73)
    tar1660_k74)
    tar1660_k75)
    tar1660_k76)
    tar1660_k77)
    tar1660_k78)
    tar1660_k79)
    tar1660_k80)
    tar1660_k81)
    tar1660_k82)
    tar1660_k83)
    tar1660_k84)
    tar1660_k85)
    tar1660_k86)
    tar1660_k87)
    tar1660_k88)
    tar1660_k89)
    tar1660_k90)
    tar1660_k91)
    tar1660_k92)
    tar1660_k93)
    tar1660_k94)
    tar1660_k95)
    tar1660_k96)
    tar1660_k97)
    tar1660_k98)
    tar1660_k99)
    tar1660_k100)
    tar1660_k101)
    tar1660_k102)
    tar1660_k103)
    tar1660_k104)
    tar1660_k105)
    tar1660_k106)
    tar1660_k107)
    tar1660_k108)
    tar1660_k109)
    tar1660_k110)
    tar1660_k111)
    tar1660_k112)
    tar1660_k113)
    tar1660_k114)
    tar1660_k115)
    tar1660_k116)
    tar1660_k117)
    tar1660_k118)
    tar1660_k119)
    tar1660_k120)
    tar1660_k121)
    tar1660_k122)
    tar1660_k123)
    tar1660_k124)
    tar1660_k125)
    tar1660_k126)
    tar1660_k127)
    tar1660_k128)
    tar1660_k129)
    tar1660_k130)
    tar1660_k131)
    tar1660_k132)
    tar1660_k133)
    tar1660_k134)
    tar1660_k135)
    tar1660_k136)
    tar1660_k137)
    tar1660_k138)
    tar1660_k139)
    tar1660_k140)
    tar1660_k141)
    tar1660_k142)
    tar1660_k143)
    tar1660_k144)

end Selector
