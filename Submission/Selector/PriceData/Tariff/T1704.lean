-- Tariff table `tar1704`: the values `tariff (κ/144) (1704/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1704_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1704/1000`. -/
def tar1704 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (428870142899611066059586067 / 106002432000000000000000000000 : ℚ),
  (14191349533689173205788173 / 1766707200000000000000000000 : ℚ),
  (18782721309069191909457313 / 1570406400000000000000000000 : ℚ),
  (26217660827282107006008721 / 1656288000000000000000000000 : ℚ),
  (277569811459654445701740487 / 14133657600000000000000000000 : ℚ),
  (22957103383094947672218683 / 981504000000000000000000000 : ℚ),
  (1148286170175422754030898177 / 42400972800000000000000000000 : ℚ),
  (2543612151957158361494927 / 82814400000000000000000000 : ℚ),
  (29915206030727049399937721 / 872448000000000000000000000 : ℚ),
  (50091801617379907706369171 / 1325030400000000000000000000 : ℚ),
  (8747541799332475604019299701 / 212004864000000000000000000000 : ℚ),
  (219166026912683550788131 / 4907520000000000000000000 : ℚ),
  (407039927261538082478008393 / 8480194560000000000000000000 : ℚ),
  (135895487978176335032928469 / 2650060800000000000000000000 : ℚ),
  (85591972259759520020339237 / 1570406400000000000000000000 : ℚ),
  (165823739757935017008139 / 2875500000000000000000000 : ℚ),
  (214741211681639978368270313 / 3533414400000000000000000000 : ℚ),
  (1392057838027781553590083 / 21811200000000000000000000 : ℚ),
  (1573874279925897292998991337 / 23556096000000000000000000000 : ℚ),
  (46208439274170534350854609 / 662515200000000000000000000 : ℚ),
  (63359377239329543611747751 / 872448000000000000000000000 : ℚ),
  (24990288470688703174473461 / 331257600000000000000000000 : ℚ),
  (3315820333330051579602433811 / 42400972800000000000000000000 : ℚ),
  (16543513193068894637209 / 204480000000000000000000 : ℚ),
  (78726485091544924556296439 / 942243840000000000000000000 : ℚ),
  (2282821644468498109891008929 / 26500608000000000000000000000 : ℚ),
  (2578833385519800943176671 / 29081600000000000000000000 : ℚ),
  (7548775803749720441951753 / 82814400000000000000000000 : ℚ),
  (4959531693579317699133676093 / 53001216000000000000000000000 : ℚ),
  (348757209346038721212473 / 3635200000000000000000000 : ℚ),
  (20829091313507292562066688387 / 212004864000000000000000000000 : ℚ),
  (86697936579510468613823 / 862650000000000000000000 : ℚ),
  (80640548115919057718782549 / 785203200000000000000000000 : ℚ),
  (1389208041450869844463077901 / 13250304000000000000000000000 : ℚ),
  (75566920674986264829908923 / 706682880000000000000000000 : ℚ),
  (1485419310541477054072799 / 13632000000000000000000000 : ℚ),
  (470417502230638029136799491 / 4240097280000000000000000000 : ℚ),
  (2658781229036931696506461 / 23556096000000000000000000 : ℚ),
  (225238546261114664692409027 / 1963008000000000000000000000 : ℚ),
  (9652783623446410277610947 / 82814400000000000000000000 : ℚ),
  (25085176569422877056291527717 / 212004864000000000000000000000 : ℚ),
  (23562936881039399441193079 / 196300800000000000000000000 : ℚ),
  (5159914056303520658637290453 / 42400972800000000000000000000 : ℚ),
  (45381998923457318118143237 / 368064000000000000000000000 : ℚ),
  (21785527247425683251173649 / 174489600000000000000000000 : ℚ),
  (3348473054116380076082587277 / 26500608000000000000000000000 : ℚ),
  (338690003852846643391621781 / 2650060800000000000000000000 : ℚ),
  (4128045221250545007569 / 31950000000000000000000 : ℚ),
  (6919356926996107013249283551 / 53001216000000000000000000000 : ℚ),
  (17470230483913533483765623 / 132503040000000000000000000 : ℚ),
  (1045059849063067010148955939 / 7852032000000000000000000000 : ℚ),
  (44484743925964509312437809 / 331257600000000000000000000 : ℚ),
  (957109904043080202531072763 / 7066828800000000000000000000 : ℚ),
  (620410398237270631113401 / 4544000000000000000000000 : ℚ),
  (1166720669633882138206295701 / 8480194560000000000000000000 : ℚ),
  (57382450885190109679818367 / 414072000000000000000000000 : ℚ),
  (219120983270597577469504883 / 1570406400000000000000000000 : ℚ),
  (744316049510541453454662347 / 5300121600000000000000000000 : ℚ),
  (1497690741562644083943720583 / 10600243200000000000000000000 : ℚ),
  (871670260942806174433091 / 6134400000000000000000000 : ℚ),
  (7571510926154454543505962059 / 53001216000000000000000000000 : ℚ),
  (7609311867383066590062271 / 53001216000000000000000000 : ℚ),
  (1006703219230508419069249 / 6979584000000000000000000 : ℚ),
  (1874402312522129885779547 / 12939750000000000000000000 : ℚ),
  (6166422993587740475232342223 / 42400972800000000000000000000 : ℚ),
  (143261153384754860639587501 / 981504000000000000000000000 : ℚ),
  (3104716688598733193865247831 / 21200486400000000000000000000 : ℚ),
  (810949625463601648014929 / 5520960000000000000000000 : ℚ),
  (128495403977191063061718997 / 872448000000000000000000000 : ℚ),
  (391237472554263948373300897 / 2650060800000000000000000000 : ℚ),
  (441751946679862541548132961 / 2985984000000000000000000000 : ℚ),
  (25254495778469952702623 / 170400000000000000000000 : ℚ),
  (25899434570758394715336359 / 174489600000000000000000000 : ℚ),
  (3938250825754471847187705547 / 26500608000000000000000000000 : ℚ),
  (207639798419802525428123 / 1395916800000000000000000 : ℚ),
  (246529349641655433632330363 / 1656288000000000000000000000 : ℚ),
  (2104498294070001748271044061 / 14133657600000000000000000000 : ℚ),
  (14615985332023234584178511 / 98150400000000000000000000 : ℚ),
  (31564999677778145538030516581 / 212004864000000000000000000000 : ℚ),
  (1540574703256052586175391 / 10351800000000000000000000 : ℚ),
  (43248999570706838000355367 / 290816000000000000000000000 : ℚ),
  (787443344812218814279783603 / 5300121600000000000000000000 : ℚ),
  (262155760239393400414957069 / 1766707200000000000000000000 : ℚ),
  (22722421249567443763291 / 153360000000000000000000 : ℚ),
  (696803728538895308600098889 / 4711219200000000000000000000 : ℚ),
  (3911606445221280413117310913 / 26500608000000000000000000000 : ℚ),
  (9250847096921073794073733 / 62816256000000000000000000 : ℚ),
  (90111465626007742446253 / 613440000000000000000000 : ℚ),
  (6211134979248489525550223927 / 42400972800000000000000000000 : ℚ),
  (99540730318324245290563 / 681600000000000000000000 : ℚ),
  (10286342272573111555764426353 / 70668288000000000000000000000 : ℚ),
  (1281224658508439561663113 / 8833536000000000000000000 : ℚ),
  (226906121852080791511620667 / 1570406400000000000000000000 : ℚ),
  (317790765377505646093463933 / 2208384000000000000000000000 : ℚ),
  (6075247115675898080280411779 / 42400972800000000000000000000 : ℚ),
  (68353441959543075279401 / 479250000000000000000000 : ℚ),
  (668698124070938654412198551 / 4711219200000000000000000000 : ℚ),
  (374230482850674215992725737 / 2650060800000000000000000000 : ℚ),
  (24509075726435893251443813 / 174489600000000000000000000 : ℚ),
  (9253675966257017016119689 / 66251520000000000000000000 : ℚ),
  (1839889321829552202055625113 / 13250304000000000000000000000 : ℚ),
  (3386343441412203990888649 / 24537600000000000000000000 : ℚ),
  (323013107505768777596284337 / 2355609600000000000000000000 : ℚ),
  (56402007946907049588127981 / 414072000000000000000000000 : ℚ),
  (212429883425681055950100877 / 1570406400000000000000000000 : ℚ),
  (3558984981169755407160011681 / 26500608000000000000000000000 : ℚ),
  (1130377850276387025931173551 / 8480194560000000000000000000 : ℚ),
  (30050598784441480108239 / 227200000000000000000000 : ℚ),
  (5563213272104863816053532037 / 42400972800000000000000000000 : ℚ),
  (172408012509140929512606859 / 1325030400000000000000000000 : ℚ),
  (506454487700599220119417067 / 3926016000000000000000000000 : ℚ),
  (264706326463705901194721 / 2070360000000000000000000 : ℚ),
  (7162004995514145815577497 / 56534630400000000000000000 : ℚ),
  (61581933034799340440976547 / 490752000000000000000000000 : ℚ),
  (5268727327487590275614912557 / 42400972800000000000000000000 : ℚ),
  (203736898344114175731685501 / 1656288000000000000000000000 : ℚ),
  (21240768258152751981748981 / 174489600000000000000000000 : ℚ),
  (5910034035604769507120567 / 49075200000000000000000000 : ℚ),
  (2524984259057227382358583573 / 21200486400000000000000000000 : ℚ),
  (7524082104442946680399 / 63900000000000000000000 : ℚ),
  (16447462306936864670034271 / 141336576000000000000000000 : ℚ),
  (121871025193971368320925839 / 1060024320000000000000000000 : ℚ),
  (44578168692206748874717709 / 392601600000000000000000000 : ℚ),
  (123777547169103005777624261 / 1104192000000000000000000000 : ℚ),
  (93814064273354689519342397 / 848019456000000000000000000 : ℚ),
  (1487716626579059067094057 / 13632000000000000000000000 : ℚ),
  (18252579463483985626210481 / 169603891200000000000000000 : ℚ),
  (45755733991716036467071 / 431325000000000000000000 : ℚ),
  (164144052152180490966667561 / 1570406400000000000000000000 : ℚ),
  (272807074518254802818585651 / 2650060800000000000000000000 : ℚ),
  (21485290443621551298509391899 / 212004864000000000000000000000 : ℚ),
  (1223477747467386720354931 / 12268800000000000000000000 : ℚ),
  (693128524146350124860197001 / 7066828800000000000000000000 : ℚ),
  (511046138127688183686885023 / 5300121600000000000000000000 : ℚ),
  (5510490777361277246954477 / 58163200000000000000000000 : ℚ),
  (38526580993419220126419427 / 414072000000000000000000000 : ℚ),
  (387230612196663202314649069 / 4240097280000000000000000000 : ℚ),
  (195407153215837333069907 / 2181120000000000000000000 : ℚ),
  (18621816154495235865969897757 / 212004864000000000000000000000 : ℚ),
  (28509883564539764764802969 / 331257600000000000000000000 : ℚ),
  (36763734984956144521780421 / 436224000000000000000000000 : ℚ),
  (684054651328724759768999 / 8294400000000000000000000 : ℚ),
  (427454543544091445505551461 / 5300121600000000000000000000 : ℚ),
  (4196727259631591187833 / 53250000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1704_k0 : checkTariffAt (1704 / 1000) tar1704 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k1 : checkTariffAt (1704 / 1000) tar1704 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k2 : checkTariffAt (1704 / 1000) tar1704 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k3 : checkTariffAt (1704 / 1000) tar1704 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k4 : checkTariffAt (1704 / 1000) tar1704 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k5 : checkTariffAt (1704 / 1000) tar1704 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k6 : checkTariffAt (1704 / 1000) tar1704 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k7 : checkTariffAt (1704 / 1000) tar1704 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k8 : checkTariffAt (1704 / 1000) tar1704 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k9 : checkTariffAt (1704 / 1000) tar1704 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k10 : checkTariffAt (1704 / 1000) tar1704 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k11 : checkTariffAt (1704 / 1000) tar1704 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k12 : checkTariffAt (1704 / 1000) tar1704 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k13 : checkTariffAt (1704 / 1000) tar1704 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k14 : checkTariffAt (1704 / 1000) tar1704 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k15 : checkTariffAt (1704 / 1000) tar1704 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k16 : checkTariffAt (1704 / 1000) tar1704 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k17 : checkTariffAt (1704 / 1000) tar1704 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k18 : checkTariffAt (1704 / 1000) tar1704 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k19 : checkTariffAt (1704 / 1000) tar1704 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k20 : checkTariffAt (1704 / 1000) tar1704 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k21 : checkTariffAt (1704 / 1000) tar1704 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k22 : checkTariffAt (1704 / 1000) tar1704 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k23 : checkTariffAt (1704 / 1000) tar1704 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k24 : checkTariffAt (1704 / 1000) tar1704 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k25 : checkTariffAt (1704 / 1000) tar1704 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k26 : checkTariffAt (1704 / 1000) tar1704 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k27 : checkTariffAt (1704 / 1000) tar1704 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k28 : checkTariffAt (1704 / 1000) tar1704 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k29 : checkTariffAt (1704 / 1000) tar1704 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k30 : checkTariffAt (1704 / 1000) tar1704 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k31 : checkTariffAt (1704 / 1000) tar1704 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k32 : checkTariffAt (1704 / 1000) tar1704 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k33 : checkTariffAt (1704 / 1000) tar1704 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k34 : checkTariffAt (1704 / 1000) tar1704 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k35 : checkTariffAt (1704 / 1000) tar1704 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k36 : checkTariffAt (1704 / 1000) tar1704 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k37 : checkTariffAt (1704 / 1000) tar1704 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k38 : checkTariffAt (1704 / 1000) tar1704 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k39 : checkTariffAt (1704 / 1000) tar1704 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k40 : checkTariffAt (1704 / 1000) tar1704 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k41 : checkTariffAt (1704 / 1000) tar1704 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k42 : checkTariffAt (1704 / 1000) tar1704 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k43 : checkTariffAt (1704 / 1000) tar1704 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k44 : checkTariffAt (1704 / 1000) tar1704 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k45 : checkTariffAt (1704 / 1000) tar1704 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k46 : checkTariffAt (1704 / 1000) tar1704 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k47 : checkTariffAt (1704 / 1000) tar1704 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k48 : checkTariffAt (1704 / 1000) tar1704 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k49 : checkTariffAt (1704 / 1000) tar1704 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k50 : checkTariffAt (1704 / 1000) tar1704 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k51 : checkTariffAt (1704 / 1000) tar1704 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k52 : checkTariffAt (1704 / 1000) tar1704 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k53 : checkTariffAt (1704 / 1000) tar1704 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k54 : checkTariffAt (1704 / 1000) tar1704 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k55 : checkTariffAt (1704 / 1000) tar1704 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k56 : checkTariffAt (1704 / 1000) tar1704 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k57 : checkTariffAt (1704 / 1000) tar1704 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k58 : checkTariffAt (1704 / 1000) tar1704 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k59 : checkTariffAt (1704 / 1000) tar1704 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k60 : checkTariffAt (1704 / 1000) tar1704 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k61 : checkTariffAt (1704 / 1000) tar1704 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k62 : checkTariffAt (1704 / 1000) tar1704 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k63 : checkTariffAt (1704 / 1000) tar1704 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k64 : checkTariffAt (1704 / 1000) tar1704 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k65 : checkTariffAt (1704 / 1000) tar1704 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k66 : checkTariffAt (1704 / 1000) tar1704 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k67 : checkTariffAt (1704 / 1000) tar1704 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k68 : checkTariffAt (1704 / 1000) tar1704 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k69 : checkTariffAt (1704 / 1000) tar1704 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k70 : checkTariffAt (1704 / 1000) tar1704 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k71 : checkTariffAt (1704 / 1000) tar1704 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k72 : checkTariffAt (1704 / 1000) tar1704 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k73 : checkTariffAt (1704 / 1000) tar1704 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k74 : checkTariffAt (1704 / 1000) tar1704 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k75 : checkTariffAt (1704 / 1000) tar1704 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k76 : checkTariffAt (1704 / 1000) tar1704 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k77 : checkTariffAt (1704 / 1000) tar1704 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k78 : checkTariffAt (1704 / 1000) tar1704 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k79 : checkTariffAt (1704 / 1000) tar1704 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k80 : checkTariffAt (1704 / 1000) tar1704 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k81 : checkTariffAt (1704 / 1000) tar1704 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k82 : checkTariffAt (1704 / 1000) tar1704 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k83 : checkTariffAt (1704 / 1000) tar1704 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k84 : checkTariffAt (1704 / 1000) tar1704 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k85 : checkTariffAt (1704 / 1000) tar1704 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k86 : checkTariffAt (1704 / 1000) tar1704 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k87 : checkTariffAt (1704 / 1000) tar1704 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k88 : checkTariffAt (1704 / 1000) tar1704 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k89 : checkTariffAt (1704 / 1000) tar1704 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k90 : checkTariffAt (1704 / 1000) tar1704 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k91 : checkTariffAt (1704 / 1000) tar1704 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k92 : checkTariffAt (1704 / 1000) tar1704 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k93 : checkTariffAt (1704 / 1000) tar1704 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k94 : checkTariffAt (1704 / 1000) tar1704 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k95 : checkTariffAt (1704 / 1000) tar1704 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k96 : checkTariffAt (1704 / 1000) tar1704 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k97 : checkTariffAt (1704 / 1000) tar1704 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k98 : checkTariffAt (1704 / 1000) tar1704 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k99 : checkTariffAt (1704 / 1000) tar1704 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k100 : checkTariffAt (1704 / 1000) tar1704 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k101 : checkTariffAt (1704 / 1000) tar1704 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k102 : checkTariffAt (1704 / 1000) tar1704 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k103 : checkTariffAt (1704 / 1000) tar1704 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k104 : checkTariffAt (1704 / 1000) tar1704 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k105 : checkTariffAt (1704 / 1000) tar1704 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k106 : checkTariffAt (1704 / 1000) tar1704 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k107 : checkTariffAt (1704 / 1000) tar1704 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k108 : checkTariffAt (1704 / 1000) tar1704 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k109 : checkTariffAt (1704 / 1000) tar1704 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k110 : checkTariffAt (1704 / 1000) tar1704 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k111 : checkTariffAt (1704 / 1000) tar1704 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k112 : checkTariffAt (1704 / 1000) tar1704 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k113 : checkTariffAt (1704 / 1000) tar1704 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k114 : checkTariffAt (1704 / 1000) tar1704 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k115 : checkTariffAt (1704 / 1000) tar1704 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k116 : checkTariffAt (1704 / 1000) tar1704 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k117 : checkTariffAt (1704 / 1000) tar1704 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k118 : checkTariffAt (1704 / 1000) tar1704 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k119 : checkTariffAt (1704 / 1000) tar1704 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k120 : checkTariffAt (1704 / 1000) tar1704 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k121 : checkTariffAt (1704 / 1000) tar1704 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k122 : checkTariffAt (1704 / 1000) tar1704 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k123 : checkTariffAt (1704 / 1000) tar1704 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k124 : checkTariffAt (1704 / 1000) tar1704 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k125 : checkTariffAt (1704 / 1000) tar1704 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k126 : checkTariffAt (1704 / 1000) tar1704 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k127 : checkTariffAt (1704 / 1000) tar1704 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k128 : checkTariffAt (1704 / 1000) tar1704 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k129 : checkTariffAt (1704 / 1000) tar1704 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k130 : checkTariffAt (1704 / 1000) tar1704 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k131 : checkTariffAt (1704 / 1000) tar1704 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k132 : checkTariffAt (1704 / 1000) tar1704 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k133 : checkTariffAt (1704 / 1000) tar1704 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k134 : checkTariffAt (1704 / 1000) tar1704 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k135 : checkTariffAt (1704 / 1000) tar1704 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k136 : checkTariffAt (1704 / 1000) tar1704 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k137 : checkTariffAt (1704 / 1000) tar1704 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k138 : checkTariffAt (1704 / 1000) tar1704 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k139 : checkTariffAt (1704 / 1000) tar1704 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k140 : checkTariffAt (1704 / 1000) tar1704 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k141 : checkTariffAt (1704 / 1000) tar1704 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k142 : checkTariffAt (1704 / 1000) tar1704 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k143 : checkTariffAt (1704 / 1000) tar1704 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1704_k144 : checkTariffAt (1704 / 1000) tar1704 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1704_ok : checkTariffs (1704 / 1000) tar1704 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1704_k0
    tar1704_k1)
    tar1704_k2)
    tar1704_k3)
    tar1704_k4)
    tar1704_k5)
    tar1704_k6)
    tar1704_k7)
    tar1704_k8)
    tar1704_k9)
    tar1704_k10)
    tar1704_k11)
    tar1704_k12)
    tar1704_k13)
    tar1704_k14)
    tar1704_k15)
    tar1704_k16)
    tar1704_k17)
    tar1704_k18)
    tar1704_k19)
    tar1704_k20)
    tar1704_k21)
    tar1704_k22)
    tar1704_k23)
    tar1704_k24)
    tar1704_k25)
    tar1704_k26)
    tar1704_k27)
    tar1704_k28)
    tar1704_k29)
    tar1704_k30)
    tar1704_k31)
    tar1704_k32)
    tar1704_k33)
    tar1704_k34)
    tar1704_k35)
    tar1704_k36)
    tar1704_k37)
    tar1704_k38)
    tar1704_k39)
    tar1704_k40)
    tar1704_k41)
    tar1704_k42)
    tar1704_k43)
    tar1704_k44)
    tar1704_k45)
    tar1704_k46)
    tar1704_k47)
    tar1704_k48)
    tar1704_k49)
    tar1704_k50)
    tar1704_k51)
    tar1704_k52)
    tar1704_k53)
    tar1704_k54)
    tar1704_k55)
    tar1704_k56)
    tar1704_k57)
    tar1704_k58)
    tar1704_k59)
    tar1704_k60)
    tar1704_k61)
    tar1704_k62)
    tar1704_k63)
    tar1704_k64)
    tar1704_k65)
    tar1704_k66)
    tar1704_k67)
    tar1704_k68)
    tar1704_k69)
    tar1704_k70)
    tar1704_k71)
    tar1704_k72)
    tar1704_k73)
    tar1704_k74)
    tar1704_k75)
    tar1704_k76)
    tar1704_k77)
    tar1704_k78)
    tar1704_k79)
    tar1704_k80)
    tar1704_k81)
    tar1704_k82)
    tar1704_k83)
    tar1704_k84)
    tar1704_k85)
    tar1704_k86)
    tar1704_k87)
    tar1704_k88)
    tar1704_k89)
    tar1704_k90)
    tar1704_k91)
    tar1704_k92)
    tar1704_k93)
    tar1704_k94)
    tar1704_k95)
    tar1704_k96)
    tar1704_k97)
    tar1704_k98)
    tar1704_k99)
    tar1704_k100)
    tar1704_k101)
    tar1704_k102)
    tar1704_k103)
    tar1704_k104)
    tar1704_k105)
    tar1704_k106)
    tar1704_k107)
    tar1704_k108)
    tar1704_k109)
    tar1704_k110)
    tar1704_k111)
    tar1704_k112)
    tar1704_k113)
    tar1704_k114)
    tar1704_k115)
    tar1704_k116)
    tar1704_k117)
    tar1704_k118)
    tar1704_k119)
    tar1704_k120)
    tar1704_k121)
    tar1704_k122)
    tar1704_k123)
    tar1704_k124)
    tar1704_k125)
    tar1704_k126)
    tar1704_k127)
    tar1704_k128)
    tar1704_k129)
    tar1704_k130)
    tar1704_k131)
    tar1704_k132)
    tar1704_k133)
    tar1704_k134)
    tar1704_k135)
    tar1704_k136)
    tar1704_k137)
    tar1704_k138)
    tar1704_k139)
    tar1704_k140)
    tar1704_k141)
    tar1704_k142)
    tar1704_k143)
    tar1704_k144)

end Selector
