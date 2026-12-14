-- Tariff table `tar1657`: the values `tariff (κ/144) (1657/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1657_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1657/1000`. -/
def tar1657 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (6860501887689802553543562817 / 1649258496000000000000000000000 : ℚ),
  (1021351088580763818120388877 / 123694387200000000000000000000 : ℚ),
  (225250652963240424283522117 / 18325094400000000000000000000 : ℚ),
  (251476588536228023585418583 / 15461798400000000000000000000 : ℚ),
  (6654579048273523111734440711 / 329851699200000000000000000000 : ℚ),
  (91710182239632769248621521 / 3817728000000000000000000000 : ℚ),
  (429955840431879778240192897 / 15461798400000000000000000000 : ℚ),
  (4062692047867426488589471 / 128848320000000000000000000 : ℚ),
  (238849417303153805467440571 / 6787072000000000000000000000 : ℚ),
  (4798194343334335262398338413 / 123694387200000000000000000000 : ℚ),
  (104713707113781533862314207671 / 2473887744000000000000000000000 : ℚ),
  (5245846794026828175090863 / 114531840000000000000000000 : ℚ),
  (3246770012410431753142149703 / 65970339840000000000000000000 : ℚ),
  (677316245375682867215911301 / 12884832000000000000000000000 : ℚ),
  (127947314438420644304067373 / 2290636800000000000000000000 : ℚ),
  (5947644642134560143785621 / 100662750000000000000000000 : ℚ),
  (7700184104749724682512816803 / 123694387200000000000000000000 : ℚ),
  (11089611722416302643645543 / 169676800000000000000000000 : ℚ),
  (338436483703183579735243419923 / 4947775488000000000000000000000 : ℚ),
  (1103744792983783051673950271 / 15461798400000000000000000000 : ℚ),
  (13617015487161755907179998289 / 183250944000000000000000000000 : ℚ),
  (4772757061712937002021946437 / 61847193600000000000000000000 : ℚ),
  (79136527925557822136151752887 / 989555097600000000000000000000 : ℚ),
  (29604061402505157216828833 / 357912000000000000000000000 : ℚ),
  (16900528792269803368449788513 / 197911019520000000000000000000 : ℚ),
  (6048383889801799282511341757 / 68719104000000000000000000000 : ℚ),
  (24590332888664592989328741 / 271482880000000000000000000 : ℚ),
  (1439186865364113205254218159 / 15461798400000000000000000000 : ℚ),
  (236313830801689119508862230607 / 2473887744000000000000000000000 : ℚ),
  (22427015129617044814311199 / 229063680000000000000000000 : ℚ),
  (41327378518298586910137857351 / 412314624000000000000000000000 : ℚ),
  (6190721324922559319474497 / 60397650000000000000000000 : ℚ),
  (1918780699494891046682568643 / 18325094400000000000000000000 : ℚ),
  (7343201169575902913611357759 / 68719104000000000000000000000 : ℚ),
  (53906425694804372810690098559 / 494777548800000000000000000000 : ℚ),
  (11769834924888617221020007 / 106048000000000000000000000 : ℚ),
  (496817164397540073856208393 / 4398022656000000000000000000 : ℚ),
  (2842116519535937346683663977 / 24738877440000000000000000000 : ℚ),
  (891430249236881062315777259 / 7635456000000000000000000000 : ℚ),
  (76379066797999981767640031 / 644241600000000000000000000 : ℚ),
  (595258056983246581067366940407 / 4947775488000000000000000000000 : ℚ),
  (186311345584065285675063451 / 1527091200000000000000000000 : ℚ),
  (40784323632434226316280881919 / 329851699200000000000000000000 : ℚ),
  (3227124381182706512501558863 / 25769664000000000000000000000 : ℚ),
  (86032840255854688457695203 / 678707200000000000000000000 : ℚ),
  (19827531819310908644727073513 / 154617984000000000000000000000 : ℚ),
  (128302866987243532986517603537 / 989555097600000000000000000000 : ℚ),
  (586191582640644581231383 / 4473900000000000000000000 : ℚ),
  (9094203630704761809690045647 / 68719104000000000000000000000 : ℚ),
  (3305105097062307192880671877 / 24738877440000000000000000000 : ℚ),
  (2058635112932806193642595013 / 15270912000000000000000000000 : ℚ),
  (262779164789505578523996589 / 1932724800000000000000000000 : ℚ),
  (45211561659993174579118506307 / 329851699200000000000000000000 : ℚ),
  (117176926525704390528686099 / 848384000000000000000000000 : ℚ),
  (68832368291998147830074833433 / 494777548800000000000000000000 : ℚ),
  (676776147713668401989669 / 4831812000000000000000000 : ℚ),
  (1033278427843876878127006207 / 7330037760000000000000000000 : ℚ),
  (36544688403773670377252047 / 257696640000000000000000000 : ℚ),
  (2205018348951096826179253261 / 15461798400000000000000000000 : ℚ),
  (1094611695574852107575927 / 7635456000000000000000000 : ℚ),
  (356383715597516629888049121503 / 2473887744000000000000000000000 : ℚ),
  (5727879493558866496288693 / 39582203904000000000000000 : ℚ),
  (7889852589903773937375301 / 54296576000000000000000000 : ℚ),
  (22024627949611380764392201 / 150994125000000000000000000 : ℚ),
  (14484149196066737306636318507 / 98955509760000000000000000000 : ℚ),
  (3363324685857938581591109353 / 22906368000000000000000000000 : ℚ),
  (24283899967766275872928468159 / 164925849600000000000000000000 : ℚ),
  (2282268891040508018746100791 / 15461798400000000000000000000 : ℚ),
  (6776919128038500439978894507 / 45812736000000000000000000000 : ℚ),
  (18331566665654705367938463443 / 123694387200000000000000000000 : ℚ),
  (18359856564425786495843893877 / 123694387200000000000000000000 : ℚ),
  (49250369572923654932239 / 331400000000000000000000 : ℚ),
  (29439765775456808698602573709 / 197911019520000000000000000000 : ℚ),
  (30686104287262492185899873137 / 206157312000000000000000000000 : ℚ),
  (181906963144628822612620931 / 1221672960000000000000000000 : ℚ),
  (719498332188164601146132399 / 4831812000000000000000000000 : ℚ),
  (29463913504449058898362249793 / 197911019520000000000000000000 : ℚ),
  (340842547773937414855761359 / 2290636800000000000000000000 : ℚ),
  (30651440006195446422233477657 / 206157312000000000000000000000 : ℚ),
  (35881049040864534909997039 / 241590600000000000000000000 : ℚ),
  (251663222159781102633900731 / 1696768000000000000000000000 : ℚ),
  (6105457151364187209854461367 / 41231462400000000000000000000 : ℚ),
  (146252135634886981424499386527 / 989555097600000000000000000000 : ℚ),
  (422262445197204715289835347 / 2863296000000000000000000000 : ℚ),
  (145576686239803330129917459001 / 989555097600000000000000000000 : ℚ),
  (3024602288651135691668878757 / 20615731200000000000000000000 : ℚ),
  (67012495763183647515961757 / 458127360000000000000000000 : ℚ),
  (28178778971734717957371907 / 193272480000000000000000000 : ℚ),
  (359416003798234298806734806843 / 2473887744000000000000000000000 : ℚ),
  (24557710838408498138583879 / 169676800000000000000000000 : ℚ),
  (713191358694214801847623441547 / 4947775488000000000000000000000 : ℚ),
  (123281186531691385349071061 / 858988800000000000000000000 : ℚ),
  (5235776066340934099498998131 / 36650188800000000000000000000 : ℚ),
  (43961490905032057621935133117 / 309235968000000000000000000000 : ℚ),
  (1093381220744500430317264423 / 7730899200000000000000000000 : ℚ),
  (98330495956678305198497 / 699046875000000000000000 : ℚ),
  (553608566531167301992193761 / 3958220390400000000000000000 : ℚ),
  (687881476144781504465012977 / 4947775488000000000000000000 : ℚ),
  (937704554892567434382519043 / 6787072000000000000000000000 : ℚ),
  (212227567782683885258407639 / 1546179840000000000000000000 : ℚ),
  (674508337044999174873398372129 / 4947775488000000000000000000000 : ℚ),
  (620119489342871194510266839 / 4581273600000000000000000000 : ℚ),
  (13295848286381110834237774471 / 98955509760000000000000000000 : ℚ),
  (1288477525122756838957384069 / 9663624000000000000000000000 : ℚ),
  (403984776193764813137141401 / 3054182400000000000000000000 : ℚ),
  (8113237450879026452703510031 / 61847193600000000000000000000 : ℚ),
  (128702702256307258252037043367 / 989555097600000000000000000000 : ℚ),
  (1367071587386769116448457 / 10604800000000000000000000 : ℚ),
  (157995813100298211047999330533 / 1236943872000000000000000000000 : ℚ),
  (7825031669652793908318873659 / 61847193600000000000000000000 : ℚ),
  (5739636864834471124561607281 / 45812736000000000000000000000 : ℚ),
  (5992382884009281687969343 / 48318120000000000000000000 : ℚ),
  (8096296212241870732940547391 / 65970339840000000000000000000 : ℚ),
  (2780969466351939221636609687 / 22906368000000000000000000000 : ℚ),
  (9900392734734445636117424177 / 82462924800000000000000000000 : ℚ),
  (9175416826422315185697220901 / 77308992000000000000000000000 : ℚ),
  (31840917338588483938526523 / 271482880000000000000000000 : ℚ),
  (14331191412583776035097437857 / 123694387200000000000000000000 : ℚ),
  (2358622710926027396219700289 / 20615731200000000000000000000 : ℚ),
  (505251783594960183364597 / 4473900000000000000000000 : ℚ),
  (551345405642136666190872439667 / 4947775488000000000000000000000 : ℚ),
  (6797543064246265199955050273 / 61847193600000000000000000000 : ℚ),
  (992859440119350094861643041 / 9162547200000000000000000000 : ℚ),
  (2063942504976990000771081611 / 19327248000000000000000000000 : ℚ),
  (1387949080788846862851414941 / 13194067968000000000000000000 : ℚ),
  (87873948938060601386206337 / 848384000000000000000000000 : ℚ),
  (4203092229286546002181909417 / 41231462400000000000000000000 : ℚ),
  (3028279905026472157226177 / 30198825000000000000000000 : ℚ),
  (4516941479705082097822146593 / 45812736000000000000000000000 : ℚ),
  (3995015266147110481197332371 / 41231462400000000000000000000 : ℚ),
  (78478615088897016635399485537 / 824629248000000000000000000000 : ℚ),
  (53500127382023587202779607 / 572659200000000000000000000 : ℚ),
  (30234126496340423533402852877 / 329851699200000000000000000000 : ℚ),
  (3705715889713656765396359047 / 41231462400000000000000000000 : ℚ),
  (59775712531731447668929781 / 678707200000000000000000000 : ℚ),
  (138916281283951812255846053 / 1610604000000000000000000000 : ℚ),
  (16705812714758048606860000379 / 197911019520000000000000000000 : ℚ),
  (75638932477669274163621869 / 916254720000000000000000000 : ℚ),
  (15966693765366871699405621513 / 197911019520000000000000000000 : ℚ),
  (406040009681561403961748309 / 5153932800000000000000000000 : ℚ),
  (939123915017347426541505013 / 12216729600000000000000000000 : ℚ),
  (4635117714626366248562517919 / 61847193600000000000000000000 : ℚ),
  (72238567514931344197192248779 / 989555097600000000000000000000 : ℚ),
  (29428922721949586814641 / 414250000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1657_k0 : checkTariffAt (1657 / 1000) tar1657 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k1 : checkTariffAt (1657 / 1000) tar1657 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k2 : checkTariffAt (1657 / 1000) tar1657 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k3 : checkTariffAt (1657 / 1000) tar1657 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k4 : checkTariffAt (1657 / 1000) tar1657 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k5 : checkTariffAt (1657 / 1000) tar1657 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k6 : checkTariffAt (1657 / 1000) tar1657 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k7 : checkTariffAt (1657 / 1000) tar1657 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k8 : checkTariffAt (1657 / 1000) tar1657 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k9 : checkTariffAt (1657 / 1000) tar1657 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k10 : checkTariffAt (1657 / 1000) tar1657 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k11 : checkTariffAt (1657 / 1000) tar1657 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k12 : checkTariffAt (1657 / 1000) tar1657 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k13 : checkTariffAt (1657 / 1000) tar1657 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k14 : checkTariffAt (1657 / 1000) tar1657 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k15 : checkTariffAt (1657 / 1000) tar1657 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k16 : checkTariffAt (1657 / 1000) tar1657 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k17 : checkTariffAt (1657 / 1000) tar1657 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k18 : checkTariffAt (1657 / 1000) tar1657 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k19 : checkTariffAt (1657 / 1000) tar1657 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k20 : checkTariffAt (1657 / 1000) tar1657 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k21 : checkTariffAt (1657 / 1000) tar1657 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k22 : checkTariffAt (1657 / 1000) tar1657 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k23 : checkTariffAt (1657 / 1000) tar1657 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k24 : checkTariffAt (1657 / 1000) tar1657 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k25 : checkTariffAt (1657 / 1000) tar1657 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k26 : checkTariffAt (1657 / 1000) tar1657 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k27 : checkTariffAt (1657 / 1000) tar1657 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k28 : checkTariffAt (1657 / 1000) tar1657 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k29 : checkTariffAt (1657 / 1000) tar1657 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k30 : checkTariffAt (1657 / 1000) tar1657 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k31 : checkTariffAt (1657 / 1000) tar1657 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k32 : checkTariffAt (1657 / 1000) tar1657 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k33 : checkTariffAt (1657 / 1000) tar1657 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k34 : checkTariffAt (1657 / 1000) tar1657 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k35 : checkTariffAt (1657 / 1000) tar1657 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k36 : checkTariffAt (1657 / 1000) tar1657 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k37 : checkTariffAt (1657 / 1000) tar1657 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k38 : checkTariffAt (1657 / 1000) tar1657 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k39 : checkTariffAt (1657 / 1000) tar1657 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k40 : checkTariffAt (1657 / 1000) tar1657 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k41 : checkTariffAt (1657 / 1000) tar1657 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k42 : checkTariffAt (1657 / 1000) tar1657 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k43 : checkTariffAt (1657 / 1000) tar1657 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k44 : checkTariffAt (1657 / 1000) tar1657 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k45 : checkTariffAt (1657 / 1000) tar1657 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k46 : checkTariffAt (1657 / 1000) tar1657 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k47 : checkTariffAt (1657 / 1000) tar1657 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k48 : checkTariffAt (1657 / 1000) tar1657 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k49 : checkTariffAt (1657 / 1000) tar1657 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k50 : checkTariffAt (1657 / 1000) tar1657 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k51 : checkTariffAt (1657 / 1000) tar1657 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k52 : checkTariffAt (1657 / 1000) tar1657 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k53 : checkTariffAt (1657 / 1000) tar1657 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k54 : checkTariffAt (1657 / 1000) tar1657 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k55 : checkTariffAt (1657 / 1000) tar1657 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k56 : checkTariffAt (1657 / 1000) tar1657 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k57 : checkTariffAt (1657 / 1000) tar1657 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k58 : checkTariffAt (1657 / 1000) tar1657 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k59 : checkTariffAt (1657 / 1000) tar1657 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k60 : checkTariffAt (1657 / 1000) tar1657 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k61 : checkTariffAt (1657 / 1000) tar1657 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k62 : checkTariffAt (1657 / 1000) tar1657 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k63 : checkTariffAt (1657 / 1000) tar1657 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k64 : checkTariffAt (1657 / 1000) tar1657 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k65 : checkTariffAt (1657 / 1000) tar1657 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k66 : checkTariffAt (1657 / 1000) tar1657 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k67 : checkTariffAt (1657 / 1000) tar1657 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k68 : checkTariffAt (1657 / 1000) tar1657 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k69 : checkTariffAt (1657 / 1000) tar1657 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k70 : checkTariffAt (1657 / 1000) tar1657 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k71 : checkTariffAt (1657 / 1000) tar1657 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k72 : checkTariffAt (1657 / 1000) tar1657 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k73 : checkTariffAt (1657 / 1000) tar1657 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k74 : checkTariffAt (1657 / 1000) tar1657 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k75 : checkTariffAt (1657 / 1000) tar1657 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k76 : checkTariffAt (1657 / 1000) tar1657 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k77 : checkTariffAt (1657 / 1000) tar1657 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k78 : checkTariffAt (1657 / 1000) tar1657 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k79 : checkTariffAt (1657 / 1000) tar1657 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k80 : checkTariffAt (1657 / 1000) tar1657 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k81 : checkTariffAt (1657 / 1000) tar1657 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k82 : checkTariffAt (1657 / 1000) tar1657 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k83 : checkTariffAt (1657 / 1000) tar1657 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k84 : checkTariffAt (1657 / 1000) tar1657 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k85 : checkTariffAt (1657 / 1000) tar1657 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k86 : checkTariffAt (1657 / 1000) tar1657 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k87 : checkTariffAt (1657 / 1000) tar1657 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k88 : checkTariffAt (1657 / 1000) tar1657 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k89 : checkTariffAt (1657 / 1000) tar1657 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k90 : checkTariffAt (1657 / 1000) tar1657 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k91 : checkTariffAt (1657 / 1000) tar1657 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k92 : checkTariffAt (1657 / 1000) tar1657 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k93 : checkTariffAt (1657 / 1000) tar1657 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k94 : checkTariffAt (1657 / 1000) tar1657 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k95 : checkTariffAt (1657 / 1000) tar1657 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k96 : checkTariffAt (1657 / 1000) tar1657 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k97 : checkTariffAt (1657 / 1000) tar1657 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k98 : checkTariffAt (1657 / 1000) tar1657 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k99 : checkTariffAt (1657 / 1000) tar1657 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k100 : checkTariffAt (1657 / 1000) tar1657 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k101 : checkTariffAt (1657 / 1000) tar1657 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k102 : checkTariffAt (1657 / 1000) tar1657 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k103 : checkTariffAt (1657 / 1000) tar1657 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k104 : checkTariffAt (1657 / 1000) tar1657 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k105 : checkTariffAt (1657 / 1000) tar1657 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k106 : checkTariffAt (1657 / 1000) tar1657 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k107 : checkTariffAt (1657 / 1000) tar1657 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k108 : checkTariffAt (1657 / 1000) tar1657 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k109 : checkTariffAt (1657 / 1000) tar1657 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k110 : checkTariffAt (1657 / 1000) tar1657 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k111 : checkTariffAt (1657 / 1000) tar1657 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k112 : checkTariffAt (1657 / 1000) tar1657 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k113 : checkTariffAt (1657 / 1000) tar1657 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k114 : checkTariffAt (1657 / 1000) tar1657 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k115 : checkTariffAt (1657 / 1000) tar1657 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k116 : checkTariffAt (1657 / 1000) tar1657 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k117 : checkTariffAt (1657 / 1000) tar1657 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k118 : checkTariffAt (1657 / 1000) tar1657 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k119 : checkTariffAt (1657 / 1000) tar1657 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k120 : checkTariffAt (1657 / 1000) tar1657 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k121 : checkTariffAt (1657 / 1000) tar1657 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k122 : checkTariffAt (1657 / 1000) tar1657 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k123 : checkTariffAt (1657 / 1000) tar1657 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k124 : checkTariffAt (1657 / 1000) tar1657 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k125 : checkTariffAt (1657 / 1000) tar1657 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k126 : checkTariffAt (1657 / 1000) tar1657 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k127 : checkTariffAt (1657 / 1000) tar1657 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k128 : checkTariffAt (1657 / 1000) tar1657 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k129 : checkTariffAt (1657 / 1000) tar1657 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k130 : checkTariffAt (1657 / 1000) tar1657 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k131 : checkTariffAt (1657 / 1000) tar1657 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k132 : checkTariffAt (1657 / 1000) tar1657 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k133 : checkTariffAt (1657 / 1000) tar1657 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k134 : checkTariffAt (1657 / 1000) tar1657 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k135 : checkTariffAt (1657 / 1000) tar1657 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k136 : checkTariffAt (1657 / 1000) tar1657 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k137 : checkTariffAt (1657 / 1000) tar1657 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k138 : checkTariffAt (1657 / 1000) tar1657 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k139 : checkTariffAt (1657 / 1000) tar1657 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k140 : checkTariffAt (1657 / 1000) tar1657 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k141 : checkTariffAt (1657 / 1000) tar1657 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k142 : checkTariffAt (1657 / 1000) tar1657 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k143 : checkTariffAt (1657 / 1000) tar1657 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1657_k144 : checkTariffAt (1657 / 1000) tar1657 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1657_ok : checkTariffs (1657 / 1000) tar1657 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1657_k0
    tar1657_k1)
    tar1657_k2)
    tar1657_k3)
    tar1657_k4)
    tar1657_k5)
    tar1657_k6)
    tar1657_k7)
    tar1657_k8)
    tar1657_k9)
    tar1657_k10)
    tar1657_k11)
    tar1657_k12)
    tar1657_k13)
    tar1657_k14)
    tar1657_k15)
    tar1657_k16)
    tar1657_k17)
    tar1657_k18)
    tar1657_k19)
    tar1657_k20)
    tar1657_k21)
    tar1657_k22)
    tar1657_k23)
    tar1657_k24)
    tar1657_k25)
    tar1657_k26)
    tar1657_k27)
    tar1657_k28)
    tar1657_k29)
    tar1657_k30)
    tar1657_k31)
    tar1657_k32)
    tar1657_k33)
    tar1657_k34)
    tar1657_k35)
    tar1657_k36)
    tar1657_k37)
    tar1657_k38)
    tar1657_k39)
    tar1657_k40)
    tar1657_k41)
    tar1657_k42)
    tar1657_k43)
    tar1657_k44)
    tar1657_k45)
    tar1657_k46)
    tar1657_k47)
    tar1657_k48)
    tar1657_k49)
    tar1657_k50)
    tar1657_k51)
    tar1657_k52)
    tar1657_k53)
    tar1657_k54)
    tar1657_k55)
    tar1657_k56)
    tar1657_k57)
    tar1657_k58)
    tar1657_k59)
    tar1657_k60)
    tar1657_k61)
    tar1657_k62)
    tar1657_k63)
    tar1657_k64)
    tar1657_k65)
    tar1657_k66)
    tar1657_k67)
    tar1657_k68)
    tar1657_k69)
    tar1657_k70)
    tar1657_k71)
    tar1657_k72)
    tar1657_k73)
    tar1657_k74)
    tar1657_k75)
    tar1657_k76)
    tar1657_k77)
    tar1657_k78)
    tar1657_k79)
    tar1657_k80)
    tar1657_k81)
    tar1657_k82)
    tar1657_k83)
    tar1657_k84)
    tar1657_k85)
    tar1657_k86)
    tar1657_k87)
    tar1657_k88)
    tar1657_k89)
    tar1657_k90)
    tar1657_k91)
    tar1657_k92)
    tar1657_k93)
    tar1657_k94)
    tar1657_k95)
    tar1657_k96)
    tar1657_k97)
    tar1657_k98)
    tar1657_k99)
    tar1657_k100)
    tar1657_k101)
    tar1657_k102)
    tar1657_k103)
    tar1657_k104)
    tar1657_k105)
    tar1657_k106)
    tar1657_k107)
    tar1657_k108)
    tar1657_k109)
    tar1657_k110)
    tar1657_k111)
    tar1657_k112)
    tar1657_k113)
    tar1657_k114)
    tar1657_k115)
    tar1657_k116)
    tar1657_k117)
    tar1657_k118)
    tar1657_k119)
    tar1657_k120)
    tar1657_k121)
    tar1657_k122)
    tar1657_k123)
    tar1657_k124)
    tar1657_k125)
    tar1657_k126)
    tar1657_k127)
    tar1657_k128)
    tar1657_k129)
    tar1657_k130)
    tar1657_k131)
    tar1657_k132)
    tar1657_k133)
    tar1657_k134)
    tar1657_k135)
    tar1657_k136)
    tar1657_k137)
    tar1657_k138)
    tar1657_k139)
    tar1657_k140)
    tar1657_k141)
    tar1657_k142)
    tar1657_k143)
    tar1657_k144)

end Selector
