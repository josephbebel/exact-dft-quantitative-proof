-- Tariff table `tar1663`: the values `tariff (κ/144) (1663/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1663_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1663/1000`. -/
def tar1663 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (1372137537093621059146041601 / 331046092800000000000000000000 : ℚ),
  (1021406822361288911506365383 / 124142284800000000000000000000 : ℚ),
  (2346554456104983517666109 / 191577600000000000000000000 : ℚ),
  (157190277662029079545189723 / 9698616000000000000000000000 : ℚ),
  (6655507293470683863573680569 / 331046092800000000000000000000 : ℚ),
  (110070776776623455214161381 / 4597862400000000000000000000 : ℚ),
  (2752262749967981094229882559 / 99313827840000000000000000000 : ℚ),
  (4063619085929293542301427 / 129314880000000000000000000 : ℚ),
  (119455592407007581272985431 / 3405824000000000000000000000 : ℚ),
  (4799583232337930595041343503 / 124142284800000000000000000000 : ℚ),
  (209494589430791069666823032923 / 4965691392000000000000000000000 : ℚ),
  (1049539186689967515484201 / 22989312000000000000000000 : ℚ),
  (9744056972023022280253058783 / 198627655680000000000000000000 : ℚ),
  (32524747450095018325784340089 / 620711424000000000000000000000 : ℚ),
  (256009889019890434320086767 / 4597862400000000000000000000 : ℚ),
  (2644676968103375675541917 / 44901000000000000000000000 : ℚ),
  (15408345670744859619663814963 / 248284569600000000000000000000 : ℚ),
  (5547869374592315459101831 / 85145600000000000000000000 : ℚ),
  (1175817036908392909180269043 / 17241984000000000000000000000 : ℚ),
  (1104432348631478777607866827 / 15517785600000000000000000000 : ℚ),
  (13625987356013309085259672669 / 183914496000000000000000000000 : ℚ),
  (9552151178937492186775318249 / 124142284800000000000000000000 : ℚ),
  (79194474737135246799479739151 / 993138278400000000000000000000 : ℚ),
  (29626846889563189780107359 / 359208000000000000000000000 : ℚ),
  (5638059330874717669276185079 / 66209218560000000000000000000 : ℚ),
  (27240755895132593970128104949 / 310355712000000000000000000000 : ℚ),
  (123060484433704047385492021 / 1362329600000000000000000000 : ℚ),
  (160057499987154475967503489 / 1724198400000000000000000000 : ℚ),
  (236541783644733520236257477521 / 2482845696000000000000000000000 : ℚ),
  (18707965746490907937831841 / 191577600000000000000000000 : ℚ),
  (248223726254859962419710531161 / 2482845696000000000000000000000 : ℚ),
  (1239491404779528265233671 / 12123270000000000000000000 : ℚ),
  (3841898936137007626926964601 / 36782899200000000000000000000 : ℚ),
  (33083169939846480474275383399 / 310355712000000000000000000000 : ℚ),
  (107944006888478168439129295319 / 993138278400000000000000000000 : ℚ),
  (736541924666073607261013 / 6652000000000000000000000 : ℚ),
  (22385949835348667919758360897 / 198627655680000000000000000000 : ℚ),
  (1897302761702086125945211 / 16552304640000000000000000 : ℚ),
  (5356048480809117716727388537 / 45978624000000000000000000000 : ℚ),
  (25496414247006573461654273 / 215524800000000000000000000 : ℚ),
  (74518089709853697262677698723 / 620711424000000000000000000000 : ℚ),
  (12439849956637330625834563 / 102174720000000000000000000 : ℚ),
  (13616330076894823171251682871 / 110348697600000000000000000000 : ℚ),
  (8619731655958434624153293 / 68967936000000000000000000 : ℚ),
  (34471096609750463502154421 / 272465920000000000000000000 : ℚ),
  (79447699809975623745888261269 / 620711424000000000000000000000 : ℚ),
  (21421995584327977041890393189 / 165523046400000000000000000000 : ℚ),
  (1174537338453836392180391 / 8980200000000000000000000 : ℚ),
  (21867338096529965927922250063 / 165523046400000000000000000000 : ℚ),
  (3311527328735340996714632599 / 24828456960000000000000000000 : ℚ),
  (12376478272044979017340320479 / 91957248000000000000000000000 : ℚ),
  (23406074252821417097081593 / 172419840000000000000000000 : ℚ),
  (13592050690577424195977407643 / 99313827840000000000000000000 : ℚ),
  (29357611808318317308545967 / 212864000000000000000000000 : ℚ),
  (137970442500854748055965101261 / 993138278400000000000000000000 : ℚ),
  (1356636443002525087106409163 / 9698616000000000000000000000 : ℚ),
  (5178467532530922210226413841 / 36782899200000000000000000000 : ℚ),
  (17583495347565181166320845637 / 124142284800000000000000000000 : ℚ),
  (353669896941353057769814338311 / 2482845696000000000000000000000 : ℚ),
  (82302652441405323523378843 / 574732800000000000000000000 : ℚ),
  (71460705940197445377695919179 / 496569139200000000000000000000 : ℚ),
  (358939055828949765007360387 / 2482845696000000000000000000 : ℚ),
  (7911220620834697685998703 / 54493184000000000000000000 : ℚ),
  (8834284431306060591166927 / 60616350000000000000000000 : ℚ),
  (72626384837858507051415695063 / 496569139200000000000000000000 : ℚ),
  (3373100588005526368586834213 / 22989312000000000000000000000 : ℚ),
  (29227366923005082106750438687 / 198627655680000000000000000000 : ℚ),
  (572304026943954276666118903 / 3879446400000000000000000000 : ℚ),
  (27192098144815493823652742029 / 183914496000000000000000000000 : ℚ),
  (3677993240844746191284930941 / 24828456960000000000000000000 : ℚ),
  (73678714768474209971511829013 / 496569139200000000000000000000 : ℚ),
  (197657899278387926836147 / 1330400000000000000000000 : ℚ),
  (24616722956961174113127242899 / 165523046400000000000000000000 : ℚ),
  (46189485619954799870474894581 / 310355712000000000000000000000 : ℚ),
  (1095328045461292702340256103 / 7356579840000000000000000000 : ℚ),
  (11553870452873337234186392021 / 77588928000000000000000000000 : ℚ),
  (73933764906729992201520820271 / 496569139200000000000000000000 : ℚ),
  (228092068195292735666491157 / 1532620800000000000000000000 : ℚ),
  (123081953316824875623782526223 / 827615232000000000000000000000 : ℚ),
  (36023435835433242185733167 / 242465400000000000000000000 : ℚ),
  (1010734023620596683747019541 / 6811648000000000000000000000 : ℚ),
  (18392229995499596950394841359 / 124142284800000000000000000000 : ℚ),
  (146870865395105398458057391343 / 993138278400000000000000000000 : ℚ),
  (212043564453602779338041897 / 1436832000000000000000000000 : ℚ),
  (29243838862290784890368527841 / 198627655680000000000000000000 : ℚ),
  (45573540230709779659857919501 / 310355712000000000000000000000 : ℚ),
  (134641973130108152003430767 / 919572480000000000000000000 : ℚ),
  (56622506715514759246546853 / 387944640000000000000000000 : ℚ),
  (3611415091111299585171526957 / 24828456960000000000000000000 : ℚ),
  (12339052353261179410462781 / 85145600000000000000000000 : ℚ),
  (35838085617376848890821329463 / 248284569600000000000000000000 : ℚ),
  (1115202556655843130873604717 / 7758892800000000000000000000 : ℚ),
  (877184425564127528397604283 / 6130483200000000000000000000 : ℚ),
  (88391629506874810096914541681 / 620711424000000000000000000000 : ℚ),
  (140714533388699401476499522117 / 993138278400000000000000000000 : ℚ),
  (65918001898648304086909 / 467718750000000000000000 : ℚ),
  (139187632633121604351434412203 / 993138278400000000000000000000 : ℚ),
  (1729670425069478389206849341 / 12414228480000000000000000000 : ℚ),
  (117906796782029068512798361 / 851456000000000000000000000 : ℚ),
  (23723369184173835405624631 / 172419840000000000000000000 : ℚ),
  (37704000570813627956200783547 / 275871744000000000000000000000 : ℚ),
  (8320387992476483857243019 / 61304832000000000000000000 : ℚ),
  (133814666965827840946235246311 / 993138278400000000000000000000 : ℚ),
  (129695269340351379957237121 / 969861600000000000000000000 : ℚ),
  (4880391122899149708554727959 / 36782899200000000000000000000 : ℚ),
  (756382452649980633438772033 / 5747328000000000000000000000 : ℚ),
  (64802672275691142132062351563 / 496569139200000000000000000000 : ℚ),
  (2753736618126606010575561 / 21286400000000000000000000 : ℚ),
  (2947274655312561852278709767 / 22989312000000000000000000000 : ℚ),
  (3941797990387374349423487563 / 31035571200000000000000000000 : ℚ),
  (4626835145859758894012666957 / 36782899200000000000000000000 : ℚ),
  (6039243412856018967432277 / 48493080000000000000000000 : ℚ),
  (544068458165257464307748587 / 4413947904000000000000000000 : ℚ),
  (51920456307514977821591379 / 425728000000000000000000000 : ℚ),
  (119798013416198553277172763713 / 993138278400000000000000000000 : ℚ),
  (1850776822469856095355730277 / 15517785600000000000000000000 : ℚ),
  (20074681652197636196563989 / 170291200000000000000000000 : ℚ),
  (1204957140022343956060039619 / 10345190400000000000000000000 : ℚ),
  (15868212916441516951059611827 / 137935872000000000000000000000 : ℚ),
  (151108210521300435709117 / 1330400000000000000000000 : ℚ),
  (556639488376726865117100125807 / 4965691392000000000000000000000 : ℚ),
  (549150936523292631750348077 / 4965691392000000000000000000 : ℚ),
  (2005720877889579177225358337 / 18391449600000000000000000000 : ℚ),
  (333639062820208496807241611 / 3103557120000000000000000000 : ℚ),
  (1402630477585311920448848957 / 13241843712000000000000000000 : ℚ),
  (88826871791056282238279297 / 851456000000000000000000000 : ℚ),
  (6374750585791800207586259317 / 62071142400000000000000000000 : ℚ),
  (6125653036605502051609217 / 60616350000000000000000000 : ℚ),
  (4569819749492961483013687223 / 45978624000000000000000000000 : ℚ),
  (6064537666643853995012583749 / 62071142400000000000000000000 : ℚ),
  (95336557330170823605485282537 / 993138278400000000000000000000 : ℚ),
  (54178436616011003808426253 / 574732800000000000000000000 : ℚ),
  (91884312108953904082542943487 / 993138278400000000000000000000 : ℚ),
  (2347105269761208793265191523 / 25862976000000000000000000000 : ℚ),
  (30299825591655142812956799 / 340582400000000000000000000 : ℚ),
  (1690644913564131255735299 / 19397232000000000000000000 : ℚ),
  (2824979503875690603234053201 / 33104609280000000000000000000 : ℚ),
  (25592513698641366671422787 / 306524160000000000000000000 : ℚ),
  (81072451712005948159190261351 / 993138278400000000000000000000 : ℚ),
  (412540934475306406671292681 / 5172595200000000000000000000 : ℚ),
  (7159844239270273360585578617 / 91957248000000000000000000000 : ℚ),
  (4714260939072123564730630049 / 62071142400000000000000000000 : ℚ),
  (4900918485242963583311109659 / 66209218560000000000000000000 : ℚ),
  (59932896974812166243027 / 831500000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1663_k0 : checkTariffAt (1663 / 1000) tar1663 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k1 : checkTariffAt (1663 / 1000) tar1663 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k2 : checkTariffAt (1663 / 1000) tar1663 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k3 : checkTariffAt (1663 / 1000) tar1663 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k4 : checkTariffAt (1663 / 1000) tar1663 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k5 : checkTariffAt (1663 / 1000) tar1663 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k6 : checkTariffAt (1663 / 1000) tar1663 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k7 : checkTariffAt (1663 / 1000) tar1663 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k8 : checkTariffAt (1663 / 1000) tar1663 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k9 : checkTariffAt (1663 / 1000) tar1663 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k10 : checkTariffAt (1663 / 1000) tar1663 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k11 : checkTariffAt (1663 / 1000) tar1663 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k12 : checkTariffAt (1663 / 1000) tar1663 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k13 : checkTariffAt (1663 / 1000) tar1663 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k14 : checkTariffAt (1663 / 1000) tar1663 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k15 : checkTariffAt (1663 / 1000) tar1663 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k16 : checkTariffAt (1663 / 1000) tar1663 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k17 : checkTariffAt (1663 / 1000) tar1663 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k18 : checkTariffAt (1663 / 1000) tar1663 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k19 : checkTariffAt (1663 / 1000) tar1663 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k20 : checkTariffAt (1663 / 1000) tar1663 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k21 : checkTariffAt (1663 / 1000) tar1663 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k22 : checkTariffAt (1663 / 1000) tar1663 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k23 : checkTariffAt (1663 / 1000) tar1663 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k24 : checkTariffAt (1663 / 1000) tar1663 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k25 : checkTariffAt (1663 / 1000) tar1663 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k26 : checkTariffAt (1663 / 1000) tar1663 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k27 : checkTariffAt (1663 / 1000) tar1663 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k28 : checkTariffAt (1663 / 1000) tar1663 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k29 : checkTariffAt (1663 / 1000) tar1663 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k30 : checkTariffAt (1663 / 1000) tar1663 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k31 : checkTariffAt (1663 / 1000) tar1663 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k32 : checkTariffAt (1663 / 1000) tar1663 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k33 : checkTariffAt (1663 / 1000) tar1663 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k34 : checkTariffAt (1663 / 1000) tar1663 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k35 : checkTariffAt (1663 / 1000) tar1663 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k36 : checkTariffAt (1663 / 1000) tar1663 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k37 : checkTariffAt (1663 / 1000) tar1663 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k38 : checkTariffAt (1663 / 1000) tar1663 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k39 : checkTariffAt (1663 / 1000) tar1663 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k40 : checkTariffAt (1663 / 1000) tar1663 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k41 : checkTariffAt (1663 / 1000) tar1663 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k42 : checkTariffAt (1663 / 1000) tar1663 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k43 : checkTariffAt (1663 / 1000) tar1663 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k44 : checkTariffAt (1663 / 1000) tar1663 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k45 : checkTariffAt (1663 / 1000) tar1663 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k46 : checkTariffAt (1663 / 1000) tar1663 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k47 : checkTariffAt (1663 / 1000) tar1663 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k48 : checkTariffAt (1663 / 1000) tar1663 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k49 : checkTariffAt (1663 / 1000) tar1663 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k50 : checkTariffAt (1663 / 1000) tar1663 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k51 : checkTariffAt (1663 / 1000) tar1663 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k52 : checkTariffAt (1663 / 1000) tar1663 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k53 : checkTariffAt (1663 / 1000) tar1663 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k54 : checkTariffAt (1663 / 1000) tar1663 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k55 : checkTariffAt (1663 / 1000) tar1663 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k56 : checkTariffAt (1663 / 1000) tar1663 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k57 : checkTariffAt (1663 / 1000) tar1663 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k58 : checkTariffAt (1663 / 1000) tar1663 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k59 : checkTariffAt (1663 / 1000) tar1663 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k60 : checkTariffAt (1663 / 1000) tar1663 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k61 : checkTariffAt (1663 / 1000) tar1663 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k62 : checkTariffAt (1663 / 1000) tar1663 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k63 : checkTariffAt (1663 / 1000) tar1663 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k64 : checkTariffAt (1663 / 1000) tar1663 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k65 : checkTariffAt (1663 / 1000) tar1663 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k66 : checkTariffAt (1663 / 1000) tar1663 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k67 : checkTariffAt (1663 / 1000) tar1663 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k68 : checkTariffAt (1663 / 1000) tar1663 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k69 : checkTariffAt (1663 / 1000) tar1663 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k70 : checkTariffAt (1663 / 1000) tar1663 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k71 : checkTariffAt (1663 / 1000) tar1663 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k72 : checkTariffAt (1663 / 1000) tar1663 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k73 : checkTariffAt (1663 / 1000) tar1663 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k74 : checkTariffAt (1663 / 1000) tar1663 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k75 : checkTariffAt (1663 / 1000) tar1663 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k76 : checkTariffAt (1663 / 1000) tar1663 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k77 : checkTariffAt (1663 / 1000) tar1663 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k78 : checkTariffAt (1663 / 1000) tar1663 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k79 : checkTariffAt (1663 / 1000) tar1663 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k80 : checkTariffAt (1663 / 1000) tar1663 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k81 : checkTariffAt (1663 / 1000) tar1663 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k82 : checkTariffAt (1663 / 1000) tar1663 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k83 : checkTariffAt (1663 / 1000) tar1663 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k84 : checkTariffAt (1663 / 1000) tar1663 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k85 : checkTariffAt (1663 / 1000) tar1663 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k86 : checkTariffAt (1663 / 1000) tar1663 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k87 : checkTariffAt (1663 / 1000) tar1663 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k88 : checkTariffAt (1663 / 1000) tar1663 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k89 : checkTariffAt (1663 / 1000) tar1663 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k90 : checkTariffAt (1663 / 1000) tar1663 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k91 : checkTariffAt (1663 / 1000) tar1663 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k92 : checkTariffAt (1663 / 1000) tar1663 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k93 : checkTariffAt (1663 / 1000) tar1663 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k94 : checkTariffAt (1663 / 1000) tar1663 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k95 : checkTariffAt (1663 / 1000) tar1663 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k96 : checkTariffAt (1663 / 1000) tar1663 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k97 : checkTariffAt (1663 / 1000) tar1663 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k98 : checkTariffAt (1663 / 1000) tar1663 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k99 : checkTariffAt (1663 / 1000) tar1663 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k100 : checkTariffAt (1663 / 1000) tar1663 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k101 : checkTariffAt (1663 / 1000) tar1663 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k102 : checkTariffAt (1663 / 1000) tar1663 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k103 : checkTariffAt (1663 / 1000) tar1663 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k104 : checkTariffAt (1663 / 1000) tar1663 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k105 : checkTariffAt (1663 / 1000) tar1663 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k106 : checkTariffAt (1663 / 1000) tar1663 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k107 : checkTariffAt (1663 / 1000) tar1663 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k108 : checkTariffAt (1663 / 1000) tar1663 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k109 : checkTariffAt (1663 / 1000) tar1663 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k110 : checkTariffAt (1663 / 1000) tar1663 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k111 : checkTariffAt (1663 / 1000) tar1663 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k112 : checkTariffAt (1663 / 1000) tar1663 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k113 : checkTariffAt (1663 / 1000) tar1663 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k114 : checkTariffAt (1663 / 1000) tar1663 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k115 : checkTariffAt (1663 / 1000) tar1663 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k116 : checkTariffAt (1663 / 1000) tar1663 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k117 : checkTariffAt (1663 / 1000) tar1663 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k118 : checkTariffAt (1663 / 1000) tar1663 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k119 : checkTariffAt (1663 / 1000) tar1663 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k120 : checkTariffAt (1663 / 1000) tar1663 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k121 : checkTariffAt (1663 / 1000) tar1663 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k122 : checkTariffAt (1663 / 1000) tar1663 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k123 : checkTariffAt (1663 / 1000) tar1663 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k124 : checkTariffAt (1663 / 1000) tar1663 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k125 : checkTariffAt (1663 / 1000) tar1663 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k126 : checkTariffAt (1663 / 1000) tar1663 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k127 : checkTariffAt (1663 / 1000) tar1663 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k128 : checkTariffAt (1663 / 1000) tar1663 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k129 : checkTariffAt (1663 / 1000) tar1663 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k130 : checkTariffAt (1663 / 1000) tar1663 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k131 : checkTariffAt (1663 / 1000) tar1663 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k132 : checkTariffAt (1663 / 1000) tar1663 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k133 : checkTariffAt (1663 / 1000) tar1663 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k134 : checkTariffAt (1663 / 1000) tar1663 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k135 : checkTariffAt (1663 / 1000) tar1663 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k136 : checkTariffAt (1663 / 1000) tar1663 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k137 : checkTariffAt (1663 / 1000) tar1663 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k138 : checkTariffAt (1663 / 1000) tar1663 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k139 : checkTariffAt (1663 / 1000) tar1663 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k140 : checkTariffAt (1663 / 1000) tar1663 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k141 : checkTariffAt (1663 / 1000) tar1663 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k142 : checkTariffAt (1663 / 1000) tar1663 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k143 : checkTariffAt (1663 / 1000) tar1663 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1663_k144 : checkTariffAt (1663 / 1000) tar1663 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1663_ok : checkTariffs (1663 / 1000) tar1663 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1663_k0
    tar1663_k1)
    tar1663_k2)
    tar1663_k3)
    tar1663_k4)
    tar1663_k5)
    tar1663_k6)
    tar1663_k7)
    tar1663_k8)
    tar1663_k9)
    tar1663_k10)
    tar1663_k11)
    tar1663_k12)
    tar1663_k13)
    tar1663_k14)
    tar1663_k15)
    tar1663_k16)
    tar1663_k17)
    tar1663_k18)
    tar1663_k19)
    tar1663_k20)
    tar1663_k21)
    tar1663_k22)
    tar1663_k23)
    tar1663_k24)
    tar1663_k25)
    tar1663_k26)
    tar1663_k27)
    tar1663_k28)
    tar1663_k29)
    tar1663_k30)
    tar1663_k31)
    tar1663_k32)
    tar1663_k33)
    tar1663_k34)
    tar1663_k35)
    tar1663_k36)
    tar1663_k37)
    tar1663_k38)
    tar1663_k39)
    tar1663_k40)
    tar1663_k41)
    tar1663_k42)
    tar1663_k43)
    tar1663_k44)
    tar1663_k45)
    tar1663_k46)
    tar1663_k47)
    tar1663_k48)
    tar1663_k49)
    tar1663_k50)
    tar1663_k51)
    tar1663_k52)
    tar1663_k53)
    tar1663_k54)
    tar1663_k55)
    tar1663_k56)
    tar1663_k57)
    tar1663_k58)
    tar1663_k59)
    tar1663_k60)
    tar1663_k61)
    tar1663_k62)
    tar1663_k63)
    tar1663_k64)
    tar1663_k65)
    tar1663_k66)
    tar1663_k67)
    tar1663_k68)
    tar1663_k69)
    tar1663_k70)
    tar1663_k71)
    tar1663_k72)
    tar1663_k73)
    tar1663_k74)
    tar1663_k75)
    tar1663_k76)
    tar1663_k77)
    tar1663_k78)
    tar1663_k79)
    tar1663_k80)
    tar1663_k81)
    tar1663_k82)
    tar1663_k83)
    tar1663_k84)
    tar1663_k85)
    tar1663_k86)
    tar1663_k87)
    tar1663_k88)
    tar1663_k89)
    tar1663_k90)
    tar1663_k91)
    tar1663_k92)
    tar1663_k93)
    tar1663_k94)
    tar1663_k95)
    tar1663_k96)
    tar1663_k97)
    tar1663_k98)
    tar1663_k99)
    tar1663_k100)
    tar1663_k101)
    tar1663_k102)
    tar1663_k103)
    tar1663_k104)
    tar1663_k105)
    tar1663_k106)
    tar1663_k107)
    tar1663_k108)
    tar1663_k109)
    tar1663_k110)
    tar1663_k111)
    tar1663_k112)
    tar1663_k113)
    tar1663_k114)
    tar1663_k115)
    tar1663_k116)
    tar1663_k117)
    tar1663_k118)
    tar1663_k119)
    tar1663_k120)
    tar1663_k121)
    tar1663_k122)
    tar1663_k123)
    tar1663_k124)
    tar1663_k125)
    tar1663_k126)
    tar1663_k127)
    tar1663_k128)
    tar1663_k129)
    tar1663_k130)
    tar1663_k131)
    tar1663_k132)
    tar1663_k133)
    tar1663_k134)
    tar1663_k135)
    tar1663_k136)
    tar1663_k137)
    tar1663_k138)
    tar1663_k139)
    tar1663_k140)
    tar1663_k141)
    tar1663_k142)
    tar1663_k143)
    tar1663_k144)

end Selector
