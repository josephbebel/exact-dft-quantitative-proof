-- Tariff table `tar1674`: the values `tariff (κ/144) (1674/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1674_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1674/1000`. -/
def tar1674 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (63528007923895711963913827 / 15427584000000000000000000000 : ℚ),
  (630560471238723036213923 / 77137920000000000000000000 : ℚ),
  (12516829771835673320466977 / 1028505600000000000000000000 : ℚ),
  (23292129139862924473142081 / 1446336000000000000000000000 : ℚ),
  (184921994638010074581410677 / 9256550400000000000000000000 : ℚ),
  (6116914155149859465057253 / 257126400000000000000000000 : ℚ),
  (56651285146834659088355431 / 2057011200000000000000000000 : ℚ),
  (282312599215241790117683 / 9039600000000000000000000 : ℚ),
  (119511639005913310982811563 / 3428352000000000000000000000 : ℚ),
  (88927847163411823053287843 / 2314137600000000000000000000 : ℚ),
  (1940893497843412407589162889 / 46282752000000000000000000000 : ℚ),
  (145862548368498281589223 / 3214080000000000000000000 : ℚ),
  (180571424805330965416999501 / 3702620160000000000000000000 : ℚ),
  (66974013108229214003419087 / 1285632000000000000000000000 : ℚ),
  (113875141146255394543209929 / 2057011200000000000000000000 : ℚ),
  (110291616764986215003089 / 1883250000000000000000000 : ℚ),
  (2975081742516913171450019 / 48211200000000000000000000 : ℚ),
  (2776714660906486299010967 / 42854400000000000000000000 : ℚ),
  (1046284422336865551004678603 / 15427584000000000000000000000 : ℚ),
  (91002486949346592994271 / 1285632000000000000000000 : ℚ),
  (378951969444332818435353781 / 5142528000000000000000000000 : ℚ),
  (88557382350115155998531819 / 1157068800000000000000000000 : ℚ),
  (1468512006847537656773746603 / 18513100800000000000000000000 : ℚ),
  (20602918880952459066397 / 251100000000000000000000 : ℚ),
  (156842148441928505368510933 / 1851310080000000000000000000 : ℚ),
  (126308121757178404555095811 / 1446336000000000000000000000 : ℚ),
  (10271500386446426512297421 / 114278400000000000000000000 : ℚ),
  (26720977519536993237507223 / 289267200000000000000000000 : ℚ),
  (2925377241022278031633398079 / 30855168000000000000000000000 : ℚ),
  (24989422595089845196988837 / 257126400000000000000000000 : ℚ),
  (297126281340888097746183373 / 2985984000000000000000000000 : ℚ),
  (19165691668522506682721 / 188325000000000000000000 : ℚ),
  (26734533757996248905554693 / 257126400000000000000000000 : ℚ),
  (245581783336714216971473803 / 2314137600000000000000000000 : ℚ),
  (2003372268877909634624756131 / 18513100800000000000000000000 : ℚ),
  (23069538898126188040667 / 209250000000000000000000 : ℚ),
  (415535552071924681658844539 / 3702620160000000000000000000 : ℚ),
  (52831875476889864954551623 / 462827520000000000000000000 : ℚ),
  (298311385917478931288711609 / 2571264000000000000000000000 : ℚ),
  (4260515213630441110684991 / 36158400000000000000000000 : ℚ),
  (11069528521680141465153351893 / 92565504000000000000000000000 : ℚ),
  (3898286591647631953696703 / 32140800000000000000000000 : ℚ),
  (227591135827654584985424689 / 1851310080000000000000000000 : ℚ),
  (30018308546429695735346843 / 241056000000000000000000000 : ℚ),
  (17288169870109356312088711 / 137134080000000000000000000 : ℚ),
  (1475879749749162095572447681 / 11570688000000000000000000000 : ℚ),
  (2387925920185074479354452561 / 18513100800000000000000000000 : ℚ),
  (65469395718882413619007 / 502200000000000000000000 : ℚ),
  (4063378741388625710430716291 / 30855168000000000000000000000 : ℚ),
  (1923142437817606712893129 / 14463360000000000000000000 : ℚ),
  (690070885530414705012500723 / 5142528000000000000000000000 : ℚ),
  (978879719851282649833289 / 7231680000000000000000000 : ℚ),
  (2526659316390711511161890977 / 18513100800000000000000000000 : ℚ),
  (19648482047623178848620869 / 142848000000000000000000000 : ℚ),
  (1282645204862472566953865359 / 9256550400000000000000000000 : ℚ),
  (25226633303910468890068841 / 180792000000000000000000000 : ℚ),
  (144455577037312338378234653 / 1028505600000000000000000000 : ℚ),
  (4087931991637695554979119 / 28926720000000000000000000 : ℚ),
  (2192868526835377033411406617 / 15427584000000000000000000000 : ℚ),
  (4593236869971347013171977 / 32140800000000000000000000 : ℚ),
  (6647674811711435379106000741 / 46282752000000000000000000000 : ℚ),
  (430894449289693527374057 / 2985984000000000000000000 : ℚ),
  (39750197978790592633687 / 274268160000000000000000 : ℚ),
  (822099381469268124834367 / 5649750000000000000000000 : ℚ),
  (42245364027256676448386791 / 289267200000000000000000000 : ℚ),
  (9419061065744090160414011 / 64281600000000000000000000 : ℚ),
  (2720821254798377928623764499 / 18513100800000000000000000000 : ℚ),
  (4262664808631732858238653 / 28926720000000000000000000 : ℚ),
  (759597075366046705738050713 / 5142528000000000000000000000 : ℚ),
  (342520061287342815108064853 / 2314137600000000000000000000 : ℚ),
  (169441100272645286472694177 / 1142784000000000000000000000 : ℚ),
  (99425376063045539649623 / 669600000000000000000000 : ℚ),
  (3669425019552120753819799 / 24684134400000000000000000 : ℚ),
  (430378298657213284669986379 / 2892672000000000000000000000 : ℚ),
  (7655492362556686106299897 / 51425280000000000000000000 : ℚ),
  (215370673491281065885241741 / 1446336000000000000000000000 : ℚ),
  (2756730684448769643742343173 / 18513100800000000000000000000 : ℚ),
  (38276985087427331771929741 / 257126400000000000000000000 : ℚ),
  (13771944254042694331159995169 / 92565504000000000000000000000 : ℚ),
  (671893550006879847592757 / 4519800000000000000000000 : ℚ),
  (2262561198054973785076769 / 15237120000000000000000000 : ℚ),
  (13726020145974736770296573 / 92565504000000000000000000 : ℚ),
  (68516501710180411902007259 / 462827520000000000000000000 : ℚ),
  (4748936721185996480439163 / 32140800000000000000000000 : ℚ),
  (2729394065881612174675798121 / 18513100800000000000000000000 : ℚ),
  (212709938082568084851106079 / 1446336000000000000000000000 : ℚ),
  (1508485876707655869457201 / 10285056000000000000000000 : ℚ),
  (211497170658423820677461 / 1446336000000000000000000 : ℚ),
  (539672487286629656475694967 / 3702620160000000000000000000 : ℚ),
  (6224254966982370799271491 / 42854400000000000000000000 : ℚ),
  (6696796310611518849494590421 / 46282752000000000000000000000 : ℚ),
  (20842899864902534675499851 / 144633600000000000000000000 : ℚ),
  (4760580160078397813566787 / 33177600000000000000000000 : ℚ),
  (826332427621723914631400479 / 5785344000000000000000000000 : ℚ),
  (2631478898983192600784637373 / 18513100800000000000000000000 : ℚ),
  (88774166994960810901801 / 627750000000000000000000 : ℚ),
  (651001199328826565611135291 / 4628275200000000000000000000 : ℚ),
  (80916585180053600572947131 / 578534400000000000000000000 : ℚ),
  (476674456437067605996251119 / 3428352000000000000000000000 : ℚ),
  (7994207402461542878535413 / 57853440000000000000000000 : ℚ),
  (6354127949855810957897897707 / 46282752000000000000000000000 : ℚ),
  (7012677852452927643700849 / 51425280000000000000000000 : ℚ),
  (1253446211890621713421384501 / 9256550400000000000000000000 : ℚ),
  (6075790696614501952775297 / 45198000000000000000000000 : ℚ),
  (68606273493959427089884343 / 514252800000000000000000000 : ℚ),
  (1531528636243124465938755821 / 11570688000000000000000000000 : ℚ),
  (270056803613008061123400389 / 2057011200000000000000000000 : ℚ),
  (464897669131502288880451 / 3571200000000000000000000 : ℚ),
  (3981680130290190905916369329 / 30855168000000000000000000000 : ℚ),
  (32881309768057848785614069 / 257126400000000000000000000 : ℚ),
  (1302986420644231555181905283 / 10285056000000000000000000000 : ℚ),
  (4536678090636613846567 / 36158400000000000000000 : ℚ),
  (229967249863161093219727139 / 1851310080000000000000000000 : ℚ),
  (79029958391007255293644273 / 642816000000000000000000000 : ℚ),
  (2251957362891310603639626209 / 18513100800000000000000000000 : ℚ),
  (5800425595415198978758349 / 48211200000000000000000000 : ℚ),
  (81566230352903487908391049 / 685670400000000000000000000 : ℚ),
  (272092366236671608151673331 / 2314137600000000000000000000 : ℚ),
  (3584537878673374244634811699 / 30855168000000000000000000000 : ℚ),
  (115247762126802574404869 / 1004400000000000000000000 : ℚ),
  (10486590574806288597477958397 / 92565504000000000000000000000 : ℚ),
  (6468574691211363636567043 / 57853440000000000000000000 : ℚ),
  (226903462768898736857976227 / 2057011200000000000000000000 : ℚ),
  (2537659943878267138073119 / 23328000000000000000000000 : ℚ),
  (8823191983276494257807611 / 82280448000000000000000000 : ℚ),
  (452808315821891121282629 / 4285440000000000000000000 : ℚ),
  (963317525079521411738102479 / 9256550400000000000000000000 : ℚ),
  (7235467822471895190847 / 70621875000000000000000 : ℚ),
  (1036909486695626272778295437 / 10285056000000000000000000000 : ℚ),
  (14341794432815490623937469 / 144633600000000000000000000 : ℚ),
  (2255848897741703309045633509 / 23141376000000000000000000000 : ℚ),
  (1539264013007332630101091 / 16070400000000000000000000 : ℚ),
  (21767693790198419580423973 / 231413760000000000000000000 : ℚ),
  (14837117246915174036094061 / 160704000000000000000000000 : ℚ),
  (5175000086330128519981049 / 57139200000000000000000000 : ℚ),
  (3210575207965162057297853 / 36158400000000000000000000 : ℚ),
  (322117189532328075120334897 / 3702620160000000000000000000 : ℚ),
  (876122734362358900771517 / 10285056000000000000000000 : ℚ),
  (1543125964053218782241017061 / 18513100800000000000000000000 : ℚ),
  (785889361226332534665403 / 9642240000000000000000000 : ℚ),
  (16381913483879721047172731 / 205701120000000000000000000 : ℚ),
  (179940788842655909511615449 / 2314137600000000000000000000 : ℚ),
  (1404376254944074883587013171 / 18513100800000000000000000000 : ℚ),
  (61890932375758346254313 / 837000000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1674_k0 : checkTariffAt (1674 / 1000) tar1674 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k1 : checkTariffAt (1674 / 1000) tar1674 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k2 : checkTariffAt (1674 / 1000) tar1674 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k3 : checkTariffAt (1674 / 1000) tar1674 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k4 : checkTariffAt (1674 / 1000) tar1674 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k5 : checkTariffAt (1674 / 1000) tar1674 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k6 : checkTariffAt (1674 / 1000) tar1674 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k7 : checkTariffAt (1674 / 1000) tar1674 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k8 : checkTariffAt (1674 / 1000) tar1674 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k9 : checkTariffAt (1674 / 1000) tar1674 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k10 : checkTariffAt (1674 / 1000) tar1674 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k11 : checkTariffAt (1674 / 1000) tar1674 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k12 : checkTariffAt (1674 / 1000) tar1674 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k13 : checkTariffAt (1674 / 1000) tar1674 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k14 : checkTariffAt (1674 / 1000) tar1674 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k15 : checkTariffAt (1674 / 1000) tar1674 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k16 : checkTariffAt (1674 / 1000) tar1674 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k17 : checkTariffAt (1674 / 1000) tar1674 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k18 : checkTariffAt (1674 / 1000) tar1674 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k19 : checkTariffAt (1674 / 1000) tar1674 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k20 : checkTariffAt (1674 / 1000) tar1674 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k21 : checkTariffAt (1674 / 1000) tar1674 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k22 : checkTariffAt (1674 / 1000) tar1674 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k23 : checkTariffAt (1674 / 1000) tar1674 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k24 : checkTariffAt (1674 / 1000) tar1674 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k25 : checkTariffAt (1674 / 1000) tar1674 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k26 : checkTariffAt (1674 / 1000) tar1674 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k27 : checkTariffAt (1674 / 1000) tar1674 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k28 : checkTariffAt (1674 / 1000) tar1674 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k29 : checkTariffAt (1674 / 1000) tar1674 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k30 : checkTariffAt (1674 / 1000) tar1674 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k31 : checkTariffAt (1674 / 1000) tar1674 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k32 : checkTariffAt (1674 / 1000) tar1674 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k33 : checkTariffAt (1674 / 1000) tar1674 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k34 : checkTariffAt (1674 / 1000) tar1674 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k35 : checkTariffAt (1674 / 1000) tar1674 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k36 : checkTariffAt (1674 / 1000) tar1674 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k37 : checkTariffAt (1674 / 1000) tar1674 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k38 : checkTariffAt (1674 / 1000) tar1674 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k39 : checkTariffAt (1674 / 1000) tar1674 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k40 : checkTariffAt (1674 / 1000) tar1674 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k41 : checkTariffAt (1674 / 1000) tar1674 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k42 : checkTariffAt (1674 / 1000) tar1674 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k43 : checkTariffAt (1674 / 1000) tar1674 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k44 : checkTariffAt (1674 / 1000) tar1674 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k45 : checkTariffAt (1674 / 1000) tar1674 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k46 : checkTariffAt (1674 / 1000) tar1674 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k47 : checkTariffAt (1674 / 1000) tar1674 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k48 : checkTariffAt (1674 / 1000) tar1674 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k49 : checkTariffAt (1674 / 1000) tar1674 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k50 : checkTariffAt (1674 / 1000) tar1674 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k51 : checkTariffAt (1674 / 1000) tar1674 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k52 : checkTariffAt (1674 / 1000) tar1674 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k53 : checkTariffAt (1674 / 1000) tar1674 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k54 : checkTariffAt (1674 / 1000) tar1674 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k55 : checkTariffAt (1674 / 1000) tar1674 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k56 : checkTariffAt (1674 / 1000) tar1674 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k57 : checkTariffAt (1674 / 1000) tar1674 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k58 : checkTariffAt (1674 / 1000) tar1674 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k59 : checkTariffAt (1674 / 1000) tar1674 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k60 : checkTariffAt (1674 / 1000) tar1674 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k61 : checkTariffAt (1674 / 1000) tar1674 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k62 : checkTariffAt (1674 / 1000) tar1674 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k63 : checkTariffAt (1674 / 1000) tar1674 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k64 : checkTariffAt (1674 / 1000) tar1674 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k65 : checkTariffAt (1674 / 1000) tar1674 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k66 : checkTariffAt (1674 / 1000) tar1674 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k67 : checkTariffAt (1674 / 1000) tar1674 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k68 : checkTariffAt (1674 / 1000) tar1674 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k69 : checkTariffAt (1674 / 1000) tar1674 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k70 : checkTariffAt (1674 / 1000) tar1674 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k71 : checkTariffAt (1674 / 1000) tar1674 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k72 : checkTariffAt (1674 / 1000) tar1674 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k73 : checkTariffAt (1674 / 1000) tar1674 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k74 : checkTariffAt (1674 / 1000) tar1674 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k75 : checkTariffAt (1674 / 1000) tar1674 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k76 : checkTariffAt (1674 / 1000) tar1674 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k77 : checkTariffAt (1674 / 1000) tar1674 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k78 : checkTariffAt (1674 / 1000) tar1674 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k79 : checkTariffAt (1674 / 1000) tar1674 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k80 : checkTariffAt (1674 / 1000) tar1674 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k81 : checkTariffAt (1674 / 1000) tar1674 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k82 : checkTariffAt (1674 / 1000) tar1674 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k83 : checkTariffAt (1674 / 1000) tar1674 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k84 : checkTariffAt (1674 / 1000) tar1674 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k85 : checkTariffAt (1674 / 1000) tar1674 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k86 : checkTariffAt (1674 / 1000) tar1674 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k87 : checkTariffAt (1674 / 1000) tar1674 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k88 : checkTariffAt (1674 / 1000) tar1674 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k89 : checkTariffAt (1674 / 1000) tar1674 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k90 : checkTariffAt (1674 / 1000) tar1674 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k91 : checkTariffAt (1674 / 1000) tar1674 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k92 : checkTariffAt (1674 / 1000) tar1674 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k93 : checkTariffAt (1674 / 1000) tar1674 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k94 : checkTariffAt (1674 / 1000) tar1674 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k95 : checkTariffAt (1674 / 1000) tar1674 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k96 : checkTariffAt (1674 / 1000) tar1674 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k97 : checkTariffAt (1674 / 1000) tar1674 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k98 : checkTariffAt (1674 / 1000) tar1674 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k99 : checkTariffAt (1674 / 1000) tar1674 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k100 : checkTariffAt (1674 / 1000) tar1674 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k101 : checkTariffAt (1674 / 1000) tar1674 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k102 : checkTariffAt (1674 / 1000) tar1674 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k103 : checkTariffAt (1674 / 1000) tar1674 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k104 : checkTariffAt (1674 / 1000) tar1674 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k105 : checkTariffAt (1674 / 1000) tar1674 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k106 : checkTariffAt (1674 / 1000) tar1674 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k107 : checkTariffAt (1674 / 1000) tar1674 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k108 : checkTariffAt (1674 / 1000) tar1674 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k109 : checkTariffAt (1674 / 1000) tar1674 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k110 : checkTariffAt (1674 / 1000) tar1674 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k111 : checkTariffAt (1674 / 1000) tar1674 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k112 : checkTariffAt (1674 / 1000) tar1674 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k113 : checkTariffAt (1674 / 1000) tar1674 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k114 : checkTariffAt (1674 / 1000) tar1674 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k115 : checkTariffAt (1674 / 1000) tar1674 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k116 : checkTariffAt (1674 / 1000) tar1674 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k117 : checkTariffAt (1674 / 1000) tar1674 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k118 : checkTariffAt (1674 / 1000) tar1674 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k119 : checkTariffAt (1674 / 1000) tar1674 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k120 : checkTariffAt (1674 / 1000) tar1674 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k121 : checkTariffAt (1674 / 1000) tar1674 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k122 : checkTariffAt (1674 / 1000) tar1674 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k123 : checkTariffAt (1674 / 1000) tar1674 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k124 : checkTariffAt (1674 / 1000) tar1674 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k125 : checkTariffAt (1674 / 1000) tar1674 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k126 : checkTariffAt (1674 / 1000) tar1674 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k127 : checkTariffAt (1674 / 1000) tar1674 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k128 : checkTariffAt (1674 / 1000) tar1674 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k129 : checkTariffAt (1674 / 1000) tar1674 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k130 : checkTariffAt (1674 / 1000) tar1674 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k131 : checkTariffAt (1674 / 1000) tar1674 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k132 : checkTariffAt (1674 / 1000) tar1674 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k133 : checkTariffAt (1674 / 1000) tar1674 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k134 : checkTariffAt (1674 / 1000) tar1674 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k135 : checkTariffAt (1674 / 1000) tar1674 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k136 : checkTariffAt (1674 / 1000) tar1674 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k137 : checkTariffAt (1674 / 1000) tar1674 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k138 : checkTariffAt (1674 / 1000) tar1674 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k139 : checkTariffAt (1674 / 1000) tar1674 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k140 : checkTariffAt (1674 / 1000) tar1674 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k141 : checkTariffAt (1674 / 1000) tar1674 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k142 : checkTariffAt (1674 / 1000) tar1674 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k143 : checkTariffAt (1674 / 1000) tar1674 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1674_k144 : checkTariffAt (1674 / 1000) tar1674 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1674_ok : checkTariffs (1674 / 1000) tar1674 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1674_k0
    tar1674_k1)
    tar1674_k2)
    tar1674_k3)
    tar1674_k4)
    tar1674_k5)
    tar1674_k6)
    tar1674_k7)
    tar1674_k8)
    tar1674_k9)
    tar1674_k10)
    tar1674_k11)
    tar1674_k12)
    tar1674_k13)
    tar1674_k14)
    tar1674_k15)
    tar1674_k16)
    tar1674_k17)
    tar1674_k18)
    tar1674_k19)
    tar1674_k20)
    tar1674_k21)
    tar1674_k22)
    tar1674_k23)
    tar1674_k24)
    tar1674_k25)
    tar1674_k26)
    tar1674_k27)
    tar1674_k28)
    tar1674_k29)
    tar1674_k30)
    tar1674_k31)
    tar1674_k32)
    tar1674_k33)
    tar1674_k34)
    tar1674_k35)
    tar1674_k36)
    tar1674_k37)
    tar1674_k38)
    tar1674_k39)
    tar1674_k40)
    tar1674_k41)
    tar1674_k42)
    tar1674_k43)
    tar1674_k44)
    tar1674_k45)
    tar1674_k46)
    tar1674_k47)
    tar1674_k48)
    tar1674_k49)
    tar1674_k50)
    tar1674_k51)
    tar1674_k52)
    tar1674_k53)
    tar1674_k54)
    tar1674_k55)
    tar1674_k56)
    tar1674_k57)
    tar1674_k58)
    tar1674_k59)
    tar1674_k60)
    tar1674_k61)
    tar1674_k62)
    tar1674_k63)
    tar1674_k64)
    tar1674_k65)
    tar1674_k66)
    tar1674_k67)
    tar1674_k68)
    tar1674_k69)
    tar1674_k70)
    tar1674_k71)
    tar1674_k72)
    tar1674_k73)
    tar1674_k74)
    tar1674_k75)
    tar1674_k76)
    tar1674_k77)
    tar1674_k78)
    tar1674_k79)
    tar1674_k80)
    tar1674_k81)
    tar1674_k82)
    tar1674_k83)
    tar1674_k84)
    tar1674_k85)
    tar1674_k86)
    tar1674_k87)
    tar1674_k88)
    tar1674_k89)
    tar1674_k90)
    tar1674_k91)
    tar1674_k92)
    tar1674_k93)
    tar1674_k94)
    tar1674_k95)
    tar1674_k96)
    tar1674_k97)
    tar1674_k98)
    tar1674_k99)
    tar1674_k100)
    tar1674_k101)
    tar1674_k102)
    tar1674_k103)
    tar1674_k104)
    tar1674_k105)
    tar1674_k106)
    tar1674_k107)
    tar1674_k108)
    tar1674_k109)
    tar1674_k110)
    tar1674_k111)
    tar1674_k112)
    tar1674_k113)
    tar1674_k114)
    tar1674_k115)
    tar1674_k116)
    tar1674_k117)
    tar1674_k118)
    tar1674_k119)
    tar1674_k120)
    tar1674_k121)
    tar1674_k122)
    tar1674_k123)
    tar1674_k124)
    tar1674_k125)
    tar1674_k126)
    tar1674_k127)
    tar1674_k128)
    tar1674_k129)
    tar1674_k130)
    tar1674_k131)
    tar1674_k132)
    tar1674_k133)
    tar1674_k134)
    tar1674_k135)
    tar1674_k136)
    tar1674_k137)
    tar1674_k138)
    tar1674_k139)
    tar1674_k140)
    tar1674_k141)
    tar1674_k142)
    tar1674_k143)
    tar1674_k144)

end Selector
