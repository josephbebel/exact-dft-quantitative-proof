-- Tariff table `tar1673`: the values `tariff (κ/144) (1673/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1673_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1673/1000`. -/
def tar1673 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (1715248596795835672085738453 / 416295936000000000000000000000 : ℚ),
  (1021498823721291653293398113 / 124888780800000000000000000000 : ℚ),
  (600799706215582251086537 / 49338777600000000000000000 : ℚ),
  (1257752133358160856146231537 / 78055488000000000000000000000 : ℚ),
  (1664259896016112611572218799 / 83259187200000000000000000000 : ℚ),
  (550507057180238545231161893 / 23127552000000000000000000000 : ℚ),
  (3933090030969301318767746059 / 142730035200000000000000000000 : ℚ),
  (20325747004469122406827373 / 650462400000000000000000000 : ℚ),
  (119506574242600772760781607 / 3426304000000000000000000000 : ℚ),
  (4801875974722378571888635841 / 124888780800000000000000000000 : ℚ),
  (209605481198184904771503087041 / 4995551232000000000000000000000 : ℚ),
  (164085890112792542029543 / 3613680000000000000000000 : ℚ),
  (135420033851127406807735559 / 2775306240000000000000000000 : ℚ),
  (774932029190704879537847483 / 14867712000000000000000000000 : ℚ),
  (355833561472350380285131 / 6424320000000000000000000 : ℚ),
  (35731651212342164626954297 / 609808500000000000000000000 : ℚ),
  (20562020485902872415204237289 / 333036748800000000000000000000 : ℚ),
  (11105853729190468789671413 / 171315200000000000000000000 : ℚ),
  (4237044283046907826429388881 / 62444390400000000000000000000 : ℚ),
  (1105567444050451504858799533 / 15611097600000000000000000000 : ℚ),
  (649561872004858983326011517 / 8810496000000000000000000000 : ℚ),
  (199231430119127669195381051 / 2601849600000000000000000000 : ℚ),
  (9911267924915636360145476753 / 124888780800000000000000000000 : ℚ),
  (29664465620726708802305213 / 361368000000000000000000000 : ℚ),
  (1129114204243340857678624021 / 13321469952000000000000000000 : ℚ),
  (54557553423130924636294261447 / 624443904000000000000000000000 : ℚ),
  (24648030663349662997487853 / 274104320000000000000000000 : ℚ),
  (17175172586116092512350343 / 185846400000000000000000000 : ℚ),
  (59229540045017477179131034397 / 624443904000000000000000000000 : ℚ),
  (224867818633304816986846691 / 2312755200000000000000000000 : ℚ),
  (15540758171870863702001146319 / 156110976000000000000000000000 : ℚ),
  (124171579930314161300957 / 1219617000000000000000000 : ℚ),
  (153962447783535354980925779 / 1480163328000000000000000000 : ℚ),
  (33147180375641077599182883917 / 312221952000000000000000000000 : ℚ),
  (5150503919321278302561126259 / 47576678400000000000000000000 : ℚ),
  (236183390875409512235367 / 2141440000000000000000000 : ℚ),
  (22434132019650787166606426419 / 199822049280000000000000000000 : ℚ),
  (356536441295264607557616959 / 3122219520000000000000000000 : ℚ),
  (3578919725945278168302675317 / 30836736000000000000000000000 : ℚ),
  (19167798241947708295111231 / 162615600000000000000000000 : ℚ),
  (597609025866245822521909202839 / 4995551232000000000000000000000 : ℚ),
  (13362196538494837771825957 / 110131200000000000000000000 : ℚ),
  (15358421591646342157708701073 / 124888780800000000000000000000 : ℚ),
  (9723334565310891858830018953 / 78055488000000000000000000000 : ℚ),
  (86417065318220977794576537 / 685260800000000000000000000 : ℚ),
  (26558308168401100980249624541 / 208147968000000000000000000000 : ℚ),
  (128910391273116971926579240183 / 999110246400000000000000000000 : ℚ),
  (196349249271708608159197 / 1505700000000000000000000 : ℚ),
  (94009171971811982380754279107 / 713650176000000000000000000000 : ℚ),
  (166106788844501516274019991 / 1248887808000000000000000000 : ℚ),
  (24834452040757796606001462857 / 185020416000000000000000000000 : ℚ),
  (66052249919534497091262973 / 487846800000000000000000000 : ℚ),
  (136392672858124769895090758759 / 999110246400000000000000000000 : ℚ),
  (46034868705900002708243 / 334600000000000000000000 : ℚ),
  (46158494203836614149489451909 / 333036748800000000000000000000 : ℚ),
  (48633276151096320622461097 / 348462000000000000000000000 : ℚ),
  (519841771061901676830926027 / 3700408320000000000000000000 : ℚ),
  (2942160187285512888994786447 / 20814796800000000000000000000 : ℚ),
  (236734875172011887447955700601 / 1665183744000000000000000000000 : ℚ),
  (82644301546616886822794171 / 578188800000000000000000000 : ℚ),
  (7973852364039749425993585121 / 55506124800000000000000000000 : ℚ),
  (721006330931874252522446149 / 4995551232000000000000000000 : ℚ),
  (567609247437372043705349 / 3915776000000000000000000 : ℚ),
  (3697774777773465482379389 / 25408687500000000000000000 : ℚ),
  (1080980820187127768497904881 / 7400816640000000000000000000 : ℚ),
  (42365698191100602043023877 / 289094400000000000000000000 : ℚ),
  (3263402959054061193448617029 / 22202449920000000000000000000 : ℚ),
  (2300697490838676548047871423 / 15611097600000000000000000000 : ℚ),
  (13665811290667227763232363609 / 92510208000000000000000000000 : ℚ),
  (528185332149929325353136299 / 3568250880000000000000000000 : ℚ),
  (740742134017206656099690889763 / 4995551232000000000000000000000 : ℚ),
  (397485745045334414876139 / 2676800000000000000000000 : ℚ),
  (148529288426457937722917597443 / 999110246400000000000000000000 : ℚ),
  (92909008325226792622664027449 / 624443904000000000000000000000 : ℚ),
  (1101752110229853616189085263 / 7400816640000000000000000000 : ℚ),
  (3874376440912510213795960073 / 26018496000000000000000000000 : ℚ),
  (2656667467469889823476572549 / 17841254400000000000000000000 : ℚ),
  (688559759782658871997373009 / 4625510400000000000000000000 : ℚ),
  (743215254538526679209962922971 / 4995551232000000000000000000000 : ℚ),
  (1342920042286261458112327 / 9034200000000000000000000 : ℚ),
  (254370375477982674076823617 / 1713152000000000000000000000 : ℚ),
  (771568897512105663572102497 / 5203699200000000000000000000 : ℚ),
  (657306215422292820229352893 / 4440489984000000000000000000 : ℚ),
  (6779432280047563617641657 / 45888000000000000000000000 : ℚ),
  (14728161259074384843972598637 / 99911024640000000000000000000 : ℚ),
  (1224312312183138051904341631 / 8325918720000000000000000000 : ℚ),
  (542648995401181642063088923 / 3700408320000000000000000000 : ℚ),
  (28530327681509350428899413 / 195138720000000000000000000 : ℚ),
  (363995089484858225948407382471 / 2497775616000000000000000000000 : ℚ),
  (12438607206709666961263583 / 85657600000000000000000000 : ℚ),
  (5161904472884428006087802411 / 35682508800000000000000000000 : ℚ),
  (28114585856883478585610777 / 195138720000000000000000000 : ℚ),
  (5308310696433515064097523981 / 37004083200000000000000000000 : ℚ),
  (14861131664487666316784658361 / 104073984000000000000000000000 : ℚ),
  (2366241931909954186385306449 / 16651837440000000000000000000 : ℚ),
  (1596496074027349348134527 / 11292750000000000000000000 : ℚ),
  (15609665713426283839829229451 / 111012249600000000000000000000 : ℚ),
  (249451133112012463886202139 / 1784125440000000000000000000 : ℚ),
  (7619483862740208421183163 / 54820864000000000000000000 : ℚ),
  (28750995073102175848288511 / 208147968000000000000000000 : ℚ),
  (685560455442678642652157306981 / 4995551232000000000000000000000 : ℚ),
  (210165809517910578377893427 / 1541836800000000000000000000 : ℚ),
  (67615621477886138275603388503 / 499555123200000000000000000000 : ℚ),
  (327743875923737883193178297 / 2439234000000000000000000000 : ℚ),
  (234966128510503160003565661 / 1762099200000000000000000000 : ℚ),
  (27536949229595925061940249899 / 208147968000000000000000000000 : ℚ),
  (131098978378530799098584021653 / 999110246400000000000000000000 : ℚ),
  (1393079802638167779294819 / 10707200000000000000000000 : ℚ),
  (644270045797354842132737842961 / 4995551232000000000000000000000 : ℚ),
  (886723732340414900480086213 / 6938265600000000000000000000 : ℚ),
  (2928103830884555908616120917 / 23127552000000000000000000000 : ℚ),
  (9709202172905175449231 / 77436000000000000000000 : ℚ),
  (992179095303757563201932143 / 7992881971200000000000000000 : ℚ),
  (355166696143766302297518439 / 2890944000000000000000000000 : ℚ),
  (60721036456727026169587888883 / 499555123200000000000000000000 : ℚ),
  (1876752604760293102322122513 / 15611097600000000000000000000 : ℚ),
  (162902992838637927137789221 / 1370521600000000000000000000 : ℚ),
  (3667962716528574940101249857 / 31222195200000000000000000000 : ℚ),
  (41417189102380422550022891009 / 356825088000000000000000000000 : ℚ),
  (8285346882110868234472333 / 72273600000000000000000000 : ℚ),
  (565403543465104464289644156973 / 4995551232000000000000000000000 : ℚ),
  (13950091557001241305884302891 / 124888780800000000000000000000 : ℚ),
  (4077669918595037719481468141 / 37004083200000000000000000000 : ℚ),
  (8482043308549907235954020713 / 78055488000000000000000000000 : ℚ),
  (428081240383000190958893729 / 3996440985600000000000000000 : ℚ),
  (12914943586286107406875063 / 122368000000000000000000000 : ℚ),
  (20770678585290187405114615699 / 199822049280000000000000000000 : ℚ),
  (2080018466972421994231907 / 20326950000000000000000000 : ℚ),
  (776229374696385334982317933 / 7709184000000000000000000000 : ℚ),
  (2061261256026539449649842919 / 20814796800000000000000000000 : ℚ),
  (27016965407159569356730626599 / 277530624000000000000000000000 : ℚ),
  (55301677376233516844335999 / 578188800000000000000000000 : ℚ),
  (1340593908998622944066839883 / 14273003520000000000000000000 : ℚ),
  (28781957262747494109298832993 / 312221952000000000000000000000 : ℚ),
  (123928296167780412278173467 / 1370521600000000000000000000 : ℚ),
  (72075460887156536569162421 / 813078000000000000000000000 : ℚ),
  (5784694358125525306959169139 / 66607349760000000000000000000 : ℚ),
  (39331643494184083350022537 / 462551040000000000000000000 : ℚ),
  (207811207722108507472412854963 / 2497775616000000000000000000000 : ℚ),
  (90708890494737895033250857 / 1115078400000000000000000000 : ℚ),
  (2450887267314520358353195679 / 30836736000000000000000000000 : ℚ),
  (9690696871658101316545806409 / 124888780800000000000000000000 : ℚ),
  (12604332261880677257672544073 / 166518374400000000000000000000 : ℚ),
  (61713614660446774977641 / 836500000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1673_k0 : checkTariffAt (1673 / 1000) tar1673 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k1 : checkTariffAt (1673 / 1000) tar1673 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k2 : checkTariffAt (1673 / 1000) tar1673 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k3 : checkTariffAt (1673 / 1000) tar1673 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k4 : checkTariffAt (1673 / 1000) tar1673 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k5 : checkTariffAt (1673 / 1000) tar1673 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k6 : checkTariffAt (1673 / 1000) tar1673 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k7 : checkTariffAt (1673 / 1000) tar1673 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k8 : checkTariffAt (1673 / 1000) tar1673 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k9 : checkTariffAt (1673 / 1000) tar1673 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k10 : checkTariffAt (1673 / 1000) tar1673 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k11 : checkTariffAt (1673 / 1000) tar1673 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k12 : checkTariffAt (1673 / 1000) tar1673 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k13 : checkTariffAt (1673 / 1000) tar1673 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k14 : checkTariffAt (1673 / 1000) tar1673 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k15 : checkTariffAt (1673 / 1000) tar1673 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k16 : checkTariffAt (1673 / 1000) tar1673 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k17 : checkTariffAt (1673 / 1000) tar1673 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k18 : checkTariffAt (1673 / 1000) tar1673 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k19 : checkTariffAt (1673 / 1000) tar1673 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k20 : checkTariffAt (1673 / 1000) tar1673 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k21 : checkTariffAt (1673 / 1000) tar1673 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k22 : checkTariffAt (1673 / 1000) tar1673 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k23 : checkTariffAt (1673 / 1000) tar1673 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k24 : checkTariffAt (1673 / 1000) tar1673 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k25 : checkTariffAt (1673 / 1000) tar1673 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k26 : checkTariffAt (1673 / 1000) tar1673 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k27 : checkTariffAt (1673 / 1000) tar1673 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k28 : checkTariffAt (1673 / 1000) tar1673 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k29 : checkTariffAt (1673 / 1000) tar1673 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k30 : checkTariffAt (1673 / 1000) tar1673 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k31 : checkTariffAt (1673 / 1000) tar1673 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k32 : checkTariffAt (1673 / 1000) tar1673 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k33 : checkTariffAt (1673 / 1000) tar1673 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k34 : checkTariffAt (1673 / 1000) tar1673 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k35 : checkTariffAt (1673 / 1000) tar1673 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k36 : checkTariffAt (1673 / 1000) tar1673 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k37 : checkTariffAt (1673 / 1000) tar1673 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k38 : checkTariffAt (1673 / 1000) tar1673 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k39 : checkTariffAt (1673 / 1000) tar1673 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k40 : checkTariffAt (1673 / 1000) tar1673 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k41 : checkTariffAt (1673 / 1000) tar1673 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k42 : checkTariffAt (1673 / 1000) tar1673 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k43 : checkTariffAt (1673 / 1000) tar1673 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k44 : checkTariffAt (1673 / 1000) tar1673 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k45 : checkTariffAt (1673 / 1000) tar1673 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k46 : checkTariffAt (1673 / 1000) tar1673 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k47 : checkTariffAt (1673 / 1000) tar1673 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k48 : checkTariffAt (1673 / 1000) tar1673 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k49 : checkTariffAt (1673 / 1000) tar1673 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k50 : checkTariffAt (1673 / 1000) tar1673 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k51 : checkTariffAt (1673 / 1000) tar1673 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k52 : checkTariffAt (1673 / 1000) tar1673 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k53 : checkTariffAt (1673 / 1000) tar1673 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k54 : checkTariffAt (1673 / 1000) tar1673 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k55 : checkTariffAt (1673 / 1000) tar1673 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k56 : checkTariffAt (1673 / 1000) tar1673 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k57 : checkTariffAt (1673 / 1000) tar1673 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k58 : checkTariffAt (1673 / 1000) tar1673 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k59 : checkTariffAt (1673 / 1000) tar1673 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k60 : checkTariffAt (1673 / 1000) tar1673 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k61 : checkTariffAt (1673 / 1000) tar1673 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k62 : checkTariffAt (1673 / 1000) tar1673 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k63 : checkTariffAt (1673 / 1000) tar1673 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k64 : checkTariffAt (1673 / 1000) tar1673 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k65 : checkTariffAt (1673 / 1000) tar1673 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k66 : checkTariffAt (1673 / 1000) tar1673 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k67 : checkTariffAt (1673 / 1000) tar1673 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k68 : checkTariffAt (1673 / 1000) tar1673 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k69 : checkTariffAt (1673 / 1000) tar1673 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k70 : checkTariffAt (1673 / 1000) tar1673 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k71 : checkTariffAt (1673 / 1000) tar1673 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k72 : checkTariffAt (1673 / 1000) tar1673 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k73 : checkTariffAt (1673 / 1000) tar1673 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k74 : checkTariffAt (1673 / 1000) tar1673 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k75 : checkTariffAt (1673 / 1000) tar1673 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k76 : checkTariffAt (1673 / 1000) tar1673 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k77 : checkTariffAt (1673 / 1000) tar1673 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k78 : checkTariffAt (1673 / 1000) tar1673 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k79 : checkTariffAt (1673 / 1000) tar1673 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k80 : checkTariffAt (1673 / 1000) tar1673 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k81 : checkTariffAt (1673 / 1000) tar1673 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k82 : checkTariffAt (1673 / 1000) tar1673 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k83 : checkTariffAt (1673 / 1000) tar1673 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k84 : checkTariffAt (1673 / 1000) tar1673 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k85 : checkTariffAt (1673 / 1000) tar1673 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k86 : checkTariffAt (1673 / 1000) tar1673 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k87 : checkTariffAt (1673 / 1000) tar1673 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k88 : checkTariffAt (1673 / 1000) tar1673 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k89 : checkTariffAt (1673 / 1000) tar1673 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k90 : checkTariffAt (1673 / 1000) tar1673 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k91 : checkTariffAt (1673 / 1000) tar1673 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k92 : checkTariffAt (1673 / 1000) tar1673 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k93 : checkTariffAt (1673 / 1000) tar1673 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k94 : checkTariffAt (1673 / 1000) tar1673 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k95 : checkTariffAt (1673 / 1000) tar1673 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k96 : checkTariffAt (1673 / 1000) tar1673 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k97 : checkTariffAt (1673 / 1000) tar1673 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k98 : checkTariffAt (1673 / 1000) tar1673 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k99 : checkTariffAt (1673 / 1000) tar1673 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k100 : checkTariffAt (1673 / 1000) tar1673 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k101 : checkTariffAt (1673 / 1000) tar1673 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k102 : checkTariffAt (1673 / 1000) tar1673 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k103 : checkTariffAt (1673 / 1000) tar1673 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k104 : checkTariffAt (1673 / 1000) tar1673 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k105 : checkTariffAt (1673 / 1000) tar1673 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k106 : checkTariffAt (1673 / 1000) tar1673 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k107 : checkTariffAt (1673 / 1000) tar1673 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k108 : checkTariffAt (1673 / 1000) tar1673 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k109 : checkTariffAt (1673 / 1000) tar1673 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k110 : checkTariffAt (1673 / 1000) tar1673 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k111 : checkTariffAt (1673 / 1000) tar1673 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k112 : checkTariffAt (1673 / 1000) tar1673 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k113 : checkTariffAt (1673 / 1000) tar1673 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k114 : checkTariffAt (1673 / 1000) tar1673 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k115 : checkTariffAt (1673 / 1000) tar1673 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k116 : checkTariffAt (1673 / 1000) tar1673 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k117 : checkTariffAt (1673 / 1000) tar1673 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k118 : checkTariffAt (1673 / 1000) tar1673 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k119 : checkTariffAt (1673 / 1000) tar1673 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k120 : checkTariffAt (1673 / 1000) tar1673 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k121 : checkTariffAt (1673 / 1000) tar1673 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k122 : checkTariffAt (1673 / 1000) tar1673 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k123 : checkTariffAt (1673 / 1000) tar1673 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k124 : checkTariffAt (1673 / 1000) tar1673 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k125 : checkTariffAt (1673 / 1000) tar1673 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k126 : checkTariffAt (1673 / 1000) tar1673 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k127 : checkTariffAt (1673 / 1000) tar1673 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k128 : checkTariffAt (1673 / 1000) tar1673 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k129 : checkTariffAt (1673 / 1000) tar1673 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k130 : checkTariffAt (1673 / 1000) tar1673 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k131 : checkTariffAt (1673 / 1000) tar1673 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k132 : checkTariffAt (1673 / 1000) tar1673 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k133 : checkTariffAt (1673 / 1000) tar1673 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k134 : checkTariffAt (1673 / 1000) tar1673 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k135 : checkTariffAt (1673 / 1000) tar1673 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k136 : checkTariffAt (1673 / 1000) tar1673 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k137 : checkTariffAt (1673 / 1000) tar1673 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k138 : checkTariffAt (1673 / 1000) tar1673 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k139 : checkTariffAt (1673 / 1000) tar1673 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k140 : checkTariffAt (1673 / 1000) tar1673 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k141 : checkTariffAt (1673 / 1000) tar1673 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k142 : checkTariffAt (1673 / 1000) tar1673 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k143 : checkTariffAt (1673 / 1000) tar1673 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1673_k144 : checkTariffAt (1673 / 1000) tar1673 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1673_ok : checkTariffs (1673 / 1000) tar1673 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1673_k0
    tar1673_k1)
    tar1673_k2)
    tar1673_k3)
    tar1673_k4)
    tar1673_k5)
    tar1673_k6)
    tar1673_k7)
    tar1673_k8)
    tar1673_k9)
    tar1673_k10)
    tar1673_k11)
    tar1673_k12)
    tar1673_k13)
    tar1673_k14)
    tar1673_k15)
    tar1673_k16)
    tar1673_k17)
    tar1673_k18)
    tar1673_k19)
    tar1673_k20)
    tar1673_k21)
    tar1673_k22)
    tar1673_k23)
    tar1673_k24)
    tar1673_k25)
    tar1673_k26)
    tar1673_k27)
    tar1673_k28)
    tar1673_k29)
    tar1673_k30)
    tar1673_k31)
    tar1673_k32)
    tar1673_k33)
    tar1673_k34)
    tar1673_k35)
    tar1673_k36)
    tar1673_k37)
    tar1673_k38)
    tar1673_k39)
    tar1673_k40)
    tar1673_k41)
    tar1673_k42)
    tar1673_k43)
    tar1673_k44)
    tar1673_k45)
    tar1673_k46)
    tar1673_k47)
    tar1673_k48)
    tar1673_k49)
    tar1673_k50)
    tar1673_k51)
    tar1673_k52)
    tar1673_k53)
    tar1673_k54)
    tar1673_k55)
    tar1673_k56)
    tar1673_k57)
    tar1673_k58)
    tar1673_k59)
    tar1673_k60)
    tar1673_k61)
    tar1673_k62)
    tar1673_k63)
    tar1673_k64)
    tar1673_k65)
    tar1673_k66)
    tar1673_k67)
    tar1673_k68)
    tar1673_k69)
    tar1673_k70)
    tar1673_k71)
    tar1673_k72)
    tar1673_k73)
    tar1673_k74)
    tar1673_k75)
    tar1673_k76)
    tar1673_k77)
    tar1673_k78)
    tar1673_k79)
    tar1673_k80)
    tar1673_k81)
    tar1673_k82)
    tar1673_k83)
    tar1673_k84)
    tar1673_k85)
    tar1673_k86)
    tar1673_k87)
    tar1673_k88)
    tar1673_k89)
    tar1673_k90)
    tar1673_k91)
    tar1673_k92)
    tar1673_k93)
    tar1673_k94)
    tar1673_k95)
    tar1673_k96)
    tar1673_k97)
    tar1673_k98)
    tar1673_k99)
    tar1673_k100)
    tar1673_k101)
    tar1673_k102)
    tar1673_k103)
    tar1673_k104)
    tar1673_k105)
    tar1673_k106)
    tar1673_k107)
    tar1673_k108)
    tar1673_k109)
    tar1673_k110)
    tar1673_k111)
    tar1673_k112)
    tar1673_k113)
    tar1673_k114)
    tar1673_k115)
    tar1673_k116)
    tar1673_k117)
    tar1673_k118)
    tar1673_k119)
    tar1673_k120)
    tar1673_k121)
    tar1673_k122)
    tar1673_k123)
    tar1673_k124)
    tar1673_k125)
    tar1673_k126)
    tar1673_k127)
    tar1673_k128)
    tar1673_k129)
    tar1673_k130)
    tar1673_k131)
    tar1673_k132)
    tar1673_k133)
    tar1673_k134)
    tar1673_k135)
    tar1673_k136)
    tar1673_k137)
    tar1673_k138)
    tar1673_k139)
    tar1673_k140)
    tar1673_k141)
    tar1673_k142)
    tar1673_k143)
    tar1673_k144)

end Selector
