-- Tariff table `tar1670`: the values `tariff (κ/144) (1670/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1670_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1670/1000`. -/
def tar1670 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (171522569058347925626648057 / 41554944000000000000000000000 : ℚ),
  (102147133898397402033170597 / 12466483200000000000000000000 : ℚ),
  (208602527560543342238257 / 17100800000000000000000000 : ℚ),
  (3930260777231805596049503 / 243486000000000000000000000 : ℚ),
  (399394909336358522852358457 / 19946373120000000000000000000 : ℚ),
  (55046129759763926255898893 / 2308608000000000000000000000 : ℚ),
  (55057881411930612444680791 / 1994637312000000000000000000 : ℚ),
  (677448704517010179753823 / 21643200000000000000000000 : ℚ),
  (23898268729427197542760351 / 684032000000000000000000000 : ℚ),
  (480119102657271026740321681 / 12466483200000000000000000000 : ℚ),
  (10478617630704272650244696879 / 249329664000000000000000000000 : ℚ),
  (32811478379804822614099 / 721440000000000000000000 : ℚ),
  (324946484567991433819181377 / 6648791040000000000000000000 : ℚ),
  (1084681796510249188395953413 / 20777472000000000000000000000 : ℚ),
  (40982931099234889739670037 / 738754560000000000000000000 : ℚ),
  (178615665764273639590267 / 3043575000000000000000000 : ℚ),
  (42826613545113155101891309 / 692582400000000000000000000 : ℚ),
  (1110283183351384376667177 / 17100800000000000000000000 : ℚ),
  (2823879001809465381337895929 / 41554944000000000000000000000 : ℚ),
  (1228031473385327251090853 / 17314560000000000000000000 : ℚ),
  (681818705523706510332520351 / 9234432000000000000000000000 : ℚ),
  (7966529157843392806837043 / 103887360000000000000000000 : ℚ),
  (158523122485584240431264197 / 1994637312000000000000000000 : ℚ),
  (988440883704560938669669 / 12024000000000000000000000 : ℚ),
  (338599607272547527154749063 / 3989274624000000000000000000 : ℚ),
  (50495217289823617357607977 / 577152000000000000000000000 : ℚ),
  (2463729475909378245093689 / 27361280000000000000000000 : ℚ),
  (72102904892920548928945433 / 779155200000000000000000000 : ℚ),
  (23680570897314338506693034921 / 249329664000000000000000000000 : ℚ),
  (4495132112318996345001883 / 46172160000000000000000000 : ℚ),
  (24852413316009360599126975983 / 249329664000000000000000000000 : ℚ),
  (25855233239475048832993 / 253631250000000000000000 : ℚ),
  (192346062057952540567832779 / 1846886400000000000000000000 : ℚ),
  (6625611012688383634405409797 / 62332416000000000000000000000 : ℚ),
  (540479362263203490321487843 / 4986593280000000000000000000 : ℚ),
  (1180184958293621397959633 / 10688000000000000000000000 : ℚ),
  (70061673696892716978166007 / 623324160000000000000000000 : ℚ),
  (14251989775436047068967309 / 124664832000000000000000000 : ℚ),
  (13411737728986414897061917 / 115430400000000000000000000 : ℚ),
  (22985047891557539675316919 / 194788800000000000000000000 : ℚ),
  (5971714870594146094849664101 / 49865932800000000000000000000 : ℚ),
  (56078824804473655289597267 / 461721600000000000000000000 : ℚ),
  (12277163400989316196654126793 / 99731865600000000000000000000 : ℚ),
  (971552470530394218704092757 / 7791552000000000000000000000 : ℚ),
  (17269110403606069830148963 / 136806400000000000000000000 : ℚ),
  (3980351294812115568552812419 / 31166208000000000000000000000 : ℚ),
  (6439865621631278321466497531 / 49865932800000000000000000000 : ℚ),
  (58851611777432335035679 / 450900000000000000000000 : ℚ),
  (21915112812669871516470123221 / 166219776000000000000000000000 : ℚ),
  (55316094298903079435920849 / 415549440000000000000000000 : ℚ),
  (124050492510154183441461079 / 923443200000000000000000000 : ℚ),
  (70384756500673388468072047 / 519436800000000000000000000 : ℚ),
  (2725031419170908613331947259 / 19946373120000000000000000000 : ℚ),
  (5886205172115357581669821 / 42752000000000000000000000 : ℚ),
  (13832455313992280954455237661 / 99731865600000000000000000000 : ℚ),
  (1007562225943437994558729 / 7214400000000000000000000 : ℚ),
  (519245552916343558867927021 / 3693772800000000000000000000 : ℚ),
  (1763220078142267058067905827 / 12466483200000000000000000000 : ℚ),
  (23644947993016887184475627753 / 166219776000000000000000000000 : ℚ),
  (4127109739463061837186371 / 28857600000000000000000000 : ℚ),
  (7167382573271712844429428901 / 49865932800000000000000000000 : ℚ),
  (14401427885861724416794073 / 99731865600000000000000000 : ℚ),
  (793597651227449949996219 / 5472256000000000000000000 : ℚ),
  (886259220011493078658649 / 6087150000000000000000000 : ℚ),
  (14572927740684114338707576819 / 99731865600000000000000000000 : ℚ),
  (7520949453817057107681691 / 51302400000000000000000000 : ℚ),
  (14663903796868170909887702593 / 99731865600000000000000000000 : ℚ),
  (25525175151998131984464227 / 173145600000000000000000000 : ℚ),
  (545798377664948324895941671 / 3693772800000000000000000000 : ℚ),
  (36915272790004606697911337 / 249329664000000000000000000 : ℚ),
  (14791199228510936386109814913 / 99731865600000000000000000000 : ℚ),
  (19841856218910318602489 / 133600000000000000000000 : ℚ),
  (17162210956595346361018993 / 115430400000000000000000000 : ℚ),
  (103056189053703427948032847 / 692582400000000000000000000 : ℚ),
  (13747897607616703838295341 / 92344320000000000000000000 : ℚ),
  (580121297917802320145051987 / 3895776000000000000000000000 : ℚ),
  (3712564791385048247202744077 / 24932966400000000000000000000 : ℚ),
  (34363962640145193540519443 / 230860800000000000000000000 : ℚ),
  (3090846676388127810789554119 / 20777472000000000000000000000 : ℚ),
  (3618846815456278064169629 / 24348600000000000000000000 : ℚ),
  (6346652224129224884430547 / 42752000000000000000000000 : ℚ),
  (616005262541969675024764117 / 4155494400000000000000000000 : ℚ),
  (2459800933239572789900797837 / 16621977600000000000000000000 : ℚ),
  (426202237510203229072861 / 2885760000000000000000000 : ℚ),
  (229631229098692369275746381 / 1558310400000000000000000000 : ℚ),
  (2290530440140576355634518699 / 15583104000000000000000000000 : ℚ),
  (108285770666432744474382139 / 738754560000000000000000000 : ℚ),
  (1897655286872055717198469 / 12985920000000000000000000 : ℚ),
  (36314191983965992947094644101 / 249329664000000000000000000000 : ℚ),
  (620442082715627033915649 / 4275200000000000000000000 : ℚ),
  (2883604446585503496644149963 / 19946373120000000000000000000 : ℚ),
  (56088929925601828804879823 / 389577600000000000000000000 : ℚ),
  (10589589377107864157588467 / 73875456000000000000000000 : ℚ),
  (8893501420902553089738032621 / 62332416000000000000000000000 : ℚ),
  (4719925706562094475108596469 / 33243955200000000000000000000 : ℚ),
  (6368684613729204836527 / 45090000000000000000000 : ℚ),
  (2801969235310160919228345629 / 19946373120000000000000000000 : ℚ),
  (1741227825564669504648527489 / 12466483200000000000000000000 : ℚ),
  (2967781568514064593143511 / 21376000000000000000000000 : ℚ),
  (530858965430964235727173 / 3847680000000000000000000 : ℚ),
  (949306360535254696455600539 / 6925824000000000000000000000 : ℚ),
  (31428157702653390147569807 / 230860800000000000000000000 : ℚ),
  (13480762729015926822889969291 / 99731865600000000000000000000 : ℚ),
  (130678203587875364741127253 / 973944000000000000000000000 : ℚ),
  (20492377534721845711033579 / 153907200000000000000000000 : ℚ),
  (914836178996311725807656351 / 6925824000000000000000000000 : ℚ),
  (1633153676788557818237106583 / 12466483200000000000000000000 : ℚ),
  (138823154667342670507247 / 1068800000000000000000000 : ℚ),
  (21399319173901900016002667861 / 166219776000000000000000000000 : ℚ),
  (1590305666495050482665759449 / 12466483200000000000000000000 : ℚ),
  (12965501647488451849783373 / 102604800000000000000000000 : ℚ),
  (304680129374676393923191 / 2434860000000000000000000 : ℚ),
  (823611765646499494286314381 / 6648791040000000000000000000 : ℚ),
  (94335974428327733031526429 / 769536000000000000000000000 : ℚ),
  (503959787334663793753172419 / 4155494400000000000000000000 : ℚ),
  (25958102365243443629077741 / 216432000000000000000000000 : ℚ),
  (16221340769117692102395517 / 136806400000000000000000000 : ℚ),
  (1460833177073604383818065031 / 12466483200000000000000000000 : ℚ),
  (57727281889069748641713262583 / 498659328000000000000000000000 : ℚ),
  (824780741718230047298839 / 7214400000000000000000000 : ℚ),
  (56278208594632044744335714723 / 498659328000000000000000000000 : ℚ),
  (462796373859954200317392103 / 4155494400000000000000000000 : ℚ),
  (15029109648646018326023191 / 136806400000000000000000000 : ℚ),
  (843984659368862116495111211 / 7791552000000000000000000000 : ℚ),
  (425899958548572114467143919 / 3989274624000000000000000000 : ℚ),
  (224831631757982370805331 / 2137600000000000000000000 : ℚ),
  (645611132476469021224859207 / 6233241600000000000000000000 : ℚ),
  (155145826022024532922169 / 1521787500000000000000000 : ℚ),
  (205830411663941278708256129 / 2052096000000000000000000000 : ℚ),
  (20493705403752440669578601 / 207774720000000000000000000 : ℚ),
  (1933707090640618164645388687 / 19946373120000000000000000000 : ℚ),
  (1374141383589126158060267 / 14428800000000000000000000 : ℚ),
  (2878272975487292048103427 / 30781440000000000000000000 : ℚ),
  (476624444642828856297726241 / 5194368000000000000000000000 : ℚ),
  (12311187982606892024544571 / 136806400000000000000000000 : ℚ),
  (85904692044806865117878449 / 973944000000000000000000000 : ℚ),
  (574438556242667214543223093 / 6648791040000000000000000000 : ℚ),
  (3904956115899678732631169 / 46172160000000000000000000 : ℚ),
  (41255282038609993419226734569 / 498659328000000000000000000000 : ℚ),
  (12602604815558793981773519 / 155831040000000000000000000 : ℚ),
  (243165808056060142360427639 / 3078144000000000000000000000 : ℚ),
  (961225806573748702178359423 / 12466483200000000000000000000 : ℚ),
  (55551144013878392385123553 / 738754560000000000000000000 : ℚ),
  (12236168193350101798453 / 167000000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1670_k0 : checkTariffAt (1670 / 1000) tar1670 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k1 : checkTariffAt (1670 / 1000) tar1670 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k2 : checkTariffAt (1670 / 1000) tar1670 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k3 : checkTariffAt (1670 / 1000) tar1670 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k4 : checkTariffAt (1670 / 1000) tar1670 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k5 : checkTariffAt (1670 / 1000) tar1670 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k6 : checkTariffAt (1670 / 1000) tar1670 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k7 : checkTariffAt (1670 / 1000) tar1670 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k8 : checkTariffAt (1670 / 1000) tar1670 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k9 : checkTariffAt (1670 / 1000) tar1670 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k10 : checkTariffAt (1670 / 1000) tar1670 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k11 : checkTariffAt (1670 / 1000) tar1670 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k12 : checkTariffAt (1670 / 1000) tar1670 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k13 : checkTariffAt (1670 / 1000) tar1670 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k14 : checkTariffAt (1670 / 1000) tar1670 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k15 : checkTariffAt (1670 / 1000) tar1670 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k16 : checkTariffAt (1670 / 1000) tar1670 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k17 : checkTariffAt (1670 / 1000) tar1670 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k18 : checkTariffAt (1670 / 1000) tar1670 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k19 : checkTariffAt (1670 / 1000) tar1670 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k20 : checkTariffAt (1670 / 1000) tar1670 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k21 : checkTariffAt (1670 / 1000) tar1670 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k22 : checkTariffAt (1670 / 1000) tar1670 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k23 : checkTariffAt (1670 / 1000) tar1670 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k24 : checkTariffAt (1670 / 1000) tar1670 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k25 : checkTariffAt (1670 / 1000) tar1670 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k26 : checkTariffAt (1670 / 1000) tar1670 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k27 : checkTariffAt (1670 / 1000) tar1670 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k28 : checkTariffAt (1670 / 1000) tar1670 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k29 : checkTariffAt (1670 / 1000) tar1670 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k30 : checkTariffAt (1670 / 1000) tar1670 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k31 : checkTariffAt (1670 / 1000) tar1670 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k32 : checkTariffAt (1670 / 1000) tar1670 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k33 : checkTariffAt (1670 / 1000) tar1670 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k34 : checkTariffAt (1670 / 1000) tar1670 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k35 : checkTariffAt (1670 / 1000) tar1670 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k36 : checkTariffAt (1670 / 1000) tar1670 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k37 : checkTariffAt (1670 / 1000) tar1670 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k38 : checkTariffAt (1670 / 1000) tar1670 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k39 : checkTariffAt (1670 / 1000) tar1670 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k40 : checkTariffAt (1670 / 1000) tar1670 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k41 : checkTariffAt (1670 / 1000) tar1670 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k42 : checkTariffAt (1670 / 1000) tar1670 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k43 : checkTariffAt (1670 / 1000) tar1670 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k44 : checkTariffAt (1670 / 1000) tar1670 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k45 : checkTariffAt (1670 / 1000) tar1670 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k46 : checkTariffAt (1670 / 1000) tar1670 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k47 : checkTariffAt (1670 / 1000) tar1670 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k48 : checkTariffAt (1670 / 1000) tar1670 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k49 : checkTariffAt (1670 / 1000) tar1670 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k50 : checkTariffAt (1670 / 1000) tar1670 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k51 : checkTariffAt (1670 / 1000) tar1670 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k52 : checkTariffAt (1670 / 1000) tar1670 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k53 : checkTariffAt (1670 / 1000) tar1670 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k54 : checkTariffAt (1670 / 1000) tar1670 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k55 : checkTariffAt (1670 / 1000) tar1670 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k56 : checkTariffAt (1670 / 1000) tar1670 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k57 : checkTariffAt (1670 / 1000) tar1670 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k58 : checkTariffAt (1670 / 1000) tar1670 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k59 : checkTariffAt (1670 / 1000) tar1670 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k60 : checkTariffAt (1670 / 1000) tar1670 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k61 : checkTariffAt (1670 / 1000) tar1670 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k62 : checkTariffAt (1670 / 1000) tar1670 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k63 : checkTariffAt (1670 / 1000) tar1670 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k64 : checkTariffAt (1670 / 1000) tar1670 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k65 : checkTariffAt (1670 / 1000) tar1670 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k66 : checkTariffAt (1670 / 1000) tar1670 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k67 : checkTariffAt (1670 / 1000) tar1670 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k68 : checkTariffAt (1670 / 1000) tar1670 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k69 : checkTariffAt (1670 / 1000) tar1670 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k70 : checkTariffAt (1670 / 1000) tar1670 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k71 : checkTariffAt (1670 / 1000) tar1670 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k72 : checkTariffAt (1670 / 1000) tar1670 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k73 : checkTariffAt (1670 / 1000) tar1670 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k74 : checkTariffAt (1670 / 1000) tar1670 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k75 : checkTariffAt (1670 / 1000) tar1670 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k76 : checkTariffAt (1670 / 1000) tar1670 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k77 : checkTariffAt (1670 / 1000) tar1670 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k78 : checkTariffAt (1670 / 1000) tar1670 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k79 : checkTariffAt (1670 / 1000) tar1670 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k80 : checkTariffAt (1670 / 1000) tar1670 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k81 : checkTariffAt (1670 / 1000) tar1670 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k82 : checkTariffAt (1670 / 1000) tar1670 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k83 : checkTariffAt (1670 / 1000) tar1670 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k84 : checkTariffAt (1670 / 1000) tar1670 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k85 : checkTariffAt (1670 / 1000) tar1670 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k86 : checkTariffAt (1670 / 1000) tar1670 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k87 : checkTariffAt (1670 / 1000) tar1670 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k88 : checkTariffAt (1670 / 1000) tar1670 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k89 : checkTariffAt (1670 / 1000) tar1670 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k90 : checkTariffAt (1670 / 1000) tar1670 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k91 : checkTariffAt (1670 / 1000) tar1670 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k92 : checkTariffAt (1670 / 1000) tar1670 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k93 : checkTariffAt (1670 / 1000) tar1670 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k94 : checkTariffAt (1670 / 1000) tar1670 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k95 : checkTariffAt (1670 / 1000) tar1670 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k96 : checkTariffAt (1670 / 1000) tar1670 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k97 : checkTariffAt (1670 / 1000) tar1670 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k98 : checkTariffAt (1670 / 1000) tar1670 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k99 : checkTariffAt (1670 / 1000) tar1670 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k100 : checkTariffAt (1670 / 1000) tar1670 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k101 : checkTariffAt (1670 / 1000) tar1670 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k102 : checkTariffAt (1670 / 1000) tar1670 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k103 : checkTariffAt (1670 / 1000) tar1670 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k104 : checkTariffAt (1670 / 1000) tar1670 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k105 : checkTariffAt (1670 / 1000) tar1670 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k106 : checkTariffAt (1670 / 1000) tar1670 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k107 : checkTariffAt (1670 / 1000) tar1670 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k108 : checkTariffAt (1670 / 1000) tar1670 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k109 : checkTariffAt (1670 / 1000) tar1670 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k110 : checkTariffAt (1670 / 1000) tar1670 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k111 : checkTariffAt (1670 / 1000) tar1670 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k112 : checkTariffAt (1670 / 1000) tar1670 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k113 : checkTariffAt (1670 / 1000) tar1670 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k114 : checkTariffAt (1670 / 1000) tar1670 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k115 : checkTariffAt (1670 / 1000) tar1670 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k116 : checkTariffAt (1670 / 1000) tar1670 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k117 : checkTariffAt (1670 / 1000) tar1670 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k118 : checkTariffAt (1670 / 1000) tar1670 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k119 : checkTariffAt (1670 / 1000) tar1670 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k120 : checkTariffAt (1670 / 1000) tar1670 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k121 : checkTariffAt (1670 / 1000) tar1670 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k122 : checkTariffAt (1670 / 1000) tar1670 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k123 : checkTariffAt (1670 / 1000) tar1670 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k124 : checkTariffAt (1670 / 1000) tar1670 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k125 : checkTariffAt (1670 / 1000) tar1670 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k126 : checkTariffAt (1670 / 1000) tar1670 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k127 : checkTariffAt (1670 / 1000) tar1670 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k128 : checkTariffAt (1670 / 1000) tar1670 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k129 : checkTariffAt (1670 / 1000) tar1670 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k130 : checkTariffAt (1670 / 1000) tar1670 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k131 : checkTariffAt (1670 / 1000) tar1670 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k132 : checkTariffAt (1670 / 1000) tar1670 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k133 : checkTariffAt (1670 / 1000) tar1670 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k134 : checkTariffAt (1670 / 1000) tar1670 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k135 : checkTariffAt (1670 / 1000) tar1670 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k136 : checkTariffAt (1670 / 1000) tar1670 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k137 : checkTariffAt (1670 / 1000) tar1670 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k138 : checkTariffAt (1670 / 1000) tar1670 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k139 : checkTariffAt (1670 / 1000) tar1670 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k140 : checkTariffAt (1670 / 1000) tar1670 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k141 : checkTariffAt (1670 / 1000) tar1670 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k142 : checkTariffAt (1670 / 1000) tar1670 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k143 : checkTariffAt (1670 / 1000) tar1670 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1670_k144 : checkTariffAt (1670 / 1000) tar1670 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1670_ok : checkTariffs (1670 / 1000) tar1670 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1670_k0
    tar1670_k1)
    tar1670_k2)
    tar1670_k3)
    tar1670_k4)
    tar1670_k5)
    tar1670_k6)
    tar1670_k7)
    tar1670_k8)
    tar1670_k9)
    tar1670_k10)
    tar1670_k11)
    tar1670_k12)
    tar1670_k13)
    tar1670_k14)
    tar1670_k15)
    tar1670_k16)
    tar1670_k17)
    tar1670_k18)
    tar1670_k19)
    tar1670_k20)
    tar1670_k21)
    tar1670_k22)
    tar1670_k23)
    tar1670_k24)
    tar1670_k25)
    tar1670_k26)
    tar1670_k27)
    tar1670_k28)
    tar1670_k29)
    tar1670_k30)
    tar1670_k31)
    tar1670_k32)
    tar1670_k33)
    tar1670_k34)
    tar1670_k35)
    tar1670_k36)
    tar1670_k37)
    tar1670_k38)
    tar1670_k39)
    tar1670_k40)
    tar1670_k41)
    tar1670_k42)
    tar1670_k43)
    tar1670_k44)
    tar1670_k45)
    tar1670_k46)
    tar1670_k47)
    tar1670_k48)
    tar1670_k49)
    tar1670_k50)
    tar1670_k51)
    tar1670_k52)
    tar1670_k53)
    tar1670_k54)
    tar1670_k55)
    tar1670_k56)
    tar1670_k57)
    tar1670_k58)
    tar1670_k59)
    tar1670_k60)
    tar1670_k61)
    tar1670_k62)
    tar1670_k63)
    tar1670_k64)
    tar1670_k65)
    tar1670_k66)
    tar1670_k67)
    tar1670_k68)
    tar1670_k69)
    tar1670_k70)
    tar1670_k71)
    tar1670_k72)
    tar1670_k73)
    tar1670_k74)
    tar1670_k75)
    tar1670_k76)
    tar1670_k77)
    tar1670_k78)
    tar1670_k79)
    tar1670_k80)
    tar1670_k81)
    tar1670_k82)
    tar1670_k83)
    tar1670_k84)
    tar1670_k85)
    tar1670_k86)
    tar1670_k87)
    tar1670_k88)
    tar1670_k89)
    tar1670_k90)
    tar1670_k91)
    tar1670_k92)
    tar1670_k93)
    tar1670_k94)
    tar1670_k95)
    tar1670_k96)
    tar1670_k97)
    tar1670_k98)
    tar1670_k99)
    tar1670_k100)
    tar1670_k101)
    tar1670_k102)
    tar1670_k103)
    tar1670_k104)
    tar1670_k105)
    tar1670_k106)
    tar1670_k107)
    tar1670_k108)
    tar1670_k109)
    tar1670_k110)
    tar1670_k111)
    tar1670_k112)
    tar1670_k113)
    tar1670_k114)
    tar1670_k115)
    tar1670_k116)
    tar1670_k117)
    tar1670_k118)
    tar1670_k119)
    tar1670_k120)
    tar1670_k121)
    tar1670_k122)
    tar1670_k123)
    tar1670_k124)
    tar1670_k125)
    tar1670_k126)
    tar1670_k127)
    tar1670_k128)
    tar1670_k129)
    tar1670_k130)
    tar1670_k131)
    tar1670_k132)
    tar1670_k133)
    tar1670_k134)
    tar1670_k135)
    tar1670_k136)
    tar1670_k137)
    tar1670_k138)
    tar1670_k139)
    tar1670_k140)
    tar1670_k141)
    tar1670_k142)
    tar1670_k143)
    tar1670_k144)

end Selector
