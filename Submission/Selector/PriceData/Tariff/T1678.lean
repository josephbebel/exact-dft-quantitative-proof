-- Tariff table `tar1678`: the values `tariff (κ/144) (1678/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1678_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1678/1000`. -/
def tar1678 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (190587399085795062395460911 / 46393344000000000000000000000 : ℚ),
  (102154441324160095192921643 / 12526202880000000000000000000 : ℚ),
  (75105027947495894395781567 / 6185779200000000000000000000 : ℚ),
  (104822171854693301810004697 / 6524064000000000000000000000 : ℚ),
  (399467933138005436385168343 / 20041924608000000000000000000 : ℚ),
  (137645739982073919537950069 / 5799168000000000000000000000 : ℚ),
  (2294674282899166937792739421 / 83508019200000000000000000000 : ℚ),
  (20915163227103258031187 / 671200000000000000000000 : ℚ),
  (119531837834607433956375639 / 3436544000000000000000000000 : ℚ),
  (100062752674451401877973949 / 2609625600000000000000000000 : ℚ),
  (52415108300208225984863910313 / 1252620288000000000000000000000 : ℚ),
  (109422107763665658749537 / 2416320000000000000000000 : ℚ),
  (101596954795555475478062963 / 2087700480000000000000000000 : ℚ),
  (8139561144969312668438424911 / 156577536000000000000000000000 : ℚ),
  (42715742838263308753005251 / 773222400000000000000000000 : ℚ),
  (8936445200117933333413717 / 152907750000000000000000000 : ℚ),
  (15428041845321787002342272363 / 250524057600000000000000000000 : ℚ),
  (5555433218547658344913129 / 85913600000000000000000000 : ℚ),
  (169563104510243664692818674439 / 2505240576000000000000000000000 : ℚ),
  (27653249437231592067051053 / 391443840000000000000000000 : ℚ),
  (6824069968339124974037497181 / 92786688000000000000000000000 : ℚ),
  (4784269546499696841376450687 / 62631014400000000000000000000 : ℚ),
  (19834389175107539537127775241 / 250524057600000000000000000000 : ℚ),
  (14841554827683715091137163 / 181224000000000000000000000 : ℚ),
  (4236970425089644778043419413 / 50104811520000000000000000000 : ℚ),
  (4549603417638530934653491897 / 52192512000000000000000000000 : ℚ),
  (15416150203136641789459233 / 171827200000000000000000000 : ℚ),
  (360950849580554551272930967 / 3914438400000000000000000000 : ℚ),
  (1646560464933879827746374521 / 17397504000000000000000000000 : ℚ),
  (37508718803247916224718741 / 386611200000000000000000000 : ℚ),
  (6912901973319269913715856747 / 69590016000000000000000000000 : ℚ),
  (1035681955216121152014103 / 10193850000000000000000000 : ℚ),
  (963152827253431312250377051 / 9278668800000000000000000000 : ℚ),
  (16589454470068691074059770699 / 156577536000000000000000000000 : ℚ),
  (4511163992512827780989964851 / 41754009600000000000000000000 : ℚ),
  (738832091089892037106587 / 6712000000000000000000000 : ℚ),
  (11229008065431061602164438791 / 100209623040000000000000000000 : ℚ),
  (52878389965876630036348961 / 463933440000000000000000000 : ℚ),
  (223937183307083494087763747 / 1933056000000000000000000000 : ℚ),
  (473835750428413390872983 / 4027200000000000000000000 : ℚ),
  (7479186812607830599488471143 / 62631014400000000000000000000 : ℚ),
  (17559866561782798116817381 / 144979200000000000000000000 : ℚ),
  (20504369323884104548437827389 / 167016038400000000000000000000 : ℚ),
  (4868146149991699973471591183 / 39144384000000000000000000000 : ℚ),
  (86535717997959594549319247 / 687308800000000000000000000 : ℚ),
  (664896509104765774087409873 / 5219251200000000000000000000 : ℚ),
  (64549006283806967690558281499 / 501048115200000000000000000000 : ℚ),
  (294964921494144360474377 / 2265300000000000000000000 : ℚ),
  (329538852190883347936206966353 / 2505240576000000000000000000000 : ℚ),
  (462138312925547351343713 / 3479500800000000000000000 : ℚ),
  (4145810263957734138745568809 / 30928896000000000000000000000 : ℚ),
  (117622509364257772186482737 / 869875200000000000000000000 : ℚ),
  (22771134588196283029203675727 / 167016038400000000000000000000 : ℚ),
  (29514237275488626204071269 / 214784000000000000000000000 : ℚ),
  (23120988497829453850821478183 / 167016038400000000000000000000 : ℚ),
  (22737642316484029738367737 / 163101600000000000000000000 : ℚ),
  (162759733146247135030898077 / 1159833600000000000000000000 : ℚ),
  (1473950972712272953734387871 / 10438502400000000000000000000 : ℚ),
  (355812717050473658094437428873 / 2505240576000000000000000000000 : ℚ),
  (690114552387885708432287 / 4832640000000000000000000 : ℚ),
  (89894287874014913156318574337 / 626310144000000000000000000000 : ℚ),
  (361278944445369253586515321 / 2505240576000000000000000000 : ℚ),
  (3982021341531270141471437 / 27492352000000000000000000 : ℚ),
  (823582043014550583208387 / 5663250000000000000000000 : ℚ),
  (4875651055839683471247217783 / 33403207680000000000000000000 : ℚ),
  (849317385057065079194069821 / 5799168000000000000000000000 : ℚ),
  (73604228461067168245462217491 / 501048115200000000000000000000 : ℚ),
  (72074782890293801398917857 / 489304800000000000000000000 : ℚ),
  (85627619760099743979629941 / 579916800000000000000000000 : ℚ),
  (144799766824856843710172747 / 978609600000000000000000000 : ℚ),
  (46419015530368446183073326997 / 313155072000000000000000000000 : ℚ),
  (99640577892746968525251 / 671200000000000000000000 : ℚ),
  (24823427363962351496706963851 / 167016038400000000000000000000 : ℚ),
  (46585994341593769862337921257 / 313155072000000000000000000000 : ℚ),
  (552469766504415341945553881 / 3711467520000000000000000000 : ℚ),
  (582874722400291410715043861 / 3914438400000000000000000000 : ℚ),
  (8290158816003606281966876753 / 55672012800000000000000000000 : ℚ),
  (345342658042719821230083113 / 2319667200000000000000000000 : ℚ),
  (372779602121484156433250564519 / 2505240576000000000000000000000 : ℚ),
  (2273478707337654880441499 / 15290775000000000000000000 : ℚ),
  (510414994777172287762078253 / 3436544000000000000000000000 : ℚ),
  (4644974451580711534692643187 / 31315507200000000000000000000 : ℚ),
  (7420080853107973577389827757 / 50104811520000000000000000000 : ℚ),
  (107150407633033716697741097 / 724896000000000000000000000 : ℚ),
  (24634818255458922404511264937 / 167016038400000000000000000000 : ℚ),
  (46079557282303336364461577599 / 313155072000000000000000000000 : ℚ),
  (90779107013370260725860883 / 618577920000000000000000000 : ℚ),
  (7159767017630249957834981 / 48930480000000000000000000 : ℚ),
  (121803848156727861408222489103 / 835080192000000000000000000000 : ℚ),
  (12488025572903493835391093 / 85913600000000000000000000 : ℚ),
  (120932979298422468733866927791 / 835080192000000000000000000000 : ℚ),
  (564620162218999333625968559 / 3914438400000000000000000000 : ℚ),
  (2665375896083416348980376579 / 18557337600000000000000000000 : ℚ),
  (4477581079585923028036987697 / 31315507200000000000000000000 : ℚ),
  (4753335285032443488610334287 / 33403207680000000000000000000 : ℚ),
  (267279539924798339364463 / 1887750000000000000000000 : ℚ),
  (5880505107559573478548986937 / 41754009600000000000000000000 : ℚ),
  (8771721112325537845043677171 / 62631014400000000000000000000 : ℚ),
  (119624272213879331250861669 / 859136000000000000000000000 : ℚ),
  (54171550303993533748894801 / 391443840000000000000000000 : ℚ),
  (5382663922484020500080257759 / 39144384000000000000000000000 : ℚ),
  (158427359879639989975416277 / 1159833600000000000000000000 : ℚ),
  (33983675124203473349235659209 / 250524057600000000000000000000 : ℚ),
  (24406283355982466445906191 / 181224000000000000000000000 : ℚ),
  (24805276530795047596379971 / 185573376000000000000000000 : ℚ),
  (41534258916548134364040971477 / 313155072000000000000000000000 : ℚ),
  (6592039542850256020512597449 / 50104811520000000000000000000 : ℚ),
  (700565735611356683673421 / 5369600000000000000000000 : ℚ),
  (8100924627630438014802279583 / 62631014400000000000000000000 : ℚ),
  (501790745742951099753671087 / 3914438400000000000000000000 : ℚ),
  (11784600626356825876030052059 / 92786688000000000000000000000 : ℚ),
  (1025886692252962565036209 / 8155080000000000000000000 : ℚ),
  (260042989104262445961733553 / 2087700480000000000000000000 : ℚ),
  (57200515513693808096289667 / 463933440000000000000000000 : ℚ),
  (6792154685499280841152647821 / 55672012800000000000000000000 : ℚ),
  (52490467582273687884381191 / 434937600000000000000000000 : ℚ),
  (82024184577557254089570531 / 687308800000000000000000000 : ℚ),
  (3694338845477774391895867093 / 31315507200000000000000000000 : ℚ),
  (2336423380294979891151508967 / 20041924608000000000000000000 : ℚ),
  (695641778932511536151929 / 6040800000000000000000000 : ℚ),
  (94959657694784020159995424501 / 835080192000000000000000000000 : ℚ),
  (7030027993199634144788488919 / 62631014400000000000000000000 : ℚ),
  (2055288505715682939456654353 / 18557337600000000000000000000 : ℚ),
  (4276068821920539976152484889 / 39144384000000000000000000000 : ℚ),
  (2158523445209911310080708691 / 20041924608000000000000000000 : ℚ),
  (45594301154032610221601191 / 429568000000000000000000000 : ℚ),
  (5238818789586460886193497851 / 50104811520000000000000000000 : ℚ),
  (3148453195900881848721427 / 30581550000000000000000000 : ℚ),
  (522320841237371716996141007 / 5154816000000000000000000000 : ℚ),
  (1248608949331132645787664703 / 12526202880000000000000000000 : ℚ),
  (245543785879817060632411496917 / 2505240576000000000000000000000 : ℚ),
  (3103328569173248612630437 / 32217600000000000000000000 : ℚ),
  (23703582910862384930032440787 / 250524057600000000000000000000 : ℚ),
  (29088461051621901755840276453 / 313155072000000000000000000000 : ℚ),
  (62642333823197053910089429 / 687308800000000000000000000 : ℚ),
  (43731949027188835621426823 / 489304800000000000000000000 : ℚ),
  (4388747906372306483008020061 / 50104811520000000000000000000 : ℚ),
  (9950075983702606907792711 / 115983360000000000000000000 : ℚ),
  (70120399227609743118080991067 / 835080192000000000000000000000 : ℚ),
  (642990439870964210098728293 / 7828876800000000000000000000 : ℚ),
  (827612106249331500038703367 / 10309632000000000000000000000 : ℚ),
  (4910511684021537642017016739 / 62631014400000000000000000000 : ℚ),
  (2129888655384791500445933809 / 27836006400000000000000000000 : ℚ),
  (62598839556401637069383 / 839000000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1678_k0 : checkTariffAt (1678 / 1000) tar1678 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k1 : checkTariffAt (1678 / 1000) tar1678 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k2 : checkTariffAt (1678 / 1000) tar1678 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k3 : checkTariffAt (1678 / 1000) tar1678 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k4 : checkTariffAt (1678 / 1000) tar1678 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k5 : checkTariffAt (1678 / 1000) tar1678 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k6 : checkTariffAt (1678 / 1000) tar1678 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k7 : checkTariffAt (1678 / 1000) tar1678 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k8 : checkTariffAt (1678 / 1000) tar1678 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k9 : checkTariffAt (1678 / 1000) tar1678 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k10 : checkTariffAt (1678 / 1000) tar1678 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k11 : checkTariffAt (1678 / 1000) tar1678 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k12 : checkTariffAt (1678 / 1000) tar1678 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k13 : checkTariffAt (1678 / 1000) tar1678 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k14 : checkTariffAt (1678 / 1000) tar1678 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k15 : checkTariffAt (1678 / 1000) tar1678 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k16 : checkTariffAt (1678 / 1000) tar1678 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k17 : checkTariffAt (1678 / 1000) tar1678 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k18 : checkTariffAt (1678 / 1000) tar1678 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k19 : checkTariffAt (1678 / 1000) tar1678 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k20 : checkTariffAt (1678 / 1000) tar1678 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k21 : checkTariffAt (1678 / 1000) tar1678 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k22 : checkTariffAt (1678 / 1000) tar1678 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k23 : checkTariffAt (1678 / 1000) tar1678 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k24 : checkTariffAt (1678 / 1000) tar1678 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k25 : checkTariffAt (1678 / 1000) tar1678 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k26 : checkTariffAt (1678 / 1000) tar1678 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k27 : checkTariffAt (1678 / 1000) tar1678 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k28 : checkTariffAt (1678 / 1000) tar1678 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k29 : checkTariffAt (1678 / 1000) tar1678 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k30 : checkTariffAt (1678 / 1000) tar1678 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k31 : checkTariffAt (1678 / 1000) tar1678 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k32 : checkTariffAt (1678 / 1000) tar1678 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k33 : checkTariffAt (1678 / 1000) tar1678 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k34 : checkTariffAt (1678 / 1000) tar1678 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k35 : checkTariffAt (1678 / 1000) tar1678 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k36 : checkTariffAt (1678 / 1000) tar1678 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k37 : checkTariffAt (1678 / 1000) tar1678 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k38 : checkTariffAt (1678 / 1000) tar1678 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k39 : checkTariffAt (1678 / 1000) tar1678 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k40 : checkTariffAt (1678 / 1000) tar1678 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k41 : checkTariffAt (1678 / 1000) tar1678 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k42 : checkTariffAt (1678 / 1000) tar1678 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k43 : checkTariffAt (1678 / 1000) tar1678 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k44 : checkTariffAt (1678 / 1000) tar1678 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k45 : checkTariffAt (1678 / 1000) tar1678 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k46 : checkTariffAt (1678 / 1000) tar1678 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k47 : checkTariffAt (1678 / 1000) tar1678 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k48 : checkTariffAt (1678 / 1000) tar1678 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k49 : checkTariffAt (1678 / 1000) tar1678 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k50 : checkTariffAt (1678 / 1000) tar1678 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k51 : checkTariffAt (1678 / 1000) tar1678 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k52 : checkTariffAt (1678 / 1000) tar1678 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k53 : checkTariffAt (1678 / 1000) tar1678 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k54 : checkTariffAt (1678 / 1000) tar1678 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k55 : checkTariffAt (1678 / 1000) tar1678 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k56 : checkTariffAt (1678 / 1000) tar1678 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k57 : checkTariffAt (1678 / 1000) tar1678 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k58 : checkTariffAt (1678 / 1000) tar1678 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k59 : checkTariffAt (1678 / 1000) tar1678 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k60 : checkTariffAt (1678 / 1000) tar1678 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k61 : checkTariffAt (1678 / 1000) tar1678 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k62 : checkTariffAt (1678 / 1000) tar1678 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k63 : checkTariffAt (1678 / 1000) tar1678 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k64 : checkTariffAt (1678 / 1000) tar1678 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k65 : checkTariffAt (1678 / 1000) tar1678 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k66 : checkTariffAt (1678 / 1000) tar1678 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k67 : checkTariffAt (1678 / 1000) tar1678 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k68 : checkTariffAt (1678 / 1000) tar1678 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k69 : checkTariffAt (1678 / 1000) tar1678 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k70 : checkTariffAt (1678 / 1000) tar1678 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k71 : checkTariffAt (1678 / 1000) tar1678 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k72 : checkTariffAt (1678 / 1000) tar1678 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k73 : checkTariffAt (1678 / 1000) tar1678 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k74 : checkTariffAt (1678 / 1000) tar1678 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k75 : checkTariffAt (1678 / 1000) tar1678 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k76 : checkTariffAt (1678 / 1000) tar1678 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k77 : checkTariffAt (1678 / 1000) tar1678 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k78 : checkTariffAt (1678 / 1000) tar1678 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k79 : checkTariffAt (1678 / 1000) tar1678 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k80 : checkTariffAt (1678 / 1000) tar1678 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k81 : checkTariffAt (1678 / 1000) tar1678 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k82 : checkTariffAt (1678 / 1000) tar1678 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k83 : checkTariffAt (1678 / 1000) tar1678 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k84 : checkTariffAt (1678 / 1000) tar1678 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k85 : checkTariffAt (1678 / 1000) tar1678 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k86 : checkTariffAt (1678 / 1000) tar1678 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k87 : checkTariffAt (1678 / 1000) tar1678 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k88 : checkTariffAt (1678 / 1000) tar1678 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k89 : checkTariffAt (1678 / 1000) tar1678 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k90 : checkTariffAt (1678 / 1000) tar1678 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k91 : checkTariffAt (1678 / 1000) tar1678 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k92 : checkTariffAt (1678 / 1000) tar1678 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k93 : checkTariffAt (1678 / 1000) tar1678 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k94 : checkTariffAt (1678 / 1000) tar1678 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k95 : checkTariffAt (1678 / 1000) tar1678 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k96 : checkTariffAt (1678 / 1000) tar1678 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k97 : checkTariffAt (1678 / 1000) tar1678 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k98 : checkTariffAt (1678 / 1000) tar1678 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k99 : checkTariffAt (1678 / 1000) tar1678 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k100 : checkTariffAt (1678 / 1000) tar1678 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k101 : checkTariffAt (1678 / 1000) tar1678 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k102 : checkTariffAt (1678 / 1000) tar1678 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k103 : checkTariffAt (1678 / 1000) tar1678 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k104 : checkTariffAt (1678 / 1000) tar1678 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k105 : checkTariffAt (1678 / 1000) tar1678 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k106 : checkTariffAt (1678 / 1000) tar1678 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k107 : checkTariffAt (1678 / 1000) tar1678 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k108 : checkTariffAt (1678 / 1000) tar1678 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k109 : checkTariffAt (1678 / 1000) tar1678 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k110 : checkTariffAt (1678 / 1000) tar1678 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k111 : checkTariffAt (1678 / 1000) tar1678 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k112 : checkTariffAt (1678 / 1000) tar1678 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k113 : checkTariffAt (1678 / 1000) tar1678 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k114 : checkTariffAt (1678 / 1000) tar1678 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k115 : checkTariffAt (1678 / 1000) tar1678 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k116 : checkTariffAt (1678 / 1000) tar1678 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k117 : checkTariffAt (1678 / 1000) tar1678 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k118 : checkTariffAt (1678 / 1000) tar1678 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k119 : checkTariffAt (1678 / 1000) tar1678 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k120 : checkTariffAt (1678 / 1000) tar1678 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k121 : checkTariffAt (1678 / 1000) tar1678 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k122 : checkTariffAt (1678 / 1000) tar1678 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k123 : checkTariffAt (1678 / 1000) tar1678 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k124 : checkTariffAt (1678 / 1000) tar1678 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k125 : checkTariffAt (1678 / 1000) tar1678 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k126 : checkTariffAt (1678 / 1000) tar1678 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k127 : checkTariffAt (1678 / 1000) tar1678 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k128 : checkTariffAt (1678 / 1000) tar1678 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k129 : checkTariffAt (1678 / 1000) tar1678 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k130 : checkTariffAt (1678 / 1000) tar1678 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k131 : checkTariffAt (1678 / 1000) tar1678 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k132 : checkTariffAt (1678 / 1000) tar1678 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k133 : checkTariffAt (1678 / 1000) tar1678 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k134 : checkTariffAt (1678 / 1000) tar1678 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k135 : checkTariffAt (1678 / 1000) tar1678 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k136 : checkTariffAt (1678 / 1000) tar1678 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k137 : checkTariffAt (1678 / 1000) tar1678 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k138 : checkTariffAt (1678 / 1000) tar1678 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k139 : checkTariffAt (1678 / 1000) tar1678 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k140 : checkTariffAt (1678 / 1000) tar1678 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k141 : checkTariffAt (1678 / 1000) tar1678 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k142 : checkTariffAt (1678 / 1000) tar1678 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k143 : checkTariffAt (1678 / 1000) tar1678 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1678_k144 : checkTariffAt (1678 / 1000) tar1678 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1678_ok : checkTariffs (1678 / 1000) tar1678 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1678_k0
    tar1678_k1)
    tar1678_k2)
    tar1678_k3)
    tar1678_k4)
    tar1678_k5)
    tar1678_k6)
    tar1678_k7)
    tar1678_k8)
    tar1678_k9)
    tar1678_k10)
    tar1678_k11)
    tar1678_k12)
    tar1678_k13)
    tar1678_k14)
    tar1678_k15)
    tar1678_k16)
    tar1678_k17)
    tar1678_k18)
    tar1678_k19)
    tar1678_k20)
    tar1678_k21)
    tar1678_k22)
    tar1678_k23)
    tar1678_k24)
    tar1678_k25)
    tar1678_k26)
    tar1678_k27)
    tar1678_k28)
    tar1678_k29)
    tar1678_k30)
    tar1678_k31)
    tar1678_k32)
    tar1678_k33)
    tar1678_k34)
    tar1678_k35)
    tar1678_k36)
    tar1678_k37)
    tar1678_k38)
    tar1678_k39)
    tar1678_k40)
    tar1678_k41)
    tar1678_k42)
    tar1678_k43)
    tar1678_k44)
    tar1678_k45)
    tar1678_k46)
    tar1678_k47)
    tar1678_k48)
    tar1678_k49)
    tar1678_k50)
    tar1678_k51)
    tar1678_k52)
    tar1678_k53)
    tar1678_k54)
    tar1678_k55)
    tar1678_k56)
    tar1678_k57)
    tar1678_k58)
    tar1678_k59)
    tar1678_k60)
    tar1678_k61)
    tar1678_k62)
    tar1678_k63)
    tar1678_k64)
    tar1678_k65)
    tar1678_k66)
    tar1678_k67)
    tar1678_k68)
    tar1678_k69)
    tar1678_k70)
    tar1678_k71)
    tar1678_k72)
    tar1678_k73)
    tar1678_k74)
    tar1678_k75)
    tar1678_k76)
    tar1678_k77)
    tar1678_k78)
    tar1678_k79)
    tar1678_k80)
    tar1678_k81)
    tar1678_k82)
    tar1678_k83)
    tar1678_k84)
    tar1678_k85)
    tar1678_k86)
    tar1678_k87)
    tar1678_k88)
    tar1678_k89)
    tar1678_k90)
    tar1678_k91)
    tar1678_k92)
    tar1678_k93)
    tar1678_k94)
    tar1678_k95)
    tar1678_k96)
    tar1678_k97)
    tar1678_k98)
    tar1678_k99)
    tar1678_k100)
    tar1678_k101)
    tar1678_k102)
    tar1678_k103)
    tar1678_k104)
    tar1678_k105)
    tar1678_k106)
    tar1678_k107)
    tar1678_k108)
    tar1678_k109)
    tar1678_k110)
    tar1678_k111)
    tar1678_k112)
    tar1678_k113)
    tar1678_k114)
    tar1678_k115)
    tar1678_k116)
    tar1678_k117)
    tar1678_k118)
    tar1678_k119)
    tar1678_k120)
    tar1678_k121)
    tar1678_k122)
    tar1678_k123)
    tar1678_k124)
    tar1678_k125)
    tar1678_k126)
    tar1678_k127)
    tar1678_k128)
    tar1678_k129)
    tar1678_k130)
    tar1678_k131)
    tar1678_k132)
    tar1678_k133)
    tar1678_k134)
    tar1678_k135)
    tar1678_k136)
    tar1678_k137)
    tar1678_k138)
    tar1678_k139)
    tar1678_k140)
    tar1678_k141)
    tar1678_k142)
    tar1678_k143)
    tar1678_k144)

end Selector
