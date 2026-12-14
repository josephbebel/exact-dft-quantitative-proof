-- Tariff table `tar1659`: the values `tariff (κ/144) (1659/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1659_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1659/1000`. -/
def tar1659 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (1715140992394226770401723911 / 412812288000000000000000000000 : ℚ),
  (21278535652056834023788813 / 2580076800000000000000000000 : ℚ),
  (8342846647976216468257601 / 679526400000000000000000000 : ℚ),
  (8732149172007721899036971 / 537516000000000000000000000 : ℚ),
  (6654889208818311665080007981 / 330249830400000000000000000000 : ℚ),
  (36686139872042506610868259 / 1528934400000000000000000000 : ℚ),
  (1310428384207691829291755479 / 47178547200000000000000000000 : ℚ),
  (20315009020900390572217213 / 645019200000000000000000000 : ℚ),
  (238870055995504012571614441 / 6795264000000000000000000000 : ℚ),
  (1599552806414605024908948203 / 41281228800000000000000000000 : ℚ),
  (69816619918319207538923779753 / 1651249152000000000000000000000 : ℚ),
  (54650673474989502377687 / 1194480000000000000000000 : ℚ),
  (5637478016029682826239303 / 114670080000000000000000000 : ℚ),
  (1548367294093012641883015337 / 29486592000000000000000000000 : ℚ),
  (170622093958587651087634853 / 3057868800000000000000000000 : ℚ),
  (2379442580007556335442123 / 40313700000000000000000000 : ℚ),
  (3422896382139801277639832737 / 55041638400000000000000000000 : ℚ),
  (2218331788313357108362651 / 33976320000000000000000000 : ℚ),
  (112834305364452628282262204927 / 1651249152000000000000000000000 : ℚ),
  (367991508078322703632295411 / 5160153600000000000000000000 : ℚ),
  (12010593674269489136301309 / 161792000000000000000000000 : ℚ),
  (636515448873597253253268527 / 8256245760000000000000000000 : ℚ),
  (13192648228909906675556103853 / 165124915200000000000000000000 : ℚ),
  (1974111637755974896793951 / 23889600000000000000000000 : ℚ),
  (352189360282867432125716977 / 4128122880000000000000000000 : ℚ),
  (9075140591421860072673879341 / 103203072000000000000000000000 : ℚ),
  (819920155725825150253941 / 9060352000000000000000000 : ℚ),
  (11425646468572392227148503 / 122860800000000000000000000 : ℚ),
  (13132777431985387169526149717 / 137604096000000000000000000000 : ℚ),
  (74781824533103712702918217 / 764467200000000000000000000 : ℚ),
  (82683652944124751934656936941 / 825624576000000000000000000000 : ℚ),
  (688107978871794370544189 / 6718950000000000000000000 : ℚ),
  (213278367796797026138176331 / 2038579200000000000000000000 : ℚ),
  (54415402356209834900346403 / 509644800000000000000000000 : ℚ),
  (570670219875189010758795409 / 5242060800000000000000000000 : ℚ),
  (11774791691389810382133487 / 106176000000000000000000000 : ℚ),
  (621292242597123077216022823 / 5504163840000000000000000000 : ℚ),
  (47389978053199124706776843 / 412812288000000000000000000 : ℚ),
  (7134768305782344054916399579 / 61157376000000000000000000000 : ℚ),
  (19103969149053679588078807 / 161254800000000000000000000 : ℚ),
  (198518096288779922053102902713 / 1651249152000000000000000000000 : ℚ),
  (13002722662623858007627 / 106650000000000000000000 : ℚ),
  (20402964199674072342690787823 / 165124915200000000000000000000 : ℚ),
  (3228886717289646574780969139 / 25800768000000000000000000000 : ℚ),
  (8608125044768111089538321 / 67952640000000000000000000 : ℚ),
  (6613007394678713723975978701 / 51601536000000000000000000000 : ℚ),
  (4754792906708008753379219693 / 36694425600000000000000000000 : ℚ),
  (195517140338972950933051 / 1493100000000000000000000 : ℚ),
  (311998134648670579558031347 / 2358927360000000000000000000 : ℚ),
  (61245382244299810546917527 / 458680320000000000000000000 : ℚ),
  (549335626422287842329781681 / 4077158400000000000000000000 : ℚ),
  (701224770693652201904862191 / 5160153600000000000000000000 : ℚ),
  (22621695125340723357705587293 / 165124915200000000000000000000 : ℚ),
  (39087206910454182119786693 / 283136000000000000000000000 : ℚ),
  (45922287910911592323152852351 / 330249830400000000000000000000 : ℚ),
  (16125983444962899125902231 / 115182000000000000000000000 : ℚ),
  (430868842498396322670846871 / 3057868800000000000000000000 : ℚ),
  (162550889689754412427137743 / 1146700800000000000000000000 : ℚ),
  (117697517830843020179080165013 / 825624576000000000000000000000 : ℚ),
  (13694158696499153757869827 / 95558400000000000000000000 : ℚ),
  (14862124375281814613918222963 / 103203072000000000000000000000 : ℚ),
  (4976509434544859578445173 / 34401024000000000000000000 : ℚ),
  (1128141515045630423382113 / 7766016000000000000000000 : ℚ),
  (1469668845979207894343213 / 10078425000000000000000000 : ℚ),
  (5369588064191973491485668607 / 36694425600000000000000000000 : ℚ),
  (124688528326657127974015783 / 849408000000000000000000000 : ℚ),
  (12154015408763015477655319363 / 82562457600000000000000000000 : ℚ),
  (15230596868862783546905581 / 103203072000000000000000000 : ℚ),
  (9045292130021990247310120981 / 61157376000000000000000000000 : ℚ),
  (873860670164542864262128337 / 5897318400000000000000000000 : ℚ),
  (122532260069291350929237913373 / 825624576000000000000000000000 : ℚ),
  (394441483109512445613809 / 2654400000000000000000000 : ℚ),
  (12280528814963636736014449151 / 82562457600000000000000000000 : ℚ),
  (2560150560905360246219527909 / 17200512000000000000000000000 : ℚ),
  (20235923550548584296498601 / 135905280000000000000000000 : ℚ),
  (3841989236146256986452088837 / 25800768000000000000000000000 : ℚ),
  (585327759000316647026697151 / 3931545600000000000000000000 : ℚ),
  (18959737735317412114211453 / 127411200000000000000000000 : ℚ),
  (621593991283803806237114021 / 4180377600000000000000000000 : ℚ),
  (5988101208311586428845861 / 40313700000000000000000000 : ℚ),
  (336005335301546718548196419 / 2265088000000000000000000000 : ℚ),
  (6113902779655245368176944389 / 41281228800000000000000000000 : ℚ),
  (390556775380271891452028837 / 2641998643200000000000000000 : ℚ),
  (20136756323173779388526177 / 136512000000000000000000000 : ℚ),
  (48597093264922872440687702081 / 330249830400000000000000000000 : ℚ),
  (30291558281499235821132422347 / 206406144000000000000000000000 : ℚ),
  (357949482723956726765967437 / 2446295040000000000000000000 : ℚ),
  (2090594331269569424427343 / 14333760000000000000000000 : ℚ),
  (13333047870266265050527759801 / 91736064000000000000000000000 : ℚ),
  (24597919960336769168675533 / 169881600000000000000000000 : ℚ),
  (34018274995882797325527382381 / 235892736000000000000000000000 : ℚ),
  (370474980084600080421278191 / 2580076800000000000000000000 : ℚ),
  (437075305952605683044526893 / 3057868800000000000000000000 : ℚ),
  (4893305306450674599421675843 / 34401024000000000000000000000 : ℚ),
  (23367865098267614295329695447 / 165124915200000000000000000000 : ℚ),
  (26270135785523446640749 / 186637500000000000000000 : ℚ),
  (120368458882419668446363147 / 860025600000000000000000000 : ℚ),
  (205122876087188229176594483 / 1474329600000000000000000000 : ℚ),
  (187911589028102296319628721 / 1359052800000000000000000000 : ℚ),
  (23628438528282989372365613 / 172005120000000000000000000 : ℚ),
  (75099866004560384404202996479 / 550416384000000000000000000000 : ℚ),
  (207141697140058999352073997 / 1528934400000000000000000000 : ℚ),
  (888296003649963365654851111 / 6604996608000000000000000000 : ℚ),
  (215217955864279423403028991 / 1612548000000000000000000000 : ℚ),
  (231366427224561286556693057 / 1747353600000000000000000000 : ℚ),
  (903537262841650218168627833 / 6880204800000000000000000000 : ℚ),
  (298620658963539729271670867 / 2293401600000000000000000000 : ℚ),
  (913562009296024110838717 / 7078400000000000000000000 : ℚ),
  (14078415467724778773371508913 / 110083276800000000000000000000 : ℚ),
  (5229725189376088111970489107 / 41281228800000000000000000000 : ℚ),
  (153447958328102106607380431 / 1223147520000000000000000000 : ℚ),
  (71524173362854950663889 / 575910000000000000000000 : ℚ),
  (8117910921266495764375753687 / 66049966080000000000000000000 : ℚ),
  (58095022571370751173241619 / 477792000000000000000000000 : ℚ),
  (794242588696306358204964703 / 6604996608000000000000000000 : ℚ),
  (340800660546586438082705449 / 2866752000000000000000000000 : ℚ),
  (39917418796476050372907809 / 339763200000000000000000000 : ℚ),
  (598917895905825032644289341 / 5160153600000000000000000000 : ℚ),
  (27038149539064576145639743357 / 235892736000000000000000000000 : ℚ),
  (225259530799350227114453 / 1990800000000000000000000 : ℚ),
  (46092757241748978864847006429 / 412812288000000000000000000000 : ℚ),
  (2273287277030580238076134153 / 20640614400000000000000000000 : ℚ),
  (166033116834619670580985837 / 1528934400000000000000000000 : ℚ),
  (2761406555490748711302277319 / 25800768000000000000000000000 : ℚ),
  (1392851023334560210988611649 / 13209993216000000000000000000 : ℚ),
  (6299436875292082821190619 / 60672000000000000000000000 : ℚ),
  (16874793755208747406325533369 / 165124915200000000000000000000 : ℚ),
  (1013271455897445774801727 / 10078425000000000000000000 : ℚ),
  (6046128557806853430279957793 / 61157376000000000000000000000 : ℚ),
  (501380579288944797151449419 / 5160153600000000000000000000 : ℚ),
  (157603955799120777926325511579 / 1651249152000000000000000000000 : ℚ),
  (8954432680840767334085551 / 95558400000000000000000000 : ℚ),
  (2168975990762967486553078421 / 23589273600000000000000000000 : ℚ),
  (581608326851053335887965393 / 6450192000000000000000000000 : ℚ),
  (1601354605511452326925447 / 18120704000000000000000000 : ℚ),
  (46524752953480374409263887 / 537516000000000000000000000 : ℚ),
  (5595765510203734037896640227 / 66049966080000000000000000000 : ℚ),
  (117313377287412268101183 / 1415680000000000000000000 : ℚ),
  (3343629725585800882011538063 / 41281228800000000000000000000 : ℚ),
  (5831576920294308630894719 / 73716480000000000000000000 : ℚ),
  (1573843330647717578578882549 / 20385792000000000000000000000 : ℚ),
  (1553846629742173508057791603 / 20640614400000000000000000000 : ℚ),
  (24221432466428107406628763903 / 330249830400000000000000000000 : ℚ),
  (118433500921503776455147 / 1659000000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1659_k0 : checkTariffAt (1659 / 1000) tar1659 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k1 : checkTariffAt (1659 / 1000) tar1659 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k2 : checkTariffAt (1659 / 1000) tar1659 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k3 : checkTariffAt (1659 / 1000) tar1659 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k4 : checkTariffAt (1659 / 1000) tar1659 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k5 : checkTariffAt (1659 / 1000) tar1659 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k6 : checkTariffAt (1659 / 1000) tar1659 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k7 : checkTariffAt (1659 / 1000) tar1659 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k8 : checkTariffAt (1659 / 1000) tar1659 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k9 : checkTariffAt (1659 / 1000) tar1659 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k10 : checkTariffAt (1659 / 1000) tar1659 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k11 : checkTariffAt (1659 / 1000) tar1659 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k12 : checkTariffAt (1659 / 1000) tar1659 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k13 : checkTariffAt (1659 / 1000) tar1659 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k14 : checkTariffAt (1659 / 1000) tar1659 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k15 : checkTariffAt (1659 / 1000) tar1659 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k16 : checkTariffAt (1659 / 1000) tar1659 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k17 : checkTariffAt (1659 / 1000) tar1659 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k18 : checkTariffAt (1659 / 1000) tar1659 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k19 : checkTariffAt (1659 / 1000) tar1659 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k20 : checkTariffAt (1659 / 1000) tar1659 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k21 : checkTariffAt (1659 / 1000) tar1659 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k22 : checkTariffAt (1659 / 1000) tar1659 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k23 : checkTariffAt (1659 / 1000) tar1659 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k24 : checkTariffAt (1659 / 1000) tar1659 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k25 : checkTariffAt (1659 / 1000) tar1659 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k26 : checkTariffAt (1659 / 1000) tar1659 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k27 : checkTariffAt (1659 / 1000) tar1659 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k28 : checkTariffAt (1659 / 1000) tar1659 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k29 : checkTariffAt (1659 / 1000) tar1659 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k30 : checkTariffAt (1659 / 1000) tar1659 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k31 : checkTariffAt (1659 / 1000) tar1659 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k32 : checkTariffAt (1659 / 1000) tar1659 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k33 : checkTariffAt (1659 / 1000) tar1659 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k34 : checkTariffAt (1659 / 1000) tar1659 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k35 : checkTariffAt (1659 / 1000) tar1659 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k36 : checkTariffAt (1659 / 1000) tar1659 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k37 : checkTariffAt (1659 / 1000) tar1659 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k38 : checkTariffAt (1659 / 1000) tar1659 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k39 : checkTariffAt (1659 / 1000) tar1659 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k40 : checkTariffAt (1659 / 1000) tar1659 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k41 : checkTariffAt (1659 / 1000) tar1659 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k42 : checkTariffAt (1659 / 1000) tar1659 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k43 : checkTariffAt (1659 / 1000) tar1659 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k44 : checkTariffAt (1659 / 1000) tar1659 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k45 : checkTariffAt (1659 / 1000) tar1659 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k46 : checkTariffAt (1659 / 1000) tar1659 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k47 : checkTariffAt (1659 / 1000) tar1659 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k48 : checkTariffAt (1659 / 1000) tar1659 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k49 : checkTariffAt (1659 / 1000) tar1659 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k50 : checkTariffAt (1659 / 1000) tar1659 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k51 : checkTariffAt (1659 / 1000) tar1659 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k52 : checkTariffAt (1659 / 1000) tar1659 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k53 : checkTariffAt (1659 / 1000) tar1659 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k54 : checkTariffAt (1659 / 1000) tar1659 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k55 : checkTariffAt (1659 / 1000) tar1659 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k56 : checkTariffAt (1659 / 1000) tar1659 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k57 : checkTariffAt (1659 / 1000) tar1659 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k58 : checkTariffAt (1659 / 1000) tar1659 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k59 : checkTariffAt (1659 / 1000) tar1659 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k60 : checkTariffAt (1659 / 1000) tar1659 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k61 : checkTariffAt (1659 / 1000) tar1659 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k62 : checkTariffAt (1659 / 1000) tar1659 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k63 : checkTariffAt (1659 / 1000) tar1659 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k64 : checkTariffAt (1659 / 1000) tar1659 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k65 : checkTariffAt (1659 / 1000) tar1659 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k66 : checkTariffAt (1659 / 1000) tar1659 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k67 : checkTariffAt (1659 / 1000) tar1659 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k68 : checkTariffAt (1659 / 1000) tar1659 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k69 : checkTariffAt (1659 / 1000) tar1659 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k70 : checkTariffAt (1659 / 1000) tar1659 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k71 : checkTariffAt (1659 / 1000) tar1659 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k72 : checkTariffAt (1659 / 1000) tar1659 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k73 : checkTariffAt (1659 / 1000) tar1659 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k74 : checkTariffAt (1659 / 1000) tar1659 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k75 : checkTariffAt (1659 / 1000) tar1659 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k76 : checkTariffAt (1659 / 1000) tar1659 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k77 : checkTariffAt (1659 / 1000) tar1659 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k78 : checkTariffAt (1659 / 1000) tar1659 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k79 : checkTariffAt (1659 / 1000) tar1659 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k80 : checkTariffAt (1659 / 1000) tar1659 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k81 : checkTariffAt (1659 / 1000) tar1659 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k82 : checkTariffAt (1659 / 1000) tar1659 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k83 : checkTariffAt (1659 / 1000) tar1659 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k84 : checkTariffAt (1659 / 1000) tar1659 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k85 : checkTariffAt (1659 / 1000) tar1659 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k86 : checkTariffAt (1659 / 1000) tar1659 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k87 : checkTariffAt (1659 / 1000) tar1659 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k88 : checkTariffAt (1659 / 1000) tar1659 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k89 : checkTariffAt (1659 / 1000) tar1659 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k90 : checkTariffAt (1659 / 1000) tar1659 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k91 : checkTariffAt (1659 / 1000) tar1659 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k92 : checkTariffAt (1659 / 1000) tar1659 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k93 : checkTariffAt (1659 / 1000) tar1659 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k94 : checkTariffAt (1659 / 1000) tar1659 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k95 : checkTariffAt (1659 / 1000) tar1659 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k96 : checkTariffAt (1659 / 1000) tar1659 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k97 : checkTariffAt (1659 / 1000) tar1659 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k98 : checkTariffAt (1659 / 1000) tar1659 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k99 : checkTariffAt (1659 / 1000) tar1659 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k100 : checkTariffAt (1659 / 1000) tar1659 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k101 : checkTariffAt (1659 / 1000) tar1659 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k102 : checkTariffAt (1659 / 1000) tar1659 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k103 : checkTariffAt (1659 / 1000) tar1659 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k104 : checkTariffAt (1659 / 1000) tar1659 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k105 : checkTariffAt (1659 / 1000) tar1659 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k106 : checkTariffAt (1659 / 1000) tar1659 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k107 : checkTariffAt (1659 / 1000) tar1659 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k108 : checkTariffAt (1659 / 1000) tar1659 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k109 : checkTariffAt (1659 / 1000) tar1659 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k110 : checkTariffAt (1659 / 1000) tar1659 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k111 : checkTariffAt (1659 / 1000) tar1659 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k112 : checkTariffAt (1659 / 1000) tar1659 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k113 : checkTariffAt (1659 / 1000) tar1659 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k114 : checkTariffAt (1659 / 1000) tar1659 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k115 : checkTariffAt (1659 / 1000) tar1659 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k116 : checkTariffAt (1659 / 1000) tar1659 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k117 : checkTariffAt (1659 / 1000) tar1659 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k118 : checkTariffAt (1659 / 1000) tar1659 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k119 : checkTariffAt (1659 / 1000) tar1659 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k120 : checkTariffAt (1659 / 1000) tar1659 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k121 : checkTariffAt (1659 / 1000) tar1659 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k122 : checkTariffAt (1659 / 1000) tar1659 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k123 : checkTariffAt (1659 / 1000) tar1659 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k124 : checkTariffAt (1659 / 1000) tar1659 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k125 : checkTariffAt (1659 / 1000) tar1659 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k126 : checkTariffAt (1659 / 1000) tar1659 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k127 : checkTariffAt (1659 / 1000) tar1659 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k128 : checkTariffAt (1659 / 1000) tar1659 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k129 : checkTariffAt (1659 / 1000) tar1659 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k130 : checkTariffAt (1659 / 1000) tar1659 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k131 : checkTariffAt (1659 / 1000) tar1659 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k132 : checkTariffAt (1659 / 1000) tar1659 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k133 : checkTariffAt (1659 / 1000) tar1659 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k134 : checkTariffAt (1659 / 1000) tar1659 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k135 : checkTariffAt (1659 / 1000) tar1659 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k136 : checkTariffAt (1659 / 1000) tar1659 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k137 : checkTariffAt (1659 / 1000) tar1659 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k138 : checkTariffAt (1659 / 1000) tar1659 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k139 : checkTariffAt (1659 / 1000) tar1659 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k140 : checkTariffAt (1659 / 1000) tar1659 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k141 : checkTariffAt (1659 / 1000) tar1659 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k142 : checkTariffAt (1659 / 1000) tar1659 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k143 : checkTariffAt (1659 / 1000) tar1659 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1659_k144 : checkTariffAt (1659 / 1000) tar1659 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1659_ok : checkTariffs (1659 / 1000) tar1659 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1659_k0
    tar1659_k1)
    tar1659_k2)
    tar1659_k3)
    tar1659_k4)
    tar1659_k5)
    tar1659_k6)
    tar1659_k7)
    tar1659_k8)
    tar1659_k9)
    tar1659_k10)
    tar1659_k11)
    tar1659_k12)
    tar1659_k13)
    tar1659_k14)
    tar1659_k15)
    tar1659_k16)
    tar1659_k17)
    tar1659_k18)
    tar1659_k19)
    tar1659_k20)
    tar1659_k21)
    tar1659_k22)
    tar1659_k23)
    tar1659_k24)
    tar1659_k25)
    tar1659_k26)
    tar1659_k27)
    tar1659_k28)
    tar1659_k29)
    tar1659_k30)
    tar1659_k31)
    tar1659_k32)
    tar1659_k33)
    tar1659_k34)
    tar1659_k35)
    tar1659_k36)
    tar1659_k37)
    tar1659_k38)
    tar1659_k39)
    tar1659_k40)
    tar1659_k41)
    tar1659_k42)
    tar1659_k43)
    tar1659_k44)
    tar1659_k45)
    tar1659_k46)
    tar1659_k47)
    tar1659_k48)
    tar1659_k49)
    tar1659_k50)
    tar1659_k51)
    tar1659_k52)
    tar1659_k53)
    tar1659_k54)
    tar1659_k55)
    tar1659_k56)
    tar1659_k57)
    tar1659_k58)
    tar1659_k59)
    tar1659_k60)
    tar1659_k61)
    tar1659_k62)
    tar1659_k63)
    tar1659_k64)
    tar1659_k65)
    tar1659_k66)
    tar1659_k67)
    tar1659_k68)
    tar1659_k69)
    tar1659_k70)
    tar1659_k71)
    tar1659_k72)
    tar1659_k73)
    tar1659_k74)
    tar1659_k75)
    tar1659_k76)
    tar1659_k77)
    tar1659_k78)
    tar1659_k79)
    tar1659_k80)
    tar1659_k81)
    tar1659_k82)
    tar1659_k83)
    tar1659_k84)
    tar1659_k85)
    tar1659_k86)
    tar1659_k87)
    tar1659_k88)
    tar1659_k89)
    tar1659_k90)
    tar1659_k91)
    tar1659_k92)
    tar1659_k93)
    tar1659_k94)
    tar1659_k95)
    tar1659_k96)
    tar1659_k97)
    tar1659_k98)
    tar1659_k99)
    tar1659_k100)
    tar1659_k101)
    tar1659_k102)
    tar1659_k103)
    tar1659_k104)
    tar1659_k105)
    tar1659_k106)
    tar1659_k107)
    tar1659_k108)
    tar1659_k109)
    tar1659_k110)
    tar1659_k111)
    tar1659_k112)
    tar1659_k113)
    tar1659_k114)
    tar1659_k115)
    tar1659_k116)
    tar1659_k117)
    tar1659_k118)
    tar1659_k119)
    tar1659_k120)
    tar1659_k121)
    tar1659_k122)
    tar1659_k123)
    tar1659_k124)
    tar1659_k125)
    tar1659_k126)
    tar1659_k127)
    tar1659_k128)
    tar1659_k129)
    tar1659_k130)
    tar1659_k131)
    tar1659_k132)
    tar1659_k133)
    tar1659_k134)
    tar1659_k135)
    tar1659_k136)
    tar1659_k137)
    tar1659_k138)
    tar1659_k139)
    tar1659_k140)
    tar1659_k141)
    tar1659_k142)
    tar1659_k143)
    tar1659_k144)

end Selector
