import Std

set_option Elab.async false

namespace ErdosGyarfas.Round7Search.Geometry

private def forwardPage0 (i : Nat) : Nat := (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0x4E521A94851D2227487152235484EC21AB0855C22A70875422B50852B222AC856322A8C895322C4C872A223A8876222B88895A22C688 else (if i < 2 then 0x2E541995031D42175070D4233502EC419B1035C42971074C42B31032B421AD03634298D094B42C2D0729423A5076142B85095942C650 else 0x2A561195831562155850D6223582AC611B1835462951854C62A31832A621A9836262989894A62C298529622A5856162A85895162C458)) else (if i < 4 then 0x29D8117602D58195604CD81A3602AB811AE03538294E054B82A2E02EA819AA035A8296A074A82B2A04E981AA6055982A66075182B460 else (if i < 5 then 0x29CA117282D4A195284CCA1A3282A3A118E8313A214E850BA222E82E2A198A831AA216A870AA232A84E1A1A868519A22668711A23468 else 0x4E505A94151D0627417150635414EC05AB0155C06A70175406B50152B062AC156306A8C195306C4C172A063A8176206B88195A06C681))) else (if i < 9 then (if i < 7 then 0xE545895111D4607517054631510EC458B1115C46871174446B11112B460AD11634688D194346C0D1728463A1176046B81195846C611 else (if i < 8 then 0xA56509591156605595056621590AC650B1915466851954466A11912A660A9916266889994266C099528662A1956066A81995066C419 else 0x9D8507610D58585614C585A1610AB850AE11538684E154386A0E10EA858AA115A8686A174286B0A14E885AA2155886A62175086B421)) else (if i < 10 then 0x9CA507290D4A585294C4A5A1290A3A508E9113A604E9503A620E90E2A588A911AA606A9702A630A94E0A5A829518A62629710A63429 else (if i < 11 then 0x2E509994231D0A174270D0A33422EC099B0235C0A970274C0AB30232B0A1AC23630A98C294B0AC2C27290A3A427610AB8429590AC642 else 0xE529894A11D2A074A7052A314A0EC298B0A15C2A870A7442AB10A12B2A0ACA1632A88CA9432AC0CA7282A3A0A7602AB80A9582AC60A)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x6568895A10D6A035A3056A115A06C688B1A14C6A831A3446A911A1296A0A5A1616A885A9416AC05A3286A1A1A3606A981A9486AC21A else (if i < 14 then 0x5D8887620CD8983622C589916206B888AE214B8A82E23438A90E20E9898A621598A86627418AB0622E8899A223588A96227488AB222 else 0x5CA8872A0CCA9832A2C4A9912A063A888EA10BAA02EA303AA10EA0E1A9886A119AA066A701AA306A2E0A9982A318AA162A708AA322A)) else (if i < 16 then 0x2A50D19433150E154350D0E23432AC0D1B033540E950354C0EA30332A0E1A833620E988394A0EC2835290E2A435610EA8439510EC443 else (if i < 17 then 0xA52D094B1152E054B5052E214B0AC2D0B0B1542E850B5442EA10B12A2E0A8B1622E888B9422EC08B5282E2A0B5602EA80B9502EC40B else 0x654C895310D4E03533054E115306C4C8B1314C4E83133444E91131294E0A531614E88539414EC0533284E1A133604E98139484EC213))) else (if i < 21 then (if i < 19 then 0x558C856308D8D03632858D116306A8C8AA314A8E82A33428E90A30A98D0A631518E84635418EA0632A88D1A233508E94235488EA223 else (if i < 20 then 0x54AC852B08CAD032B284AD112B062AC88AB10AAE02AB302AE10AB0A1AD086B111AE046B501AE206B2A0AD182B310AE142B508AE222B else 0x29D1117442D51195444CD11A3442AB111AC43531294C454B12A2C42EA119A8435A12968474A12B2844E911AA4455912A64475112B444)) else (if i < 22 then 0x9D31074C0D531854C4C531A14C0AB310ACC1533284CC54332A0CC0EA318A8C15A32868C74232B08C4E831AA0C55832A60C75032B40C else (if i < 23 then 0x5D5087540CD5183542C551915406B508AD414B5282D43435290D40E9518A5415952865474152B0542E8519A1435852961474852B214 else 0x5570855C08D71035C28571115C06A708A9C14A72829C34272909C0A9710A5C15172845C54172A05C2A8711A1C35072941C54872A21C)))))
private def forwardPage1 (i : Nat) : Nat := (if i < 27 then (if i < 25 then 0x53B084EC08BB102EC283B110EC05AB086AC0CAB182AC2C2B190AC099B1066C0D1B1846C4C1B1A06C298B1162C2D0B1942C4C8B1A22C else (if i < 26 then 0x29C1517052D41595054CC15A3052A31518C53131614C550B1622C52E215988531A16168570A1632854E115A845519162645711163445 else 0x9C35070D0D435850D4C435A10D0A33508CD1133604CD5033620CD0E235888D11A36068D70236308D4E035A80D51836260D71036340D)) else (if i < 28 then 0x5C5487150CC5583152C45591150635488D510B5602D53035610D50E15588551195606557015630552E0559815318561615708563215 else (if i < 29 then 0x5474851D08C75031D28475111D06274889D10A76029D30276109D0A175085D11176045D50176205D2A075181D31076141D50876221D else 0x539484E508B9502E52839510E505A9486A50CA9582A52C29590A50999506650D19584654C195A0652989516252D09594254C895A225)))
private def forward (i : Nat) : Nat := (if i < 24 then forwardPage0 i else forwardPage1 i)

private def backwardPage0 (i : Nat) : Nat := (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0x4E5213B0851D21570852B2158C86A521AB0889D22A7088AB22A8C871521D5088D522B50895322C4C872A21D8888EA22B88895A22C688 else (if i < 2 then 0x4E1A13A60519A156605296158586A1A1AA60899A2A6608A962A858711A1D4608D1A2B46095162C45872941D8508E942B85095942C650 else 0x4CCA1336050BA152E050D61531868CA1A36088BA2A2E088D62A31870AA1D2A08CAA2B2A094A62C29870D41D3108CD42B31094B42C2D0)) else (if i < 4 then 0x45CA11760463A11AE0465611B18654A19560853A294E0855629518662A19AA085AA296A086A629898665419B1085D42971086B4298D0 else (if i < 5 then 0x29CA0A7602A3A0AAE02A560AB182D4A0B560313A0D4E031560D5182E2A0BAA031AA0D6A032A60D8982E540BB1031D40D71032B40D8D0 else 0x4E5053B0151D05570152B0558C16A505AB0189D06A7018AB06A8C171505D5018D506B50195306C4C172A05D8818EA06B88195A06C681))) else (if i < 9 then (if i < 7 then 0x4E1153A445191556445290D58436A115AA4489916A6448A90EA84371115D4448D116B4449510EC44372909D8428E90AB8429590AC642 else (if i < 8 then 0x4CC15334450B1552C450D0D530368C15A34488B16A2C488D0EA30370A15D2848CA16B28494A0EC28370D09D3028CD0AB30294B0AC2C2 else 0x45C151744463151AC44650D1B036541595448531694C48550E9503662159A8485A16968486A0E9883665099B0285D0A970286B0A98C2)) else (if i < 10 then 0x29C14A7442A314AAC42A50CAB032D414B54431314D4C43150CD5032E214BA8431A14D68432A0CD8832E508BB0231D08D70232B08D8C2 else (if i < 11 then 0x4E0A53A21518A556215286558196A0A5AA21898A6A6218A866A819710A5D4218D0A6B42195066C41972845D8118E846B81195846C611 else 0x4E0353A0C51835560C5282D580B6A035AA0C89836A60C8A82EA80B71035D40C8D036B40C9502EC40B72829D80A8E82AB80A9582AC60A)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x4C895322C50875521C508AD522368895A22C88876A21C888AEA22370855D2148C856B2149484EC213708A9D2228C8AAB2229486AC21A else (if i < 14 then 0x45895162C460751A1C460AD1A2365095942C85076941C850AE9423660559A148585696148684E9813660A99A22858AA96228686A981A else 0x29894A62C2A074AA1C2A0ACAA232D094B42C31074D41C310ACD4232E054BA1431854D6143284CD8132E0A8BA22318A8D62232868D81A)) else (if i < 16 then 0x4C4A53161503A550E1505655119684A5A161883A6A0E188566A119702A5D0A18C2A6B0A194266C09970545D1118C546B11194346C0D1 else (if i < 17 then 0x4C435314C5033550CC5052D510B68435A14C88336A0CC8852EA10B70235D08C8C236B08C9422EC08B70529D10A8C52AB10A9432AC0CA else 0x4C195306C50175505C501AD506368195A06C88176A05C881AEA06370155D0548C156B0549414EC053701A9D0628C1AAB0629416AC05A))) else (if i < 21 then (if i < 19 then 0x4439510EC44475115C444AD11636429590AC84276909C842AE90A36445591548435690D48454E9113644A99162843AA90E28456A911A else (if i < 20 then 0x28394A0EC28474A15C284ACA1632C294B0AC30274D09C302ACD0A32C454B15430354D0D43054CD1132C4A8B162303A8D0E230568D11A else 0x41CA50761423A50AE1425650B19614A58561813A684E1815668519622A58AA181AA686A182A668899625458B1181D46871182B4688D1)) else (if i < 22 then 0x41C35074C423350ACC4252D0B0B61435854C8133684CC8152E850B622358A8C81A36868C82A2E888B625298B0A81D2A870A82B2A88CA else (if i < 23 then 0x41995066C421750A5C421AD0A6361195846C81176845C811AE8463621558A548195686548294E8853621A98A62819AA86628296A885A else 0x40B9502EC40C75035C40CAD036360A9582AC80A76829C80AAE82A360C55835480B5682D480D4E831360CA9836280BAA82E280D6A831A)))))
private def backwardPage1 (i : Nat) : Nat := (if i < 27 then (if i < 25 then 0x2139484EC21474855C214AC856321A9486AC222748A9C222AC8AA321C548754223548AD42254C8B1321CA88762223A88AE2225688B1A else (if i < 26 then 0x9CA427610A3A42AE10A5642B190D4A43561113A454E11156455190E2A43AA111AA456A112A6458990E5443B1111D44571112B4458D1 else 0x9C34274C0A3342ACC0A52C2B0B0D434354C1133454CC1152C550B0E2343A8C11A34568C12A2C588B0E5283B0A11D28570A12B2858CA)) else (if i < 28 then 0x9994266C0A1742A5C0A1AC2A630D194346C11174545C111AC54630E1543A541195456541294C58530E1A83A62119A8566212968585A else (if i < 29 then 0x8B9422EC08C74235C08CAC23630CA9432AC10A74529C10AAC52A30CC54335410B5452D410D4C53130CCA8336210BA852E210D68531A else 0x539414EC05474155C054AC156305A9416AC062741A9C062AC1AA305C541754063541AD40654C1B1305CA81762063A81AE2065681B1A)))
private def backward (i : Nat) : Nat := (if i < 24 then backwardPage0 i else backwardPage1 i)

private def digit (table : Nat → Nat) (r i : Nat) := ((table (r/24) >>> (18*(r%24)+3*i)) &&& 7)
def permN (r i : Nat) : Nat := digit forward r i
def invN (r i : Nat) : Nat := digit backward r i
def perm (r : Fin 720) (i : Nat) := permN r.val i
def invPerm (r : Fin 720) (i : Nat) := invN r.val i

private def basisPage0 (i : Nat) : Nat := (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF else (if i < 2 then 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF000000000000000000000000000000 else 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF000000000000000000000000000000000000000000000000000000000000)) else (if i < 4 then 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else (if i < 5 then 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) else (if i < 9 then (if i < 7 then 0xFFFFFF000000000000000000000000FFFFFF000000000000000000000000FFFFFF000000000000000000000000FFFFFF000000000000000000000000FFFFFF000000000000000000000000000000 else (if i < 8 then 0xFFFFFF000000000000000000000000FFFFFF000000000000000000000000FFFFFF000000000000000000000000FFFFFF000000000000000000000000000000000000000000000000000000000000FFFFFF else 0xFFFFFF000000000000000000000000FFFFFF000000000000000000000000FFFFFF000000000000000000000000000000000000000000000000000000000000FFFFFF000000000000000000000000FFFFFF000000)) else (if i < 10 then 0xFFFFFF000000000000000000000000FFFFFF000000000000000000000000000000000000000000000000000000000000FFFFFF000000000000000000000000FFFFFF000000000000000000000000FFFFFF000000000000 else (if i < 11 then 0xFFFFFF000000000000000000000000000000000000000000000000000000000000FFFFFF000000000000000000000000FFFFFF000000000000000000000000FFFFFF000000000000000000000000FFFFFF000000000000000000 else 0xFFFFFF000000000000000000000000FFFFFF000000000000000000000000FFFFFF000000000000000000000000FFFFFF000000000000000000000000FFFFFF000000000000000000000000)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x3F00003F00003F00003F00000000003F00003F00003F00003F00000000003F00003F00003F00003F00000000003F00003F00003F00003F00000000003F00003F00003F00003F000000000000000000000000000000000000 else (if i < 14 then 0xFC0000FC0000FC000000000003F000FC0000FC0000FC000000000003F000FC0000FC0000FC000000000003F000FC0000FC0000FC000000000003F00000000000000000000000000000000003F00003F00003F00003F000000 else 0x3F00003F000000000000FC0000FC003F00003F000000000000FC0000FC003F00003F000000000000FC0000FC0000000000000000000000000000000000FC0000FC0000FC000000000003F000FC0000FC0000FC000000000003F)) else (if i < 16 then 0xFC000000000003F00003F00003F000FC000000000003F00003F00003F00000000000000000000000000000000003F00003F000000000000FC0000FC003F00003F000000000000FC0000FC003F00003F000000000000FC0000FC0 else (if i < 17 then 0xFC0000FC0000FC0000FC0000000000000000000000000000000000FC000000000003F00003F00003F000FC000000000003F00003F00003F000FC000000000003F00003F00003F000FC000000000003F00003F00003F000 else 0xFC0000FC0000FC0000FC0000000000FC0000FC0000FC0000FC0000000000FC0000FC0000FC0000FC0000000000FC0000FC0000FC0000FC0000000000FC0000FC0000FC0000FC0000))) else (if i < 21 then (if i < 19 then 0xC30C00C30C00C30C00C30C00000000C30C00C30C00C30C00C30C00000000C30C00C30C00C30C00C30C00000000C30C00C30C00C30C00C30C00000000C30C00C30C00C30C00C30C0000000000000000000000000000000000000 else (if i < 20 then 0x30C00330C00330C0030000000C30C030C00330C00330C0030000000C30C030C00330C00330C0030000000C30C030C00330C00330C0030000000C30C00000000000000000000000000000000C30C00C30C00C30C00C30C0000000 else 0xC0030CC0030C00000030C00330C003C0030CC0030C00000030C00330C003C0030CC0030C00000030C00330C00300000000000000000000000000000030C00330C00330C0030000000C30C030C00330C00330C0030000000C30C0)) else (if i < 22 then 0x30C30000000C0030CC0030CC0030C030C30000000C0030CC0030CC0030C000000000000000000000000000000C0030CC0030C00000030C00330C003C0030CC0030C00000030C00330C003C0030CC0030C00000030C00330C003 else (if i < 23 then 0x30C30030C30030C30030C30000000000000000000000000000000030C30000000C0030CC0030CC0030C030C30000000C0030CC0030CC0030C030C30000000C0030CC0030CC0030C030C30000000C0030CC0030CC0030C else 0x30C30030C30030C30030C30000000030C30030C30030C30030C30000000030C30030C30030C30030C30000000030C30030C30030C30030C30000000030C30030C30030C30030C30)))))
private def basisPage1 (i : Nat) : Nat := (if i < 30 then (if i < 27 then (if i < 25 then 0x514500514500514500514500000000514500514500514500514500000000514500514500514500514500000000514500514500514500514500000000514500514500514500514500000000000000000000000000000000000000 else (if i < 26 then 0x861014861014861014000000514500861014861014861014000000514500861014861014861014000000514500861014861014861014000000514500000000000000000000000000000000514500514500514500514500000000 else 0x280861280861000000861014861014280861280861000000861014861014280861280861000000861014861014000000000000000000000000000000861014861014861014000000514500861014861014861014000000514500)) else (if i < 28 then 0xA28A00000028086128086128086100A28A000000280861280861280861000000000000000000000000000000280861280861000000861014861014280861280861000000861014861014280861280861000000861014861014 else (if i < 29 then 0xA28A00A28A00A28A00A28A00000000000000000000000000000000A28A00000028086128086128086100A28A00000028086128086128086100A28A00000028086128086128086100A28A000000280861280861280861 else 0xA28A00A28A00A28A00A28A00000000A28A00A28A00A28A00A28A00000000A28A00A28A00A28A00A28A00000000A28A00A28A00A28A00A28A00000000A28A00A28A00A28A00A28A))) else (if i < 33 then (if i < 31 then 0xA28A00A28A00A28A00A28A00000000A28A00A28A00A28A00A28A00000000A28A00A28A00A28A00A28A00000000A28A00A28A00A28A00A28A00000000A28A00A28A00A28A00A28A00000000000000000000000000000000000000 else (if i < 32 then 0x492028492028492028000000A28A00492028492028492028000000A28A00492028492028492028000000A28A00492028492028492028000000A28A00000000000000000000000000000000A28A00A28A00A28A00A28A00000000 else 0x140492140492000000492028492028140492140492000000492028492028140492140492000000492028492028000000000000000000000000000000492028492028492028000000A28A00492028492028492028000000A28A00)) else (if i < 34 then 0x5145000000140492140492140492005145000000140492140492140492000000000000000000000000000000140492140492000000492028492028140492140492000000492028492028140492140492000000492028492028 else (if i < 35 then 0x5145005145005145005145000000000000000000000000000000005145000000140492140492140492005145000000140492140492140492005145000000140492140492140492005145000000140492140492140492 else 0x5145005145005145005145000000005145005145005145005145000000005145005145005145005145000000005145005145005145005145000000005145005145005145005145))))
def basis (i : Nat) : Nat := (if i < 24 then basisPage0 i else basisPage1 i)

private def permOK (r : Nat) : Bool := (List.range 6).all fun i =>
  decide (permN r i<6 ∧ invN r i<6 ∧ invN r (permN r i)=i ∧ permN r (invN r i)=i) &&
   (List.range 6).all fun u => (basis (6*i+u)).testBit r == decide (permN r i=u)

private theorem permChecked0 : (List.range 24).all (fun t => permOK (0+t)) = true := by decide
private theorem permChecked24 : (List.range 24).all (fun t => permOK (24+t)) = true := by decide
private theorem permChecked48 : (List.range 24).all (fun t => permOK (48+t)) = true := by decide
private theorem permChecked72 : (List.range 24).all (fun t => permOK (72+t)) = true := by decide
private theorem permChecked96 : (List.range 24).all (fun t => permOK (96+t)) = true := by decide
private theorem permChecked120 : (List.range 24).all (fun t => permOK (120+t)) = true := by decide
private theorem permChecked144 : (List.range 24).all (fun t => permOK (144+t)) = true := by decide
private theorem permChecked168 : (List.range 24).all (fun t => permOK (168+t)) = true := by decide
private theorem permChecked192 : (List.range 24).all (fun t => permOK (192+t)) = true := by decide
private theorem permChecked216 : (List.range 24).all (fun t => permOK (216+t)) = true := by decide
private theorem permChecked240 : (List.range 24).all (fun t => permOK (240+t)) = true := by decide
private theorem permChecked264 : (List.range 24).all (fun t => permOK (264+t)) = true := by decide
private theorem permChecked288 : (List.range 24).all (fun t => permOK (288+t)) = true := by decide
private theorem permChecked312 : (List.range 24).all (fun t => permOK (312+t)) = true := by decide
private theorem permChecked336 : (List.range 24).all (fun t => permOK (336+t)) = true := by decide
private theorem permChecked360 : (List.range 24).all (fun t => permOK (360+t)) = true := by decide
private theorem permChecked384 : (List.range 24).all (fun t => permOK (384+t)) = true := by decide
private theorem permChecked408 : (List.range 24).all (fun t => permOK (408+t)) = true := by decide
private theorem permChecked432 : (List.range 24).all (fun t => permOK (432+t)) = true := by decide
private theorem permChecked456 : (List.range 24).all (fun t => permOK (456+t)) = true := by decide
private theorem permChecked480 : (List.range 24).all (fun t => permOK (480+t)) = true := by decide
private theorem permChecked504 : (List.range 24).all (fun t => permOK (504+t)) = true := by decide
private theorem permChecked528 : (List.range 24).all (fun t => permOK (528+t)) = true := by decide
private theorem permChecked552 : (List.range 24).all (fun t => permOK (552+t)) = true := by decide
private theorem permChecked576 : (List.range 24).all (fun t => permOK (576+t)) = true := by decide
private theorem permChecked600 : (List.range 24).all (fun t => permOK (600+t)) = true := by decide
private theorem permChecked624 : (List.range 24).all (fun t => permOK (624+t)) = true := by decide
private theorem permChecked648 : (List.range 24).all (fun t => permOK (648+t)) = true := by decide
private theorem permChecked672 : (List.range 24).all (fun t => permOK (672+t)) = true := by decide
private theorem permChecked696 : (List.range 24).all (fun t => permOK (696+t)) = true := by decide
private theorem permChecked (r : Nat) (hr : r < 720) : permOK r = true := by
  by_cases cut : r < 360
  ·
    by_cases cut : r < 168
    ·
      by_cases cut : r < 72
      ·
        by_cases cut : r < 24
        ·
          have h := List.all_eq_true.mp permChecked0 (r-0) (List.mem_range.mpr (by omega))
          simpa only [show 0+(r-0)=r by omega] using h
        ·
          by_cases cut : r < 48
          ·
            have h := List.all_eq_true.mp permChecked24 (r-24) (List.mem_range.mpr (by omega))
            simpa only [show 24+(r-24)=r by omega] using h
          ·
            have h := List.all_eq_true.mp permChecked48 (r-48) (List.mem_range.mpr (by omega))
            simpa only [show 48+(r-48)=r by omega] using h
      ·
        by_cases cut : r < 120
        ·
          by_cases cut : r < 96
          ·
            have h := List.all_eq_true.mp permChecked72 (r-72) (List.mem_range.mpr (by omega))
            simpa only [show 72+(r-72)=r by omega] using h
          ·
            have h := List.all_eq_true.mp permChecked96 (r-96) (List.mem_range.mpr (by omega))
            simpa only [show 96+(r-96)=r by omega] using h
        ·
          by_cases cut : r < 144
          ·
            have h := List.all_eq_true.mp permChecked120 (r-120) (List.mem_range.mpr (by omega))
            simpa only [show 120+(r-120)=r by omega] using h
          ·
            have h := List.all_eq_true.mp permChecked144 (r-144) (List.mem_range.mpr (by omega))
            simpa only [show 144+(r-144)=r by omega] using h
    ·
      by_cases cut : r < 264
      ·
        by_cases cut : r < 216
        ·
          by_cases cut : r < 192
          ·
            have h := List.all_eq_true.mp permChecked168 (r-168) (List.mem_range.mpr (by omega))
            simpa only [show 168+(r-168)=r by omega] using h
          ·
            have h := List.all_eq_true.mp permChecked192 (r-192) (List.mem_range.mpr (by omega))
            simpa only [show 192+(r-192)=r by omega] using h
        ·
          by_cases cut : r < 240
          ·
            have h := List.all_eq_true.mp permChecked216 (r-216) (List.mem_range.mpr (by omega))
            simpa only [show 216+(r-216)=r by omega] using h
          ·
            have h := List.all_eq_true.mp permChecked240 (r-240) (List.mem_range.mpr (by omega))
            simpa only [show 240+(r-240)=r by omega] using h
      ·
        by_cases cut : r < 312
        ·
          by_cases cut : r < 288
          ·
            have h := List.all_eq_true.mp permChecked264 (r-264) (List.mem_range.mpr (by omega))
            simpa only [show 264+(r-264)=r by omega] using h
          ·
            have h := List.all_eq_true.mp permChecked288 (r-288) (List.mem_range.mpr (by omega))
            simpa only [show 288+(r-288)=r by omega] using h
        ·
          by_cases cut : r < 336
          ·
            have h := List.all_eq_true.mp permChecked312 (r-312) (List.mem_range.mpr (by omega))
            simpa only [show 312+(r-312)=r by omega] using h
          ·
            have h := List.all_eq_true.mp permChecked336 (r-336) (List.mem_range.mpr (by omega))
            simpa only [show 336+(r-336)=r by omega] using h
  ·
    by_cases cut : r < 528
    ·
      by_cases cut : r < 432
      ·
        by_cases cut : r < 384
        ·
          have h := List.all_eq_true.mp permChecked360 (r-360) (List.mem_range.mpr (by omega))
          simpa only [show 360+(r-360)=r by omega] using h
        ·
          by_cases cut : r < 408
          ·
            have h := List.all_eq_true.mp permChecked384 (r-384) (List.mem_range.mpr (by omega))
            simpa only [show 384+(r-384)=r by omega] using h
          ·
            have h := List.all_eq_true.mp permChecked408 (r-408) (List.mem_range.mpr (by omega))
            simpa only [show 408+(r-408)=r by omega] using h
      ·
        by_cases cut : r < 480
        ·
          by_cases cut : r < 456
          ·
            have h := List.all_eq_true.mp permChecked432 (r-432) (List.mem_range.mpr (by omega))
            simpa only [show 432+(r-432)=r by omega] using h
          ·
            have h := List.all_eq_true.mp permChecked456 (r-456) (List.mem_range.mpr (by omega))
            simpa only [show 456+(r-456)=r by omega] using h
        ·
          by_cases cut : r < 504
          ·
            have h := List.all_eq_true.mp permChecked480 (r-480) (List.mem_range.mpr (by omega))
            simpa only [show 480+(r-480)=r by omega] using h
          ·
            have h := List.all_eq_true.mp permChecked504 (r-504) (List.mem_range.mpr (by omega))
            simpa only [show 504+(r-504)=r by omega] using h
    ·
      by_cases cut : r < 624
      ·
        by_cases cut : r < 576
        ·
          by_cases cut : r < 552
          ·
            have h := List.all_eq_true.mp permChecked528 (r-528) (List.mem_range.mpr (by omega))
            simpa only [show 528+(r-528)=r by omega] using h
          ·
            have h := List.all_eq_true.mp permChecked552 (r-552) (List.mem_range.mpr (by omega))
            simpa only [show 552+(r-552)=r by omega] using h
        ·
          by_cases cut : r < 600
          ·
            have h := List.all_eq_true.mp permChecked576 (r-576) (List.mem_range.mpr (by omega))
            simpa only [show 576+(r-576)=r by omega] using h
          ·
            have h := List.all_eq_true.mp permChecked600 (r-600) (List.mem_range.mpr (by omega))
            simpa only [show 600+(r-600)=r by omega] using h
      ·
        by_cases cut : r < 672
        ·
          by_cases cut : r < 648
          ·
            have h := List.all_eq_true.mp permChecked624 (r-624) (List.mem_range.mpr (by omega))
            simpa only [show 624+(r-624)=r by omega] using h
          ·
            have h := List.all_eq_true.mp permChecked648 (r-648) (List.mem_range.mpr (by omega))
            simpa only [show 648+(r-648)=r by omega] using h
        ·
          by_cases cut : r < 696
          ·
            have h := List.all_eq_true.mp permChecked672 (r-672) (List.mem_range.mpr (by omega))
            simpa only [show 672+(r-672)=r by omega] using h
          ·
            have h := List.all_eq_true.mp permChecked696 (r-696) (List.mem_range.mpr (by omega))
            simpa only [show 696+(r-696)=r by omega] using h

theorem perm_properties (r : Fin 720) (i : Nat) (hi : i<6) :
    perm r i<6 ∧ invPerm r i<6 ∧ invPerm r (perm r i)=i ∧ perm r (invPerm r i)=i := by
  obtain ⟨ok,_⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (permChecked r.val r.isLt) i (List.mem_range.mpr hi))
  exact of_decide_eq_true ok
theorem basis_bit (r : Fin 720) {i u : Nat} (hi : i<6) (hu : u<6) :
    (basis (6*i+u)).testBit r.val = decide (perm r i=u) := by
  obtain ⟨_,row⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (permChecked r.val r.isLt) i (List.mem_range.mpr hi))
  exact beq_iff_eq.mp (List.all_eq_true.mp row u (List.mem_range.mpr hu))

private def idx (x : Nat) (before : List Nat) := x - before.countP (fun y => decide (y<x))
private def rank (a b c d e : Nat) :=
  (120*a+24*idx b [a]+6*idx c [a,b]+2*idx d [a,b,c]+idx e [a,b,c,d])%720
private def tupleTest (t : Nat) : Bool :=
  let a:=t/1296; let b:=t/216%6; let c:=t/36%6; let d:=t/6%6; let e:=t%6
  let s:=rank a b c d e
  !decide ([a,b,c,d,e].Nodup) || decide (permN s 0=a ∧ permN s 1=b ∧ permN s 2=c ∧ permN s 3=d ∧ permN s 4=e)

private theorem tupleChecked0 : (List.range 24).all (fun t => tupleTest (0+t)) = true := by decide
private theorem tupleChecked24 : (List.range 24).all (fun t => tupleTest (24+t)) = true := by decide
private theorem tupleChecked48 : (List.range 24).all (fun t => tupleTest (48+t)) = true := by decide
private theorem tupleChecked72 : (List.range 24).all (fun t => tupleTest (72+t)) = true := by decide
private theorem tupleChecked96 : (List.range 24).all (fun t => tupleTest (96+t)) = true := by decide
private theorem tupleChecked120 : (List.range 24).all (fun t => tupleTest (120+t)) = true := by decide
private theorem tupleChecked144 : (List.range 24).all (fun t => tupleTest (144+t)) = true := by decide
private theorem tupleChecked168 : (List.range 24).all (fun t => tupleTest (168+t)) = true := by decide
private theorem tupleChecked192 : (List.range 24).all (fun t => tupleTest (192+t)) = true := by decide
private theorem tupleChecked216 : (List.range 24).all (fun t => tupleTest (216+t)) = true := by decide
private theorem tupleChecked240 : (List.range 24).all (fun t => tupleTest (240+t)) = true := by decide
private theorem tupleChecked264 : (List.range 24).all (fun t => tupleTest (264+t)) = true := by decide
private theorem tupleChecked288 : (List.range 24).all (fun t => tupleTest (288+t)) = true := by decide
private theorem tupleChecked312 : (List.range 24).all (fun t => tupleTest (312+t)) = true := by decide
private theorem tupleChecked336 : (List.range 24).all (fun t => tupleTest (336+t)) = true := by decide
private theorem tupleChecked360 : (List.range 24).all (fun t => tupleTest (360+t)) = true := by decide
private theorem tupleChecked384 : (List.range 24).all (fun t => tupleTest (384+t)) = true := by decide
private theorem tupleChecked408 : (List.range 24).all (fun t => tupleTest (408+t)) = true := by decide
private theorem tupleChecked432 : (List.range 24).all (fun t => tupleTest (432+t)) = true := by decide
private theorem tupleChecked456 : (List.range 24).all (fun t => tupleTest (456+t)) = true := by decide
private theorem tupleChecked480 : (List.range 24).all (fun t => tupleTest (480+t)) = true := by decide
private theorem tupleChecked504 : (List.range 24).all (fun t => tupleTest (504+t)) = true := by decide
private theorem tupleChecked528 : (List.range 24).all (fun t => tupleTest (528+t)) = true := by decide
private theorem tupleChecked552 : (List.range 24).all (fun t => tupleTest (552+t)) = true := by decide
private theorem tupleChecked576 : (List.range 24).all (fun t => tupleTest (576+t)) = true := by decide
private theorem tupleChecked600 : (List.range 24).all (fun t => tupleTest (600+t)) = true := by decide
private theorem tupleChecked624 : (List.range 24).all (fun t => tupleTest (624+t)) = true := by decide
private theorem tupleChecked648 : (List.range 24).all (fun t => tupleTest (648+t)) = true := by decide
private theorem tupleChecked672 : (List.range 24).all (fun t => tupleTest (672+t)) = true := by decide
private theorem tupleChecked696 : (List.range 24).all (fun t => tupleTest (696+t)) = true := by decide
private theorem tupleChecked720 : (List.range 24).all (fun t => tupleTest (720+t)) = true := by decide
private theorem tupleChecked744 : (List.range 24).all (fun t => tupleTest (744+t)) = true := by decide
private theorem tupleChecked768 : (List.range 24).all (fun t => tupleTest (768+t)) = true := by decide
private theorem tupleChecked792 : (List.range 24).all (fun t => tupleTest (792+t)) = true := by decide
private theorem tupleChecked816 : (List.range 24).all (fun t => tupleTest (816+t)) = true := by decide
private theorem tupleChecked840 : (List.range 24).all (fun t => tupleTest (840+t)) = true := by decide
private theorem tupleChecked864 : (List.range 24).all (fun t => tupleTest (864+t)) = true := by decide
private theorem tupleChecked888 : (List.range 24).all (fun t => tupleTest (888+t)) = true := by decide
private theorem tupleChecked912 : (List.range 24).all (fun t => tupleTest (912+t)) = true := by decide
private theorem tupleChecked936 : (List.range 24).all (fun t => tupleTest (936+t)) = true := by decide
private theorem tupleChecked960 : (List.range 24).all (fun t => tupleTest (960+t)) = true := by decide
private theorem tupleChecked984 : (List.range 24).all (fun t => tupleTest (984+t)) = true := by decide
private theorem tupleChecked1008 : (List.range 24).all (fun t => tupleTest (1008+t)) = true := by decide
private theorem tupleChecked1032 : (List.range 24).all (fun t => tupleTest (1032+t)) = true := by decide
private theorem tupleChecked1056 : (List.range 24).all (fun t => tupleTest (1056+t)) = true := by decide
private theorem tupleChecked1080 : (List.range 24).all (fun t => tupleTest (1080+t)) = true := by decide
private theorem tupleChecked1104 : (List.range 24).all (fun t => tupleTest (1104+t)) = true := by decide
private theorem tupleChecked1128 : (List.range 24).all (fun t => tupleTest (1128+t)) = true := by decide
private theorem tupleChecked1152 : (List.range 24).all (fun t => tupleTest (1152+t)) = true := by decide
private theorem tupleChecked1176 : (List.range 24).all (fun t => tupleTest (1176+t)) = true := by decide
private theorem tupleChecked1200 : (List.range 24).all (fun t => tupleTest (1200+t)) = true := by decide
private theorem tupleChecked1224 : (List.range 24).all (fun t => tupleTest (1224+t)) = true := by decide
private theorem tupleChecked1248 : (List.range 24).all (fun t => tupleTest (1248+t)) = true := by decide
private theorem tupleChecked1272 : (List.range 24).all (fun t => tupleTest (1272+t)) = true := by decide
private theorem tupleChecked1296 : (List.range 24).all (fun t => tupleTest (1296+t)) = true := by decide
private theorem tupleChecked1320 : (List.range 24).all (fun t => tupleTest (1320+t)) = true := by decide
private theorem tupleChecked1344 : (List.range 24).all (fun t => tupleTest (1344+t)) = true := by decide
private theorem tupleChecked1368 : (List.range 24).all (fun t => tupleTest (1368+t)) = true := by decide
private theorem tupleChecked1392 : (List.range 24).all (fun t => tupleTest (1392+t)) = true := by decide
private theorem tupleChecked1416 : (List.range 24).all (fun t => tupleTest (1416+t)) = true := by decide
private theorem tupleChecked1440 : (List.range 24).all (fun t => tupleTest (1440+t)) = true := by decide
private theorem tupleChecked1464 : (List.range 24).all (fun t => tupleTest (1464+t)) = true := by decide
private theorem tupleChecked1488 : (List.range 24).all (fun t => tupleTest (1488+t)) = true := by decide
private theorem tupleChecked1512 : (List.range 24).all (fun t => tupleTest (1512+t)) = true := by decide
private theorem tupleChecked1536 : (List.range 24).all (fun t => tupleTest (1536+t)) = true := by decide
private theorem tupleChecked1560 : (List.range 24).all (fun t => tupleTest (1560+t)) = true := by decide
private theorem tupleChecked1584 : (List.range 24).all (fun t => tupleTest (1584+t)) = true := by decide
private theorem tupleChecked1608 : (List.range 24).all (fun t => tupleTest (1608+t)) = true := by decide
private theorem tupleChecked1632 : (List.range 24).all (fun t => tupleTest (1632+t)) = true := by decide
private theorem tupleChecked1656 : (List.range 24).all (fun t => tupleTest (1656+t)) = true := by decide
private theorem tupleChecked1680 : (List.range 24).all (fun t => tupleTest (1680+t)) = true := by decide
private theorem tupleChecked1704 : (List.range 24).all (fun t => tupleTest (1704+t)) = true := by decide
private theorem tupleChecked1728 : (List.range 24).all (fun t => tupleTest (1728+t)) = true := by decide
private theorem tupleChecked1752 : (List.range 24).all (fun t => tupleTest (1752+t)) = true := by decide
private theorem tupleChecked1776 : (List.range 24).all (fun t => tupleTest (1776+t)) = true := by decide
private theorem tupleChecked1800 : (List.range 24).all (fun t => tupleTest (1800+t)) = true := by decide
private theorem tupleChecked1824 : (List.range 24).all (fun t => tupleTest (1824+t)) = true := by decide
private theorem tupleChecked1848 : (List.range 24).all (fun t => tupleTest (1848+t)) = true := by decide
private theorem tupleChecked1872 : (List.range 24).all (fun t => tupleTest (1872+t)) = true := by decide
private theorem tupleChecked1896 : (List.range 24).all (fun t => tupleTest (1896+t)) = true := by decide
private theorem tupleChecked1920 : (List.range 24).all (fun t => tupleTest (1920+t)) = true := by decide
private theorem tupleChecked1944 : (List.range 24).all (fun t => tupleTest (1944+t)) = true := by decide
private theorem tupleChecked1968 : (List.range 24).all (fun t => tupleTest (1968+t)) = true := by decide
private theorem tupleChecked1992 : (List.range 24).all (fun t => tupleTest (1992+t)) = true := by decide
private theorem tupleChecked2016 : (List.range 24).all (fun t => tupleTest (2016+t)) = true := by decide
private theorem tupleChecked2040 : (List.range 24).all (fun t => tupleTest (2040+t)) = true := by decide
private theorem tupleChecked2064 : (List.range 24).all (fun t => tupleTest (2064+t)) = true := by decide
private theorem tupleChecked2088 : (List.range 24).all (fun t => tupleTest (2088+t)) = true := by decide
private theorem tupleChecked2112 : (List.range 24).all (fun t => tupleTest (2112+t)) = true := by decide
private theorem tupleChecked2136 : (List.range 24).all (fun t => tupleTest (2136+t)) = true := by decide
private theorem tupleChecked2160 : (List.range 24).all (fun t => tupleTest (2160+t)) = true := by decide
private theorem tupleChecked2184 : (List.range 24).all (fun t => tupleTest (2184+t)) = true := by decide
private theorem tupleChecked2208 : (List.range 24).all (fun t => tupleTest (2208+t)) = true := by decide
private theorem tupleChecked2232 : (List.range 24).all (fun t => tupleTest (2232+t)) = true := by decide
private theorem tupleChecked2256 : (List.range 24).all (fun t => tupleTest (2256+t)) = true := by decide
private theorem tupleChecked2280 : (List.range 24).all (fun t => tupleTest (2280+t)) = true := by decide
private theorem tupleChecked2304 : (List.range 24).all (fun t => tupleTest (2304+t)) = true := by decide
private theorem tupleChecked2328 : (List.range 24).all (fun t => tupleTest (2328+t)) = true := by decide
private theorem tupleChecked2352 : (List.range 24).all (fun t => tupleTest (2352+t)) = true := by decide
private theorem tupleChecked2376 : (List.range 24).all (fun t => tupleTest (2376+t)) = true := by decide
private theorem tupleChecked2400 : (List.range 24).all (fun t => tupleTest (2400+t)) = true := by decide
private theorem tupleChecked2424 : (List.range 24).all (fun t => tupleTest (2424+t)) = true := by decide
private theorem tupleChecked2448 : (List.range 24).all (fun t => tupleTest (2448+t)) = true := by decide
private theorem tupleChecked2472 : (List.range 24).all (fun t => tupleTest (2472+t)) = true := by decide
private theorem tupleChecked2496 : (List.range 24).all (fun t => tupleTest (2496+t)) = true := by decide
private theorem tupleChecked2520 : (List.range 24).all (fun t => tupleTest (2520+t)) = true := by decide
private theorem tupleChecked2544 : (List.range 24).all (fun t => tupleTest (2544+t)) = true := by decide
private theorem tupleChecked2568 : (List.range 24).all (fun t => tupleTest (2568+t)) = true := by decide
private theorem tupleChecked2592 : (List.range 24).all (fun t => tupleTest (2592+t)) = true := by decide
private theorem tupleChecked2616 : (List.range 24).all (fun t => tupleTest (2616+t)) = true := by decide
private theorem tupleChecked2640 : (List.range 24).all (fun t => tupleTest (2640+t)) = true := by decide
private theorem tupleChecked2664 : (List.range 24).all (fun t => tupleTest (2664+t)) = true := by decide
private theorem tupleChecked2688 : (List.range 24).all (fun t => tupleTest (2688+t)) = true := by decide
private theorem tupleChecked2712 : (List.range 24).all (fun t => tupleTest (2712+t)) = true := by decide
private theorem tupleChecked2736 : (List.range 24).all (fun t => tupleTest (2736+t)) = true := by decide
private theorem tupleChecked2760 : (List.range 24).all (fun t => tupleTest (2760+t)) = true := by decide
private theorem tupleChecked2784 : (List.range 24).all (fun t => tupleTest (2784+t)) = true := by decide
private theorem tupleChecked2808 : (List.range 24).all (fun t => tupleTest (2808+t)) = true := by decide
private theorem tupleChecked2832 : (List.range 24).all (fun t => tupleTest (2832+t)) = true := by decide
private theorem tupleChecked2856 : (List.range 24).all (fun t => tupleTest (2856+t)) = true := by decide
private theorem tupleChecked2880 : (List.range 24).all (fun t => tupleTest (2880+t)) = true := by decide
private theorem tupleChecked2904 : (List.range 24).all (fun t => tupleTest (2904+t)) = true := by decide
private theorem tupleChecked2928 : (List.range 24).all (fun t => tupleTest (2928+t)) = true := by decide
private theorem tupleChecked2952 : (List.range 24).all (fun t => tupleTest (2952+t)) = true := by decide
private theorem tupleChecked2976 : (List.range 24).all (fun t => tupleTest (2976+t)) = true := by decide
private theorem tupleChecked3000 : (List.range 24).all (fun t => tupleTest (3000+t)) = true := by decide
private theorem tupleChecked3024 : (List.range 24).all (fun t => tupleTest (3024+t)) = true := by decide
private theorem tupleChecked3048 : (List.range 24).all (fun t => tupleTest (3048+t)) = true := by decide
private theorem tupleChecked3072 : (List.range 24).all (fun t => tupleTest (3072+t)) = true := by decide
private theorem tupleChecked3096 : (List.range 24).all (fun t => tupleTest (3096+t)) = true := by decide
private theorem tupleChecked3120 : (List.range 24).all (fun t => tupleTest (3120+t)) = true := by decide
private theorem tupleChecked3144 : (List.range 24).all (fun t => tupleTest (3144+t)) = true := by decide
private theorem tupleChecked3168 : (List.range 24).all (fun t => tupleTest (3168+t)) = true := by decide
private theorem tupleChecked3192 : (List.range 24).all (fun t => tupleTest (3192+t)) = true := by decide
private theorem tupleChecked3216 : (List.range 24).all (fun t => tupleTest (3216+t)) = true := by decide
private theorem tupleChecked3240 : (List.range 24).all (fun t => tupleTest (3240+t)) = true := by decide
private theorem tupleChecked3264 : (List.range 24).all (fun t => tupleTest (3264+t)) = true := by decide
private theorem tupleChecked3288 : (List.range 24).all (fun t => tupleTest (3288+t)) = true := by decide
private theorem tupleChecked3312 : (List.range 24).all (fun t => tupleTest (3312+t)) = true := by decide
private theorem tupleChecked3336 : (List.range 24).all (fun t => tupleTest (3336+t)) = true := by decide
private theorem tupleChecked3360 : (List.range 24).all (fun t => tupleTest (3360+t)) = true := by decide
private theorem tupleChecked3384 : (List.range 24).all (fun t => tupleTest (3384+t)) = true := by decide
private theorem tupleChecked3408 : (List.range 24).all (fun t => tupleTest (3408+t)) = true := by decide
private theorem tupleChecked3432 : (List.range 24).all (fun t => tupleTest (3432+t)) = true := by decide
private theorem tupleChecked3456 : (List.range 24).all (fun t => tupleTest (3456+t)) = true := by decide
private theorem tupleChecked3480 : (List.range 24).all (fun t => tupleTest (3480+t)) = true := by decide
private theorem tupleChecked3504 : (List.range 24).all (fun t => tupleTest (3504+t)) = true := by decide
private theorem tupleChecked3528 : (List.range 24).all (fun t => tupleTest (3528+t)) = true := by decide
private theorem tupleChecked3552 : (List.range 24).all (fun t => tupleTest (3552+t)) = true := by decide
private theorem tupleChecked3576 : (List.range 24).all (fun t => tupleTest (3576+t)) = true := by decide
private theorem tupleChecked3600 : (List.range 24).all (fun t => tupleTest (3600+t)) = true := by decide
private theorem tupleChecked3624 : (List.range 24).all (fun t => tupleTest (3624+t)) = true := by decide
private theorem tupleChecked3648 : (List.range 24).all (fun t => tupleTest (3648+t)) = true := by decide
private theorem tupleChecked3672 : (List.range 24).all (fun t => tupleTest (3672+t)) = true := by decide
private theorem tupleChecked3696 : (List.range 24).all (fun t => tupleTest (3696+t)) = true := by decide
private theorem tupleChecked3720 : (List.range 24).all (fun t => tupleTest (3720+t)) = true := by decide
private theorem tupleChecked3744 : (List.range 24).all (fun t => tupleTest (3744+t)) = true := by decide
private theorem tupleChecked3768 : (List.range 24).all (fun t => tupleTest (3768+t)) = true := by decide
private theorem tupleChecked3792 : (List.range 24).all (fun t => tupleTest (3792+t)) = true := by decide
private theorem tupleChecked3816 : (List.range 24).all (fun t => tupleTest (3816+t)) = true := by decide
private theorem tupleChecked3840 : (List.range 24).all (fun t => tupleTest (3840+t)) = true := by decide
private theorem tupleChecked3864 : (List.range 24).all (fun t => tupleTest (3864+t)) = true := by decide
private theorem tupleChecked3888 : (List.range 24).all (fun t => tupleTest (3888+t)) = true := by decide
private theorem tupleChecked3912 : (List.range 24).all (fun t => tupleTest (3912+t)) = true := by decide
private theorem tupleChecked3936 : (List.range 24).all (fun t => tupleTest (3936+t)) = true := by decide
private theorem tupleChecked3960 : (List.range 24).all (fun t => tupleTest (3960+t)) = true := by decide
private theorem tupleChecked3984 : (List.range 24).all (fun t => tupleTest (3984+t)) = true := by decide
private theorem tupleChecked4008 : (List.range 24).all (fun t => tupleTest (4008+t)) = true := by decide
private theorem tupleChecked4032 : (List.range 24).all (fun t => tupleTest (4032+t)) = true := by decide
private theorem tupleChecked4056 : (List.range 24).all (fun t => tupleTest (4056+t)) = true := by decide
private theorem tupleChecked4080 : (List.range 24).all (fun t => tupleTest (4080+t)) = true := by decide
private theorem tupleChecked4104 : (List.range 24).all (fun t => tupleTest (4104+t)) = true := by decide
private theorem tupleChecked4128 : (List.range 24).all (fun t => tupleTest (4128+t)) = true := by decide
private theorem tupleChecked4152 : (List.range 24).all (fun t => tupleTest (4152+t)) = true := by decide
private theorem tupleChecked4176 : (List.range 24).all (fun t => tupleTest (4176+t)) = true := by decide
private theorem tupleChecked4200 : (List.range 24).all (fun t => tupleTest (4200+t)) = true := by decide
private theorem tupleChecked4224 : (List.range 24).all (fun t => tupleTest (4224+t)) = true := by decide
private theorem tupleChecked4248 : (List.range 24).all (fun t => tupleTest (4248+t)) = true := by decide
private theorem tupleChecked4272 : (List.range 24).all (fun t => tupleTest (4272+t)) = true := by decide
private theorem tupleChecked4296 : (List.range 24).all (fun t => tupleTest (4296+t)) = true := by decide
private theorem tupleChecked4320 : (List.range 24).all (fun t => tupleTest (4320+t)) = true := by decide
private theorem tupleChecked4344 : (List.range 24).all (fun t => tupleTest (4344+t)) = true := by decide
private theorem tupleChecked4368 : (List.range 24).all (fun t => tupleTest (4368+t)) = true := by decide
private theorem tupleChecked4392 : (List.range 24).all (fun t => tupleTest (4392+t)) = true := by decide
private theorem tupleChecked4416 : (List.range 24).all (fun t => tupleTest (4416+t)) = true := by decide
private theorem tupleChecked4440 : (List.range 24).all (fun t => tupleTest (4440+t)) = true := by decide
private theorem tupleChecked4464 : (List.range 24).all (fun t => tupleTest (4464+t)) = true := by decide
private theorem tupleChecked4488 : (List.range 24).all (fun t => tupleTest (4488+t)) = true := by decide
private theorem tupleChecked4512 : (List.range 24).all (fun t => tupleTest (4512+t)) = true := by decide
private theorem tupleChecked4536 : (List.range 24).all (fun t => tupleTest (4536+t)) = true := by decide
private theorem tupleChecked4560 : (List.range 24).all (fun t => tupleTest (4560+t)) = true := by decide
private theorem tupleChecked4584 : (List.range 24).all (fun t => tupleTest (4584+t)) = true := by decide
private theorem tupleChecked4608 : (List.range 24).all (fun t => tupleTest (4608+t)) = true := by decide
private theorem tupleChecked4632 : (List.range 24).all (fun t => tupleTest (4632+t)) = true := by decide
private theorem tupleChecked4656 : (List.range 24).all (fun t => tupleTest (4656+t)) = true := by decide
private theorem tupleChecked4680 : (List.range 24).all (fun t => tupleTest (4680+t)) = true := by decide
private theorem tupleChecked4704 : (List.range 24).all (fun t => tupleTest (4704+t)) = true := by decide
private theorem tupleChecked4728 : (List.range 24).all (fun t => tupleTest (4728+t)) = true := by decide
private theorem tupleChecked4752 : (List.range 24).all (fun t => tupleTest (4752+t)) = true := by decide
private theorem tupleChecked4776 : (List.range 24).all (fun t => tupleTest (4776+t)) = true := by decide
private theorem tupleChecked4800 : (List.range 24).all (fun t => tupleTest (4800+t)) = true := by decide
private theorem tupleChecked4824 : (List.range 24).all (fun t => tupleTest (4824+t)) = true := by decide
private theorem tupleChecked4848 : (List.range 24).all (fun t => tupleTest (4848+t)) = true := by decide
private theorem tupleChecked4872 : (List.range 24).all (fun t => tupleTest (4872+t)) = true := by decide
private theorem tupleChecked4896 : (List.range 24).all (fun t => tupleTest (4896+t)) = true := by decide
private theorem tupleChecked4920 : (List.range 24).all (fun t => tupleTest (4920+t)) = true := by decide
private theorem tupleChecked4944 : (List.range 24).all (fun t => tupleTest (4944+t)) = true := by decide
private theorem tupleChecked4968 : (List.range 24).all (fun t => tupleTest (4968+t)) = true := by decide
private theorem tupleChecked4992 : (List.range 24).all (fun t => tupleTest (4992+t)) = true := by decide
private theorem tupleChecked5016 : (List.range 24).all (fun t => tupleTest (5016+t)) = true := by decide
private theorem tupleChecked5040 : (List.range 24).all (fun t => tupleTest (5040+t)) = true := by decide
private theorem tupleChecked5064 : (List.range 24).all (fun t => tupleTest (5064+t)) = true := by decide
private theorem tupleChecked5088 : (List.range 24).all (fun t => tupleTest (5088+t)) = true := by decide
private theorem tupleChecked5112 : (List.range 24).all (fun t => tupleTest (5112+t)) = true := by decide
private theorem tupleChecked5136 : (List.range 24).all (fun t => tupleTest (5136+t)) = true := by decide
private theorem tupleChecked5160 : (List.range 24).all (fun t => tupleTest (5160+t)) = true := by decide
private theorem tupleChecked5184 : (List.range 24).all (fun t => tupleTest (5184+t)) = true := by decide
private theorem tupleChecked5208 : (List.range 24).all (fun t => tupleTest (5208+t)) = true := by decide
private theorem tupleChecked5232 : (List.range 24).all (fun t => tupleTest (5232+t)) = true := by decide
private theorem tupleChecked5256 : (List.range 24).all (fun t => tupleTest (5256+t)) = true := by decide
private theorem tupleChecked5280 : (List.range 24).all (fun t => tupleTest (5280+t)) = true := by decide
private theorem tupleChecked5304 : (List.range 24).all (fun t => tupleTest (5304+t)) = true := by decide
private theorem tupleChecked5328 : (List.range 24).all (fun t => tupleTest (5328+t)) = true := by decide
private theorem tupleChecked5352 : (List.range 24).all (fun t => tupleTest (5352+t)) = true := by decide
private theorem tupleChecked5376 : (List.range 24).all (fun t => tupleTest (5376+t)) = true := by decide
private theorem tupleChecked5400 : (List.range 24).all (fun t => tupleTest (5400+t)) = true := by decide
private theorem tupleChecked5424 : (List.range 24).all (fun t => tupleTest (5424+t)) = true := by decide
private theorem tupleChecked5448 : (List.range 24).all (fun t => tupleTest (5448+t)) = true := by decide
private theorem tupleChecked5472 : (List.range 24).all (fun t => tupleTest (5472+t)) = true := by decide
private theorem tupleChecked5496 : (List.range 24).all (fun t => tupleTest (5496+t)) = true := by decide
private theorem tupleChecked5520 : (List.range 24).all (fun t => tupleTest (5520+t)) = true := by decide
private theorem tupleChecked5544 : (List.range 24).all (fun t => tupleTest (5544+t)) = true := by decide
private theorem tupleChecked5568 : (List.range 24).all (fun t => tupleTest (5568+t)) = true := by decide
private theorem tupleChecked5592 : (List.range 24).all (fun t => tupleTest (5592+t)) = true := by decide
private theorem tupleChecked5616 : (List.range 24).all (fun t => tupleTest (5616+t)) = true := by decide
private theorem tupleChecked5640 : (List.range 24).all (fun t => tupleTest (5640+t)) = true := by decide
private theorem tupleChecked5664 : (List.range 24).all (fun t => tupleTest (5664+t)) = true := by decide
private theorem tupleChecked5688 : (List.range 24).all (fun t => tupleTest (5688+t)) = true := by decide
private theorem tupleChecked5712 : (List.range 24).all (fun t => tupleTest (5712+t)) = true := by decide
private theorem tupleChecked5736 : (List.range 24).all (fun t => tupleTest (5736+t)) = true := by decide
private theorem tupleChecked5760 : (List.range 24).all (fun t => tupleTest (5760+t)) = true := by decide
private theorem tupleChecked5784 : (List.range 24).all (fun t => tupleTest (5784+t)) = true := by decide
private theorem tupleChecked5808 : (List.range 24).all (fun t => tupleTest (5808+t)) = true := by decide
private theorem tupleChecked5832 : (List.range 24).all (fun t => tupleTest (5832+t)) = true := by decide
private theorem tupleChecked5856 : (List.range 24).all (fun t => tupleTest (5856+t)) = true := by decide
private theorem tupleChecked5880 : (List.range 24).all (fun t => tupleTest (5880+t)) = true := by decide
private theorem tupleChecked5904 : (List.range 24).all (fun t => tupleTest (5904+t)) = true := by decide
private theorem tupleChecked5928 : (List.range 24).all (fun t => tupleTest (5928+t)) = true := by decide
private theorem tupleChecked5952 : (List.range 24).all (fun t => tupleTest (5952+t)) = true := by decide
private theorem tupleChecked5976 : (List.range 24).all (fun t => tupleTest (5976+t)) = true := by decide
private theorem tupleChecked6000 : (List.range 24).all (fun t => tupleTest (6000+t)) = true := by decide
private theorem tupleChecked6024 : (List.range 24).all (fun t => tupleTest (6024+t)) = true := by decide
private theorem tupleChecked6048 : (List.range 24).all (fun t => tupleTest (6048+t)) = true := by decide
private theorem tupleChecked6072 : (List.range 24).all (fun t => tupleTest (6072+t)) = true := by decide
private theorem tupleChecked6096 : (List.range 24).all (fun t => tupleTest (6096+t)) = true := by decide
private theorem tupleChecked6120 : (List.range 24).all (fun t => tupleTest (6120+t)) = true := by decide
private theorem tupleChecked6144 : (List.range 24).all (fun t => tupleTest (6144+t)) = true := by decide
private theorem tupleChecked6168 : (List.range 24).all (fun t => tupleTest (6168+t)) = true := by decide
private theorem tupleChecked6192 : (List.range 24).all (fun t => tupleTest (6192+t)) = true := by decide
private theorem tupleChecked6216 : (List.range 24).all (fun t => tupleTest (6216+t)) = true := by decide
private theorem tupleChecked6240 : (List.range 24).all (fun t => tupleTest (6240+t)) = true := by decide
private theorem tupleChecked6264 : (List.range 24).all (fun t => tupleTest (6264+t)) = true := by decide
private theorem tupleChecked6288 : (List.range 24).all (fun t => tupleTest (6288+t)) = true := by decide
private theorem tupleChecked6312 : (List.range 24).all (fun t => tupleTest (6312+t)) = true := by decide
private theorem tupleChecked6336 : (List.range 24).all (fun t => tupleTest (6336+t)) = true := by decide
private theorem tupleChecked6360 : (List.range 24).all (fun t => tupleTest (6360+t)) = true := by decide
private theorem tupleChecked6384 : (List.range 24).all (fun t => tupleTest (6384+t)) = true := by decide
private theorem tupleChecked6408 : (List.range 24).all (fun t => tupleTest (6408+t)) = true := by decide
private theorem tupleChecked6432 : (List.range 24).all (fun t => tupleTest (6432+t)) = true := by decide
private theorem tupleChecked6456 : (List.range 24).all (fun t => tupleTest (6456+t)) = true := by decide
private theorem tupleChecked6480 : (List.range 24).all (fun t => tupleTest (6480+t)) = true := by decide
private theorem tupleChecked6504 : (List.range 24).all (fun t => tupleTest (6504+t)) = true := by decide
private theorem tupleChecked6528 : (List.range 24).all (fun t => tupleTest (6528+t)) = true := by decide
private theorem tupleChecked6552 : (List.range 24).all (fun t => tupleTest (6552+t)) = true := by decide
private theorem tupleChecked6576 : (List.range 24).all (fun t => tupleTest (6576+t)) = true := by decide
private theorem tupleChecked6600 : (List.range 24).all (fun t => tupleTest (6600+t)) = true := by decide
private theorem tupleChecked6624 : (List.range 24).all (fun t => tupleTest (6624+t)) = true := by decide
private theorem tupleChecked6648 : (List.range 24).all (fun t => tupleTest (6648+t)) = true := by decide
private theorem tupleChecked6672 : (List.range 24).all (fun t => tupleTest (6672+t)) = true := by decide
private theorem tupleChecked6696 : (List.range 24).all (fun t => tupleTest (6696+t)) = true := by decide
private theorem tupleChecked6720 : (List.range 24).all (fun t => tupleTest (6720+t)) = true := by decide
private theorem tupleChecked6744 : (List.range 24).all (fun t => tupleTest (6744+t)) = true := by decide
private theorem tupleChecked6768 : (List.range 24).all (fun t => tupleTest (6768+t)) = true := by decide
private theorem tupleChecked6792 : (List.range 24).all (fun t => tupleTest (6792+t)) = true := by decide
private theorem tupleChecked6816 : (List.range 24).all (fun t => tupleTest (6816+t)) = true := by decide
private theorem tupleChecked6840 : (List.range 24).all (fun t => tupleTest (6840+t)) = true := by decide
private theorem tupleChecked6864 : (List.range 24).all (fun t => tupleTest (6864+t)) = true := by decide
private theorem tupleChecked6888 : (List.range 24).all (fun t => tupleTest (6888+t)) = true := by decide
private theorem tupleChecked6912 : (List.range 24).all (fun t => tupleTest (6912+t)) = true := by decide
private theorem tupleChecked6936 : (List.range 24).all (fun t => tupleTest (6936+t)) = true := by decide
private theorem tupleChecked6960 : (List.range 24).all (fun t => tupleTest (6960+t)) = true := by decide
private theorem tupleChecked6984 : (List.range 24).all (fun t => tupleTest (6984+t)) = true := by decide
private theorem tupleChecked7008 : (List.range 24).all (fun t => tupleTest (7008+t)) = true := by decide
private theorem tupleChecked7032 : (List.range 24).all (fun t => tupleTest (7032+t)) = true := by decide
private theorem tupleChecked7056 : (List.range 24).all (fun t => tupleTest (7056+t)) = true := by decide
private theorem tupleChecked7080 : (List.range 24).all (fun t => tupleTest (7080+t)) = true := by decide
private theorem tupleChecked7104 : (List.range 24).all (fun t => tupleTest (7104+t)) = true := by decide
private theorem tupleChecked7128 : (List.range 24).all (fun t => tupleTest (7128+t)) = true := by decide
private theorem tupleChecked7152 : (List.range 24).all (fun t => tupleTest (7152+t)) = true := by decide
private theorem tupleChecked7176 : (List.range 24).all (fun t => tupleTest (7176+t)) = true := by decide
private theorem tupleChecked7200 : (List.range 24).all (fun t => tupleTest (7200+t)) = true := by decide
private theorem tupleChecked7224 : (List.range 24).all (fun t => tupleTest (7224+t)) = true := by decide
private theorem tupleChecked7248 : (List.range 24).all (fun t => tupleTest (7248+t)) = true := by decide
private theorem tupleChecked7272 : (List.range 24).all (fun t => tupleTest (7272+t)) = true := by decide
private theorem tupleChecked7296 : (List.range 24).all (fun t => tupleTest (7296+t)) = true := by decide
private theorem tupleChecked7320 : (List.range 24).all (fun t => tupleTest (7320+t)) = true := by decide
private theorem tupleChecked7344 : (List.range 24).all (fun t => tupleTest (7344+t)) = true := by decide
private theorem tupleChecked7368 : (List.range 24).all (fun t => tupleTest (7368+t)) = true := by decide
private theorem tupleChecked7392 : (List.range 24).all (fun t => tupleTest (7392+t)) = true := by decide
private theorem tupleChecked7416 : (List.range 24).all (fun t => tupleTest (7416+t)) = true := by decide
private theorem tupleChecked7440 : (List.range 24).all (fun t => tupleTest (7440+t)) = true := by decide
private theorem tupleChecked7464 : (List.range 24).all (fun t => tupleTest (7464+t)) = true := by decide
private theorem tupleChecked7488 : (List.range 24).all (fun t => tupleTest (7488+t)) = true := by decide
private theorem tupleChecked7512 : (List.range 24).all (fun t => tupleTest (7512+t)) = true := by decide
private theorem tupleChecked7536 : (List.range 24).all (fun t => tupleTest (7536+t)) = true := by decide
private theorem tupleChecked7560 : (List.range 24).all (fun t => tupleTest (7560+t)) = true := by decide
private theorem tupleChecked7584 : (List.range 24).all (fun t => tupleTest (7584+t)) = true := by decide
private theorem tupleChecked7608 : (List.range 24).all (fun t => tupleTest (7608+t)) = true := by decide
private theorem tupleChecked7632 : (List.range 24).all (fun t => tupleTest (7632+t)) = true := by decide
private theorem tupleChecked7656 : (List.range 24).all (fun t => tupleTest (7656+t)) = true := by decide
private theorem tupleChecked7680 : (List.range 24).all (fun t => tupleTest (7680+t)) = true := by decide
private theorem tupleChecked7704 : (List.range 24).all (fun t => tupleTest (7704+t)) = true := by decide
private theorem tupleChecked7728 : (List.range 24).all (fun t => tupleTest (7728+t)) = true := by decide
private theorem tupleChecked7752 : (List.range 24).all (fun t => tupleTest (7752+t)) = true := by decide
private theorem tupleChecked (r : Nat) (hr : r < 7776) : tupleTest r = true := by
  by_cases cut : r < 3888
  ·
    by_cases cut : r < 1944
    ·
      by_cases cut : r < 960
      ·
        by_cases cut : r < 480
        ·
          by_cases cut : r < 240
          ·
            by_cases cut : r < 120
            ·
              by_cases cut : r < 48
              ·
                by_cases cut : r < 24
                ·
                  have h := List.all_eq_true.mp tupleChecked0 (r-0) (List.mem_range.mpr (by omega))
                  simpa only [show 0+(r-0)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked24 (r-24) (List.mem_range.mpr (by omega))
                  simpa only [show 24+(r-24)=r by omega] using h
              ·
                by_cases cut : r < 72
                ·
                  have h := List.all_eq_true.mp tupleChecked48 (r-48) (List.mem_range.mpr (by omega))
                  simpa only [show 48+(r-48)=r by omega] using h
                ·
                  by_cases cut : r < 96
                  ·
                    have h := List.all_eq_true.mp tupleChecked72 (r-72) (List.mem_range.mpr (by omega))
                    simpa only [show 72+(r-72)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked96 (r-96) (List.mem_range.mpr (by omega))
                    simpa only [show 96+(r-96)=r by omega] using h
            ·
              by_cases cut : r < 168
              ·
                by_cases cut : r < 144
                ·
                  have h := List.all_eq_true.mp tupleChecked120 (r-120) (List.mem_range.mpr (by omega))
                  simpa only [show 120+(r-120)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked144 (r-144) (List.mem_range.mpr (by omega))
                  simpa only [show 144+(r-144)=r by omega] using h
              ·
                by_cases cut : r < 192
                ·
                  have h := List.all_eq_true.mp tupleChecked168 (r-168) (List.mem_range.mpr (by omega))
                  simpa only [show 168+(r-168)=r by omega] using h
                ·
                  by_cases cut : r < 216
                  ·
                    have h := List.all_eq_true.mp tupleChecked192 (r-192) (List.mem_range.mpr (by omega))
                    simpa only [show 192+(r-192)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked216 (r-216) (List.mem_range.mpr (by omega))
                    simpa only [show 216+(r-216)=r by omega] using h
          ·
            by_cases cut : r < 360
            ·
              by_cases cut : r < 288
              ·
                by_cases cut : r < 264
                ·
                  have h := List.all_eq_true.mp tupleChecked240 (r-240) (List.mem_range.mpr (by omega))
                  simpa only [show 240+(r-240)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked264 (r-264) (List.mem_range.mpr (by omega))
                  simpa only [show 264+(r-264)=r by omega] using h
              ·
                by_cases cut : r < 312
                ·
                  have h := List.all_eq_true.mp tupleChecked288 (r-288) (List.mem_range.mpr (by omega))
                  simpa only [show 288+(r-288)=r by omega] using h
                ·
                  by_cases cut : r < 336
                  ·
                    have h := List.all_eq_true.mp tupleChecked312 (r-312) (List.mem_range.mpr (by omega))
                    simpa only [show 312+(r-312)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked336 (r-336) (List.mem_range.mpr (by omega))
                    simpa only [show 336+(r-336)=r by omega] using h
            ·
              by_cases cut : r < 408
              ·
                by_cases cut : r < 384
                ·
                  have h := List.all_eq_true.mp tupleChecked360 (r-360) (List.mem_range.mpr (by omega))
                  simpa only [show 360+(r-360)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked384 (r-384) (List.mem_range.mpr (by omega))
                  simpa only [show 384+(r-384)=r by omega] using h
              ·
                by_cases cut : r < 432
                ·
                  have h := List.all_eq_true.mp tupleChecked408 (r-408) (List.mem_range.mpr (by omega))
                  simpa only [show 408+(r-408)=r by omega] using h
                ·
                  by_cases cut : r < 456
                  ·
                    have h := List.all_eq_true.mp tupleChecked432 (r-432) (List.mem_range.mpr (by omega))
                    simpa only [show 432+(r-432)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked456 (r-456) (List.mem_range.mpr (by omega))
                    simpa only [show 456+(r-456)=r by omega] using h
        ·
          by_cases cut : r < 720
          ·
            by_cases cut : r < 600
            ·
              by_cases cut : r < 528
              ·
                by_cases cut : r < 504
                ·
                  have h := List.all_eq_true.mp tupleChecked480 (r-480) (List.mem_range.mpr (by omega))
                  simpa only [show 480+(r-480)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked504 (r-504) (List.mem_range.mpr (by omega))
                  simpa only [show 504+(r-504)=r by omega] using h
              ·
                by_cases cut : r < 552
                ·
                  have h := List.all_eq_true.mp tupleChecked528 (r-528) (List.mem_range.mpr (by omega))
                  simpa only [show 528+(r-528)=r by omega] using h
                ·
                  by_cases cut : r < 576
                  ·
                    have h := List.all_eq_true.mp tupleChecked552 (r-552) (List.mem_range.mpr (by omega))
                    simpa only [show 552+(r-552)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked576 (r-576) (List.mem_range.mpr (by omega))
                    simpa only [show 576+(r-576)=r by omega] using h
            ·
              by_cases cut : r < 648
              ·
                by_cases cut : r < 624
                ·
                  have h := List.all_eq_true.mp tupleChecked600 (r-600) (List.mem_range.mpr (by omega))
                  simpa only [show 600+(r-600)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked624 (r-624) (List.mem_range.mpr (by omega))
                  simpa only [show 624+(r-624)=r by omega] using h
              ·
                by_cases cut : r < 672
                ·
                  have h := List.all_eq_true.mp tupleChecked648 (r-648) (List.mem_range.mpr (by omega))
                  simpa only [show 648+(r-648)=r by omega] using h
                ·
                  by_cases cut : r < 696
                  ·
                    have h := List.all_eq_true.mp tupleChecked672 (r-672) (List.mem_range.mpr (by omega))
                    simpa only [show 672+(r-672)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked696 (r-696) (List.mem_range.mpr (by omega))
                    simpa only [show 696+(r-696)=r by omega] using h
          ·
            by_cases cut : r < 840
            ·
              by_cases cut : r < 768
              ·
                by_cases cut : r < 744
                ·
                  have h := List.all_eq_true.mp tupleChecked720 (r-720) (List.mem_range.mpr (by omega))
                  simpa only [show 720+(r-720)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked744 (r-744) (List.mem_range.mpr (by omega))
                  simpa only [show 744+(r-744)=r by omega] using h
              ·
                by_cases cut : r < 792
                ·
                  have h := List.all_eq_true.mp tupleChecked768 (r-768) (List.mem_range.mpr (by omega))
                  simpa only [show 768+(r-768)=r by omega] using h
                ·
                  by_cases cut : r < 816
                  ·
                    have h := List.all_eq_true.mp tupleChecked792 (r-792) (List.mem_range.mpr (by omega))
                    simpa only [show 792+(r-792)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked816 (r-816) (List.mem_range.mpr (by omega))
                    simpa only [show 816+(r-816)=r by omega] using h
            ·
              by_cases cut : r < 888
              ·
                by_cases cut : r < 864
                ·
                  have h := List.all_eq_true.mp tupleChecked840 (r-840) (List.mem_range.mpr (by omega))
                  simpa only [show 840+(r-840)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked864 (r-864) (List.mem_range.mpr (by omega))
                  simpa only [show 864+(r-864)=r by omega] using h
              ·
                by_cases cut : r < 912
                ·
                  have h := List.all_eq_true.mp tupleChecked888 (r-888) (List.mem_range.mpr (by omega))
                  simpa only [show 888+(r-888)=r by omega] using h
                ·
                  by_cases cut : r < 936
                  ·
                    have h := List.all_eq_true.mp tupleChecked912 (r-912) (List.mem_range.mpr (by omega))
                    simpa only [show 912+(r-912)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked936 (r-936) (List.mem_range.mpr (by omega))
                    simpa only [show 936+(r-936)=r by omega] using h
      ·
        by_cases cut : r < 1440
        ·
          by_cases cut : r < 1200
          ·
            by_cases cut : r < 1080
            ·
              by_cases cut : r < 1008
              ·
                by_cases cut : r < 984
                ·
                  have h := List.all_eq_true.mp tupleChecked960 (r-960) (List.mem_range.mpr (by omega))
                  simpa only [show 960+(r-960)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked984 (r-984) (List.mem_range.mpr (by omega))
                  simpa only [show 984+(r-984)=r by omega] using h
              ·
                by_cases cut : r < 1032
                ·
                  have h := List.all_eq_true.mp tupleChecked1008 (r-1008) (List.mem_range.mpr (by omega))
                  simpa only [show 1008+(r-1008)=r by omega] using h
                ·
                  by_cases cut : r < 1056
                  ·
                    have h := List.all_eq_true.mp tupleChecked1032 (r-1032) (List.mem_range.mpr (by omega))
                    simpa only [show 1032+(r-1032)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked1056 (r-1056) (List.mem_range.mpr (by omega))
                    simpa only [show 1056+(r-1056)=r by omega] using h
            ·
              by_cases cut : r < 1128
              ·
                by_cases cut : r < 1104
                ·
                  have h := List.all_eq_true.mp tupleChecked1080 (r-1080) (List.mem_range.mpr (by omega))
                  simpa only [show 1080+(r-1080)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked1104 (r-1104) (List.mem_range.mpr (by omega))
                  simpa only [show 1104+(r-1104)=r by omega] using h
              ·
                by_cases cut : r < 1152
                ·
                  have h := List.all_eq_true.mp tupleChecked1128 (r-1128) (List.mem_range.mpr (by omega))
                  simpa only [show 1128+(r-1128)=r by omega] using h
                ·
                  by_cases cut : r < 1176
                  ·
                    have h := List.all_eq_true.mp tupleChecked1152 (r-1152) (List.mem_range.mpr (by omega))
                    simpa only [show 1152+(r-1152)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked1176 (r-1176) (List.mem_range.mpr (by omega))
                    simpa only [show 1176+(r-1176)=r by omega] using h
          ·
            by_cases cut : r < 1320
            ·
              by_cases cut : r < 1248
              ·
                by_cases cut : r < 1224
                ·
                  have h := List.all_eq_true.mp tupleChecked1200 (r-1200) (List.mem_range.mpr (by omega))
                  simpa only [show 1200+(r-1200)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked1224 (r-1224) (List.mem_range.mpr (by omega))
                  simpa only [show 1224+(r-1224)=r by omega] using h
              ·
                by_cases cut : r < 1272
                ·
                  have h := List.all_eq_true.mp tupleChecked1248 (r-1248) (List.mem_range.mpr (by omega))
                  simpa only [show 1248+(r-1248)=r by omega] using h
                ·
                  by_cases cut : r < 1296
                  ·
                    have h := List.all_eq_true.mp tupleChecked1272 (r-1272) (List.mem_range.mpr (by omega))
                    simpa only [show 1272+(r-1272)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked1296 (r-1296) (List.mem_range.mpr (by omega))
                    simpa only [show 1296+(r-1296)=r by omega] using h
            ·
              by_cases cut : r < 1368
              ·
                by_cases cut : r < 1344
                ·
                  have h := List.all_eq_true.mp tupleChecked1320 (r-1320) (List.mem_range.mpr (by omega))
                  simpa only [show 1320+(r-1320)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked1344 (r-1344) (List.mem_range.mpr (by omega))
                  simpa only [show 1344+(r-1344)=r by omega] using h
              ·
                by_cases cut : r < 1392
                ·
                  have h := List.all_eq_true.mp tupleChecked1368 (r-1368) (List.mem_range.mpr (by omega))
                  simpa only [show 1368+(r-1368)=r by omega] using h
                ·
                  by_cases cut : r < 1416
                  ·
                    have h := List.all_eq_true.mp tupleChecked1392 (r-1392) (List.mem_range.mpr (by omega))
                    simpa only [show 1392+(r-1392)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked1416 (r-1416) (List.mem_range.mpr (by omega))
                    simpa only [show 1416+(r-1416)=r by omega] using h
        ·
          by_cases cut : r < 1680
          ·
            by_cases cut : r < 1560
            ·
              by_cases cut : r < 1488
              ·
                by_cases cut : r < 1464
                ·
                  have h := List.all_eq_true.mp tupleChecked1440 (r-1440) (List.mem_range.mpr (by omega))
                  simpa only [show 1440+(r-1440)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked1464 (r-1464) (List.mem_range.mpr (by omega))
                  simpa only [show 1464+(r-1464)=r by omega] using h
              ·
                by_cases cut : r < 1512
                ·
                  have h := List.all_eq_true.mp tupleChecked1488 (r-1488) (List.mem_range.mpr (by omega))
                  simpa only [show 1488+(r-1488)=r by omega] using h
                ·
                  by_cases cut : r < 1536
                  ·
                    have h := List.all_eq_true.mp tupleChecked1512 (r-1512) (List.mem_range.mpr (by omega))
                    simpa only [show 1512+(r-1512)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked1536 (r-1536) (List.mem_range.mpr (by omega))
                    simpa only [show 1536+(r-1536)=r by omega] using h
            ·
              by_cases cut : r < 1608
              ·
                by_cases cut : r < 1584
                ·
                  have h := List.all_eq_true.mp tupleChecked1560 (r-1560) (List.mem_range.mpr (by omega))
                  simpa only [show 1560+(r-1560)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked1584 (r-1584) (List.mem_range.mpr (by omega))
                  simpa only [show 1584+(r-1584)=r by omega] using h
              ·
                by_cases cut : r < 1632
                ·
                  have h := List.all_eq_true.mp tupleChecked1608 (r-1608) (List.mem_range.mpr (by omega))
                  simpa only [show 1608+(r-1608)=r by omega] using h
                ·
                  by_cases cut : r < 1656
                  ·
                    have h := List.all_eq_true.mp tupleChecked1632 (r-1632) (List.mem_range.mpr (by omega))
                    simpa only [show 1632+(r-1632)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked1656 (r-1656) (List.mem_range.mpr (by omega))
                    simpa only [show 1656+(r-1656)=r by omega] using h
          ·
            by_cases cut : r < 1800
            ·
              by_cases cut : r < 1728
              ·
                by_cases cut : r < 1704
                ·
                  have h := List.all_eq_true.mp tupleChecked1680 (r-1680) (List.mem_range.mpr (by omega))
                  simpa only [show 1680+(r-1680)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked1704 (r-1704) (List.mem_range.mpr (by omega))
                  simpa only [show 1704+(r-1704)=r by omega] using h
              ·
                by_cases cut : r < 1752
                ·
                  have h := List.all_eq_true.mp tupleChecked1728 (r-1728) (List.mem_range.mpr (by omega))
                  simpa only [show 1728+(r-1728)=r by omega] using h
                ·
                  by_cases cut : r < 1776
                  ·
                    have h := List.all_eq_true.mp tupleChecked1752 (r-1752) (List.mem_range.mpr (by omega))
                    simpa only [show 1752+(r-1752)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked1776 (r-1776) (List.mem_range.mpr (by omega))
                    simpa only [show 1776+(r-1776)=r by omega] using h
            ·
              by_cases cut : r < 1872
              ·
                by_cases cut : r < 1824
                ·
                  have h := List.all_eq_true.mp tupleChecked1800 (r-1800) (List.mem_range.mpr (by omega))
                  simpa only [show 1800+(r-1800)=r by omega] using h
                ·
                  by_cases cut : r < 1848
                  ·
                    have h := List.all_eq_true.mp tupleChecked1824 (r-1824) (List.mem_range.mpr (by omega))
                    simpa only [show 1824+(r-1824)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked1848 (r-1848) (List.mem_range.mpr (by omega))
                    simpa only [show 1848+(r-1848)=r by omega] using h
              ·
                by_cases cut : r < 1896
                ·
                  have h := List.all_eq_true.mp tupleChecked1872 (r-1872) (List.mem_range.mpr (by omega))
                  simpa only [show 1872+(r-1872)=r by omega] using h
                ·
                  by_cases cut : r < 1920
                  ·
                    have h := List.all_eq_true.mp tupleChecked1896 (r-1896) (List.mem_range.mpr (by omega))
                    simpa only [show 1896+(r-1896)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked1920 (r-1920) (List.mem_range.mpr (by omega))
                    simpa only [show 1920+(r-1920)=r by omega] using h
    ·
      by_cases cut : r < 2904
      ·
        by_cases cut : r < 2424
        ·
          by_cases cut : r < 2184
          ·
            by_cases cut : r < 2064
            ·
              by_cases cut : r < 1992
              ·
                by_cases cut : r < 1968
                ·
                  have h := List.all_eq_true.mp tupleChecked1944 (r-1944) (List.mem_range.mpr (by omega))
                  simpa only [show 1944+(r-1944)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked1968 (r-1968) (List.mem_range.mpr (by omega))
                  simpa only [show 1968+(r-1968)=r by omega] using h
              ·
                by_cases cut : r < 2016
                ·
                  have h := List.all_eq_true.mp tupleChecked1992 (r-1992) (List.mem_range.mpr (by omega))
                  simpa only [show 1992+(r-1992)=r by omega] using h
                ·
                  by_cases cut : r < 2040
                  ·
                    have h := List.all_eq_true.mp tupleChecked2016 (r-2016) (List.mem_range.mpr (by omega))
                    simpa only [show 2016+(r-2016)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked2040 (r-2040) (List.mem_range.mpr (by omega))
                    simpa only [show 2040+(r-2040)=r by omega] using h
            ·
              by_cases cut : r < 2112
              ·
                by_cases cut : r < 2088
                ·
                  have h := List.all_eq_true.mp tupleChecked2064 (r-2064) (List.mem_range.mpr (by omega))
                  simpa only [show 2064+(r-2064)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked2088 (r-2088) (List.mem_range.mpr (by omega))
                  simpa only [show 2088+(r-2088)=r by omega] using h
              ·
                by_cases cut : r < 2136
                ·
                  have h := List.all_eq_true.mp tupleChecked2112 (r-2112) (List.mem_range.mpr (by omega))
                  simpa only [show 2112+(r-2112)=r by omega] using h
                ·
                  by_cases cut : r < 2160
                  ·
                    have h := List.all_eq_true.mp tupleChecked2136 (r-2136) (List.mem_range.mpr (by omega))
                    simpa only [show 2136+(r-2136)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked2160 (r-2160) (List.mem_range.mpr (by omega))
                    simpa only [show 2160+(r-2160)=r by omega] using h
          ·
            by_cases cut : r < 2304
            ·
              by_cases cut : r < 2232
              ·
                by_cases cut : r < 2208
                ·
                  have h := List.all_eq_true.mp tupleChecked2184 (r-2184) (List.mem_range.mpr (by omega))
                  simpa only [show 2184+(r-2184)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked2208 (r-2208) (List.mem_range.mpr (by omega))
                  simpa only [show 2208+(r-2208)=r by omega] using h
              ·
                by_cases cut : r < 2256
                ·
                  have h := List.all_eq_true.mp tupleChecked2232 (r-2232) (List.mem_range.mpr (by omega))
                  simpa only [show 2232+(r-2232)=r by omega] using h
                ·
                  by_cases cut : r < 2280
                  ·
                    have h := List.all_eq_true.mp tupleChecked2256 (r-2256) (List.mem_range.mpr (by omega))
                    simpa only [show 2256+(r-2256)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked2280 (r-2280) (List.mem_range.mpr (by omega))
                    simpa only [show 2280+(r-2280)=r by omega] using h
            ·
              by_cases cut : r < 2352
              ·
                by_cases cut : r < 2328
                ·
                  have h := List.all_eq_true.mp tupleChecked2304 (r-2304) (List.mem_range.mpr (by omega))
                  simpa only [show 2304+(r-2304)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked2328 (r-2328) (List.mem_range.mpr (by omega))
                  simpa only [show 2328+(r-2328)=r by omega] using h
              ·
                by_cases cut : r < 2376
                ·
                  have h := List.all_eq_true.mp tupleChecked2352 (r-2352) (List.mem_range.mpr (by omega))
                  simpa only [show 2352+(r-2352)=r by omega] using h
                ·
                  by_cases cut : r < 2400
                  ·
                    have h := List.all_eq_true.mp tupleChecked2376 (r-2376) (List.mem_range.mpr (by omega))
                    simpa only [show 2376+(r-2376)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked2400 (r-2400) (List.mem_range.mpr (by omega))
                    simpa only [show 2400+(r-2400)=r by omega] using h
        ·
          by_cases cut : r < 2664
          ·
            by_cases cut : r < 2544
            ·
              by_cases cut : r < 2472
              ·
                by_cases cut : r < 2448
                ·
                  have h := List.all_eq_true.mp tupleChecked2424 (r-2424) (List.mem_range.mpr (by omega))
                  simpa only [show 2424+(r-2424)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked2448 (r-2448) (List.mem_range.mpr (by omega))
                  simpa only [show 2448+(r-2448)=r by omega] using h
              ·
                by_cases cut : r < 2496
                ·
                  have h := List.all_eq_true.mp tupleChecked2472 (r-2472) (List.mem_range.mpr (by omega))
                  simpa only [show 2472+(r-2472)=r by omega] using h
                ·
                  by_cases cut : r < 2520
                  ·
                    have h := List.all_eq_true.mp tupleChecked2496 (r-2496) (List.mem_range.mpr (by omega))
                    simpa only [show 2496+(r-2496)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked2520 (r-2520) (List.mem_range.mpr (by omega))
                    simpa only [show 2520+(r-2520)=r by omega] using h
            ·
              by_cases cut : r < 2592
              ·
                by_cases cut : r < 2568
                ·
                  have h := List.all_eq_true.mp tupleChecked2544 (r-2544) (List.mem_range.mpr (by omega))
                  simpa only [show 2544+(r-2544)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked2568 (r-2568) (List.mem_range.mpr (by omega))
                  simpa only [show 2568+(r-2568)=r by omega] using h
              ·
                by_cases cut : r < 2616
                ·
                  have h := List.all_eq_true.mp tupleChecked2592 (r-2592) (List.mem_range.mpr (by omega))
                  simpa only [show 2592+(r-2592)=r by omega] using h
                ·
                  by_cases cut : r < 2640
                  ·
                    have h := List.all_eq_true.mp tupleChecked2616 (r-2616) (List.mem_range.mpr (by omega))
                    simpa only [show 2616+(r-2616)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked2640 (r-2640) (List.mem_range.mpr (by omega))
                    simpa only [show 2640+(r-2640)=r by omega] using h
          ·
            by_cases cut : r < 2784
            ·
              by_cases cut : r < 2712
              ·
                by_cases cut : r < 2688
                ·
                  have h := List.all_eq_true.mp tupleChecked2664 (r-2664) (List.mem_range.mpr (by omega))
                  simpa only [show 2664+(r-2664)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked2688 (r-2688) (List.mem_range.mpr (by omega))
                  simpa only [show 2688+(r-2688)=r by omega] using h
              ·
                by_cases cut : r < 2736
                ·
                  have h := List.all_eq_true.mp tupleChecked2712 (r-2712) (List.mem_range.mpr (by omega))
                  simpa only [show 2712+(r-2712)=r by omega] using h
                ·
                  by_cases cut : r < 2760
                  ·
                    have h := List.all_eq_true.mp tupleChecked2736 (r-2736) (List.mem_range.mpr (by omega))
                    simpa only [show 2736+(r-2736)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked2760 (r-2760) (List.mem_range.mpr (by omega))
                    simpa only [show 2760+(r-2760)=r by omega] using h
            ·
              by_cases cut : r < 2832
              ·
                by_cases cut : r < 2808
                ·
                  have h := List.all_eq_true.mp tupleChecked2784 (r-2784) (List.mem_range.mpr (by omega))
                  simpa only [show 2784+(r-2784)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked2808 (r-2808) (List.mem_range.mpr (by omega))
                  simpa only [show 2808+(r-2808)=r by omega] using h
              ·
                by_cases cut : r < 2856
                ·
                  have h := List.all_eq_true.mp tupleChecked2832 (r-2832) (List.mem_range.mpr (by omega))
                  simpa only [show 2832+(r-2832)=r by omega] using h
                ·
                  by_cases cut : r < 2880
                  ·
                    have h := List.all_eq_true.mp tupleChecked2856 (r-2856) (List.mem_range.mpr (by omega))
                    simpa only [show 2856+(r-2856)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked2880 (r-2880) (List.mem_range.mpr (by omega))
                    simpa only [show 2880+(r-2880)=r by omega] using h
      ·
        by_cases cut : r < 3384
        ·
          by_cases cut : r < 3144
          ·
            by_cases cut : r < 3024
            ·
              by_cases cut : r < 2952
              ·
                by_cases cut : r < 2928
                ·
                  have h := List.all_eq_true.mp tupleChecked2904 (r-2904) (List.mem_range.mpr (by omega))
                  simpa only [show 2904+(r-2904)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked2928 (r-2928) (List.mem_range.mpr (by omega))
                  simpa only [show 2928+(r-2928)=r by omega] using h
              ·
                by_cases cut : r < 2976
                ·
                  have h := List.all_eq_true.mp tupleChecked2952 (r-2952) (List.mem_range.mpr (by omega))
                  simpa only [show 2952+(r-2952)=r by omega] using h
                ·
                  by_cases cut : r < 3000
                  ·
                    have h := List.all_eq_true.mp tupleChecked2976 (r-2976) (List.mem_range.mpr (by omega))
                    simpa only [show 2976+(r-2976)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked3000 (r-3000) (List.mem_range.mpr (by omega))
                    simpa only [show 3000+(r-3000)=r by omega] using h
            ·
              by_cases cut : r < 3072
              ·
                by_cases cut : r < 3048
                ·
                  have h := List.all_eq_true.mp tupleChecked3024 (r-3024) (List.mem_range.mpr (by omega))
                  simpa only [show 3024+(r-3024)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked3048 (r-3048) (List.mem_range.mpr (by omega))
                  simpa only [show 3048+(r-3048)=r by omega] using h
              ·
                by_cases cut : r < 3096
                ·
                  have h := List.all_eq_true.mp tupleChecked3072 (r-3072) (List.mem_range.mpr (by omega))
                  simpa only [show 3072+(r-3072)=r by omega] using h
                ·
                  by_cases cut : r < 3120
                  ·
                    have h := List.all_eq_true.mp tupleChecked3096 (r-3096) (List.mem_range.mpr (by omega))
                    simpa only [show 3096+(r-3096)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked3120 (r-3120) (List.mem_range.mpr (by omega))
                    simpa only [show 3120+(r-3120)=r by omega] using h
          ·
            by_cases cut : r < 3264
            ·
              by_cases cut : r < 3192
              ·
                by_cases cut : r < 3168
                ·
                  have h := List.all_eq_true.mp tupleChecked3144 (r-3144) (List.mem_range.mpr (by omega))
                  simpa only [show 3144+(r-3144)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked3168 (r-3168) (List.mem_range.mpr (by omega))
                  simpa only [show 3168+(r-3168)=r by omega] using h
              ·
                by_cases cut : r < 3216
                ·
                  have h := List.all_eq_true.mp tupleChecked3192 (r-3192) (List.mem_range.mpr (by omega))
                  simpa only [show 3192+(r-3192)=r by omega] using h
                ·
                  by_cases cut : r < 3240
                  ·
                    have h := List.all_eq_true.mp tupleChecked3216 (r-3216) (List.mem_range.mpr (by omega))
                    simpa only [show 3216+(r-3216)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked3240 (r-3240) (List.mem_range.mpr (by omega))
                    simpa only [show 3240+(r-3240)=r by omega] using h
            ·
              by_cases cut : r < 3312
              ·
                by_cases cut : r < 3288
                ·
                  have h := List.all_eq_true.mp tupleChecked3264 (r-3264) (List.mem_range.mpr (by omega))
                  simpa only [show 3264+(r-3264)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked3288 (r-3288) (List.mem_range.mpr (by omega))
                  simpa only [show 3288+(r-3288)=r by omega] using h
              ·
                by_cases cut : r < 3336
                ·
                  have h := List.all_eq_true.mp tupleChecked3312 (r-3312) (List.mem_range.mpr (by omega))
                  simpa only [show 3312+(r-3312)=r by omega] using h
                ·
                  by_cases cut : r < 3360
                  ·
                    have h := List.all_eq_true.mp tupleChecked3336 (r-3336) (List.mem_range.mpr (by omega))
                    simpa only [show 3336+(r-3336)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked3360 (r-3360) (List.mem_range.mpr (by omega))
                    simpa only [show 3360+(r-3360)=r by omega] using h
        ·
          by_cases cut : r < 3624
          ·
            by_cases cut : r < 3504
            ·
              by_cases cut : r < 3432
              ·
                by_cases cut : r < 3408
                ·
                  have h := List.all_eq_true.mp tupleChecked3384 (r-3384) (List.mem_range.mpr (by omega))
                  simpa only [show 3384+(r-3384)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked3408 (r-3408) (List.mem_range.mpr (by omega))
                  simpa only [show 3408+(r-3408)=r by omega] using h
              ·
                by_cases cut : r < 3456
                ·
                  have h := List.all_eq_true.mp tupleChecked3432 (r-3432) (List.mem_range.mpr (by omega))
                  simpa only [show 3432+(r-3432)=r by omega] using h
                ·
                  by_cases cut : r < 3480
                  ·
                    have h := List.all_eq_true.mp tupleChecked3456 (r-3456) (List.mem_range.mpr (by omega))
                    simpa only [show 3456+(r-3456)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked3480 (r-3480) (List.mem_range.mpr (by omega))
                    simpa only [show 3480+(r-3480)=r by omega] using h
            ·
              by_cases cut : r < 3552
              ·
                by_cases cut : r < 3528
                ·
                  have h := List.all_eq_true.mp tupleChecked3504 (r-3504) (List.mem_range.mpr (by omega))
                  simpa only [show 3504+(r-3504)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked3528 (r-3528) (List.mem_range.mpr (by omega))
                  simpa only [show 3528+(r-3528)=r by omega] using h
              ·
                by_cases cut : r < 3576
                ·
                  have h := List.all_eq_true.mp tupleChecked3552 (r-3552) (List.mem_range.mpr (by omega))
                  simpa only [show 3552+(r-3552)=r by omega] using h
                ·
                  by_cases cut : r < 3600
                  ·
                    have h := List.all_eq_true.mp tupleChecked3576 (r-3576) (List.mem_range.mpr (by omega))
                    simpa only [show 3576+(r-3576)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked3600 (r-3600) (List.mem_range.mpr (by omega))
                    simpa only [show 3600+(r-3600)=r by omega] using h
          ·
            by_cases cut : r < 3744
            ·
              by_cases cut : r < 3672
              ·
                by_cases cut : r < 3648
                ·
                  have h := List.all_eq_true.mp tupleChecked3624 (r-3624) (List.mem_range.mpr (by omega))
                  simpa only [show 3624+(r-3624)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked3648 (r-3648) (List.mem_range.mpr (by omega))
                  simpa only [show 3648+(r-3648)=r by omega] using h
              ·
                by_cases cut : r < 3696
                ·
                  have h := List.all_eq_true.mp tupleChecked3672 (r-3672) (List.mem_range.mpr (by omega))
                  simpa only [show 3672+(r-3672)=r by omega] using h
                ·
                  by_cases cut : r < 3720
                  ·
                    have h := List.all_eq_true.mp tupleChecked3696 (r-3696) (List.mem_range.mpr (by omega))
                    simpa only [show 3696+(r-3696)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked3720 (r-3720) (List.mem_range.mpr (by omega))
                    simpa only [show 3720+(r-3720)=r by omega] using h
            ·
              by_cases cut : r < 3816
              ·
                by_cases cut : r < 3768
                ·
                  have h := List.all_eq_true.mp tupleChecked3744 (r-3744) (List.mem_range.mpr (by omega))
                  simpa only [show 3744+(r-3744)=r by omega] using h
                ·
                  by_cases cut : r < 3792
                  ·
                    have h := List.all_eq_true.mp tupleChecked3768 (r-3768) (List.mem_range.mpr (by omega))
                    simpa only [show 3768+(r-3768)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked3792 (r-3792) (List.mem_range.mpr (by omega))
                    simpa only [show 3792+(r-3792)=r by omega] using h
              ·
                by_cases cut : r < 3840
                ·
                  have h := List.all_eq_true.mp tupleChecked3816 (r-3816) (List.mem_range.mpr (by omega))
                  simpa only [show 3816+(r-3816)=r by omega] using h
                ·
                  by_cases cut : r < 3864
                  ·
                    have h := List.all_eq_true.mp tupleChecked3840 (r-3840) (List.mem_range.mpr (by omega))
                    simpa only [show 3840+(r-3840)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked3864 (r-3864) (List.mem_range.mpr (by omega))
                    simpa only [show 3864+(r-3864)=r by omega] using h
  ·
    by_cases cut : r < 5832
    ·
      by_cases cut : r < 4848
      ·
        by_cases cut : r < 4368
        ·
          by_cases cut : r < 4128
          ·
            by_cases cut : r < 4008
            ·
              by_cases cut : r < 3936
              ·
                by_cases cut : r < 3912
                ·
                  have h := List.all_eq_true.mp tupleChecked3888 (r-3888) (List.mem_range.mpr (by omega))
                  simpa only [show 3888+(r-3888)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked3912 (r-3912) (List.mem_range.mpr (by omega))
                  simpa only [show 3912+(r-3912)=r by omega] using h
              ·
                by_cases cut : r < 3960
                ·
                  have h := List.all_eq_true.mp tupleChecked3936 (r-3936) (List.mem_range.mpr (by omega))
                  simpa only [show 3936+(r-3936)=r by omega] using h
                ·
                  by_cases cut : r < 3984
                  ·
                    have h := List.all_eq_true.mp tupleChecked3960 (r-3960) (List.mem_range.mpr (by omega))
                    simpa only [show 3960+(r-3960)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked3984 (r-3984) (List.mem_range.mpr (by omega))
                    simpa only [show 3984+(r-3984)=r by omega] using h
            ·
              by_cases cut : r < 4056
              ·
                by_cases cut : r < 4032
                ·
                  have h := List.all_eq_true.mp tupleChecked4008 (r-4008) (List.mem_range.mpr (by omega))
                  simpa only [show 4008+(r-4008)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked4032 (r-4032) (List.mem_range.mpr (by omega))
                  simpa only [show 4032+(r-4032)=r by omega] using h
              ·
                by_cases cut : r < 4080
                ·
                  have h := List.all_eq_true.mp tupleChecked4056 (r-4056) (List.mem_range.mpr (by omega))
                  simpa only [show 4056+(r-4056)=r by omega] using h
                ·
                  by_cases cut : r < 4104
                  ·
                    have h := List.all_eq_true.mp tupleChecked4080 (r-4080) (List.mem_range.mpr (by omega))
                    simpa only [show 4080+(r-4080)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked4104 (r-4104) (List.mem_range.mpr (by omega))
                    simpa only [show 4104+(r-4104)=r by omega] using h
          ·
            by_cases cut : r < 4248
            ·
              by_cases cut : r < 4176
              ·
                by_cases cut : r < 4152
                ·
                  have h := List.all_eq_true.mp tupleChecked4128 (r-4128) (List.mem_range.mpr (by omega))
                  simpa only [show 4128+(r-4128)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked4152 (r-4152) (List.mem_range.mpr (by omega))
                  simpa only [show 4152+(r-4152)=r by omega] using h
              ·
                by_cases cut : r < 4200
                ·
                  have h := List.all_eq_true.mp tupleChecked4176 (r-4176) (List.mem_range.mpr (by omega))
                  simpa only [show 4176+(r-4176)=r by omega] using h
                ·
                  by_cases cut : r < 4224
                  ·
                    have h := List.all_eq_true.mp tupleChecked4200 (r-4200) (List.mem_range.mpr (by omega))
                    simpa only [show 4200+(r-4200)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked4224 (r-4224) (List.mem_range.mpr (by omega))
                    simpa only [show 4224+(r-4224)=r by omega] using h
            ·
              by_cases cut : r < 4296
              ·
                by_cases cut : r < 4272
                ·
                  have h := List.all_eq_true.mp tupleChecked4248 (r-4248) (List.mem_range.mpr (by omega))
                  simpa only [show 4248+(r-4248)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked4272 (r-4272) (List.mem_range.mpr (by omega))
                  simpa only [show 4272+(r-4272)=r by omega] using h
              ·
                by_cases cut : r < 4320
                ·
                  have h := List.all_eq_true.mp tupleChecked4296 (r-4296) (List.mem_range.mpr (by omega))
                  simpa only [show 4296+(r-4296)=r by omega] using h
                ·
                  by_cases cut : r < 4344
                  ·
                    have h := List.all_eq_true.mp tupleChecked4320 (r-4320) (List.mem_range.mpr (by omega))
                    simpa only [show 4320+(r-4320)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked4344 (r-4344) (List.mem_range.mpr (by omega))
                    simpa only [show 4344+(r-4344)=r by omega] using h
        ·
          by_cases cut : r < 4608
          ·
            by_cases cut : r < 4488
            ·
              by_cases cut : r < 4416
              ·
                by_cases cut : r < 4392
                ·
                  have h := List.all_eq_true.mp tupleChecked4368 (r-4368) (List.mem_range.mpr (by omega))
                  simpa only [show 4368+(r-4368)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked4392 (r-4392) (List.mem_range.mpr (by omega))
                  simpa only [show 4392+(r-4392)=r by omega] using h
              ·
                by_cases cut : r < 4440
                ·
                  have h := List.all_eq_true.mp tupleChecked4416 (r-4416) (List.mem_range.mpr (by omega))
                  simpa only [show 4416+(r-4416)=r by omega] using h
                ·
                  by_cases cut : r < 4464
                  ·
                    have h := List.all_eq_true.mp tupleChecked4440 (r-4440) (List.mem_range.mpr (by omega))
                    simpa only [show 4440+(r-4440)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked4464 (r-4464) (List.mem_range.mpr (by omega))
                    simpa only [show 4464+(r-4464)=r by omega] using h
            ·
              by_cases cut : r < 4536
              ·
                by_cases cut : r < 4512
                ·
                  have h := List.all_eq_true.mp tupleChecked4488 (r-4488) (List.mem_range.mpr (by omega))
                  simpa only [show 4488+(r-4488)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked4512 (r-4512) (List.mem_range.mpr (by omega))
                  simpa only [show 4512+(r-4512)=r by omega] using h
              ·
                by_cases cut : r < 4560
                ·
                  have h := List.all_eq_true.mp tupleChecked4536 (r-4536) (List.mem_range.mpr (by omega))
                  simpa only [show 4536+(r-4536)=r by omega] using h
                ·
                  by_cases cut : r < 4584
                  ·
                    have h := List.all_eq_true.mp tupleChecked4560 (r-4560) (List.mem_range.mpr (by omega))
                    simpa only [show 4560+(r-4560)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked4584 (r-4584) (List.mem_range.mpr (by omega))
                    simpa only [show 4584+(r-4584)=r by omega] using h
          ·
            by_cases cut : r < 4728
            ·
              by_cases cut : r < 4656
              ·
                by_cases cut : r < 4632
                ·
                  have h := List.all_eq_true.mp tupleChecked4608 (r-4608) (List.mem_range.mpr (by omega))
                  simpa only [show 4608+(r-4608)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked4632 (r-4632) (List.mem_range.mpr (by omega))
                  simpa only [show 4632+(r-4632)=r by omega] using h
              ·
                by_cases cut : r < 4680
                ·
                  have h := List.all_eq_true.mp tupleChecked4656 (r-4656) (List.mem_range.mpr (by omega))
                  simpa only [show 4656+(r-4656)=r by omega] using h
                ·
                  by_cases cut : r < 4704
                  ·
                    have h := List.all_eq_true.mp tupleChecked4680 (r-4680) (List.mem_range.mpr (by omega))
                    simpa only [show 4680+(r-4680)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked4704 (r-4704) (List.mem_range.mpr (by omega))
                    simpa only [show 4704+(r-4704)=r by omega] using h
            ·
              by_cases cut : r < 4776
              ·
                by_cases cut : r < 4752
                ·
                  have h := List.all_eq_true.mp tupleChecked4728 (r-4728) (List.mem_range.mpr (by omega))
                  simpa only [show 4728+(r-4728)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked4752 (r-4752) (List.mem_range.mpr (by omega))
                  simpa only [show 4752+(r-4752)=r by omega] using h
              ·
                by_cases cut : r < 4800
                ·
                  have h := List.all_eq_true.mp tupleChecked4776 (r-4776) (List.mem_range.mpr (by omega))
                  simpa only [show 4776+(r-4776)=r by omega] using h
                ·
                  by_cases cut : r < 4824
                  ·
                    have h := List.all_eq_true.mp tupleChecked4800 (r-4800) (List.mem_range.mpr (by omega))
                    simpa only [show 4800+(r-4800)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked4824 (r-4824) (List.mem_range.mpr (by omega))
                    simpa only [show 4824+(r-4824)=r by omega] using h
      ·
        by_cases cut : r < 5328
        ·
          by_cases cut : r < 5088
          ·
            by_cases cut : r < 4968
            ·
              by_cases cut : r < 4896
              ·
                by_cases cut : r < 4872
                ·
                  have h := List.all_eq_true.mp tupleChecked4848 (r-4848) (List.mem_range.mpr (by omega))
                  simpa only [show 4848+(r-4848)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked4872 (r-4872) (List.mem_range.mpr (by omega))
                  simpa only [show 4872+(r-4872)=r by omega] using h
              ·
                by_cases cut : r < 4920
                ·
                  have h := List.all_eq_true.mp tupleChecked4896 (r-4896) (List.mem_range.mpr (by omega))
                  simpa only [show 4896+(r-4896)=r by omega] using h
                ·
                  by_cases cut : r < 4944
                  ·
                    have h := List.all_eq_true.mp tupleChecked4920 (r-4920) (List.mem_range.mpr (by omega))
                    simpa only [show 4920+(r-4920)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked4944 (r-4944) (List.mem_range.mpr (by omega))
                    simpa only [show 4944+(r-4944)=r by omega] using h
            ·
              by_cases cut : r < 5016
              ·
                by_cases cut : r < 4992
                ·
                  have h := List.all_eq_true.mp tupleChecked4968 (r-4968) (List.mem_range.mpr (by omega))
                  simpa only [show 4968+(r-4968)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked4992 (r-4992) (List.mem_range.mpr (by omega))
                  simpa only [show 4992+(r-4992)=r by omega] using h
              ·
                by_cases cut : r < 5040
                ·
                  have h := List.all_eq_true.mp tupleChecked5016 (r-5016) (List.mem_range.mpr (by omega))
                  simpa only [show 5016+(r-5016)=r by omega] using h
                ·
                  by_cases cut : r < 5064
                  ·
                    have h := List.all_eq_true.mp tupleChecked5040 (r-5040) (List.mem_range.mpr (by omega))
                    simpa only [show 5040+(r-5040)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked5064 (r-5064) (List.mem_range.mpr (by omega))
                    simpa only [show 5064+(r-5064)=r by omega] using h
          ·
            by_cases cut : r < 5208
            ·
              by_cases cut : r < 5136
              ·
                by_cases cut : r < 5112
                ·
                  have h := List.all_eq_true.mp tupleChecked5088 (r-5088) (List.mem_range.mpr (by omega))
                  simpa only [show 5088+(r-5088)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked5112 (r-5112) (List.mem_range.mpr (by omega))
                  simpa only [show 5112+(r-5112)=r by omega] using h
              ·
                by_cases cut : r < 5160
                ·
                  have h := List.all_eq_true.mp tupleChecked5136 (r-5136) (List.mem_range.mpr (by omega))
                  simpa only [show 5136+(r-5136)=r by omega] using h
                ·
                  by_cases cut : r < 5184
                  ·
                    have h := List.all_eq_true.mp tupleChecked5160 (r-5160) (List.mem_range.mpr (by omega))
                    simpa only [show 5160+(r-5160)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked5184 (r-5184) (List.mem_range.mpr (by omega))
                    simpa only [show 5184+(r-5184)=r by omega] using h
            ·
              by_cases cut : r < 5256
              ·
                by_cases cut : r < 5232
                ·
                  have h := List.all_eq_true.mp tupleChecked5208 (r-5208) (List.mem_range.mpr (by omega))
                  simpa only [show 5208+(r-5208)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked5232 (r-5232) (List.mem_range.mpr (by omega))
                  simpa only [show 5232+(r-5232)=r by omega] using h
              ·
                by_cases cut : r < 5280
                ·
                  have h := List.all_eq_true.mp tupleChecked5256 (r-5256) (List.mem_range.mpr (by omega))
                  simpa only [show 5256+(r-5256)=r by omega] using h
                ·
                  by_cases cut : r < 5304
                  ·
                    have h := List.all_eq_true.mp tupleChecked5280 (r-5280) (List.mem_range.mpr (by omega))
                    simpa only [show 5280+(r-5280)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked5304 (r-5304) (List.mem_range.mpr (by omega))
                    simpa only [show 5304+(r-5304)=r by omega] using h
        ·
          by_cases cut : r < 5568
          ·
            by_cases cut : r < 5448
            ·
              by_cases cut : r < 5376
              ·
                by_cases cut : r < 5352
                ·
                  have h := List.all_eq_true.mp tupleChecked5328 (r-5328) (List.mem_range.mpr (by omega))
                  simpa only [show 5328+(r-5328)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked5352 (r-5352) (List.mem_range.mpr (by omega))
                  simpa only [show 5352+(r-5352)=r by omega] using h
              ·
                by_cases cut : r < 5400
                ·
                  have h := List.all_eq_true.mp tupleChecked5376 (r-5376) (List.mem_range.mpr (by omega))
                  simpa only [show 5376+(r-5376)=r by omega] using h
                ·
                  by_cases cut : r < 5424
                  ·
                    have h := List.all_eq_true.mp tupleChecked5400 (r-5400) (List.mem_range.mpr (by omega))
                    simpa only [show 5400+(r-5400)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked5424 (r-5424) (List.mem_range.mpr (by omega))
                    simpa only [show 5424+(r-5424)=r by omega] using h
            ·
              by_cases cut : r < 5496
              ·
                by_cases cut : r < 5472
                ·
                  have h := List.all_eq_true.mp tupleChecked5448 (r-5448) (List.mem_range.mpr (by omega))
                  simpa only [show 5448+(r-5448)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked5472 (r-5472) (List.mem_range.mpr (by omega))
                  simpa only [show 5472+(r-5472)=r by omega] using h
              ·
                by_cases cut : r < 5520
                ·
                  have h := List.all_eq_true.mp tupleChecked5496 (r-5496) (List.mem_range.mpr (by omega))
                  simpa only [show 5496+(r-5496)=r by omega] using h
                ·
                  by_cases cut : r < 5544
                  ·
                    have h := List.all_eq_true.mp tupleChecked5520 (r-5520) (List.mem_range.mpr (by omega))
                    simpa only [show 5520+(r-5520)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked5544 (r-5544) (List.mem_range.mpr (by omega))
                    simpa only [show 5544+(r-5544)=r by omega] using h
          ·
            by_cases cut : r < 5688
            ·
              by_cases cut : r < 5616
              ·
                by_cases cut : r < 5592
                ·
                  have h := List.all_eq_true.mp tupleChecked5568 (r-5568) (List.mem_range.mpr (by omega))
                  simpa only [show 5568+(r-5568)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked5592 (r-5592) (List.mem_range.mpr (by omega))
                  simpa only [show 5592+(r-5592)=r by omega] using h
              ·
                by_cases cut : r < 5640
                ·
                  have h := List.all_eq_true.mp tupleChecked5616 (r-5616) (List.mem_range.mpr (by omega))
                  simpa only [show 5616+(r-5616)=r by omega] using h
                ·
                  by_cases cut : r < 5664
                  ·
                    have h := List.all_eq_true.mp tupleChecked5640 (r-5640) (List.mem_range.mpr (by omega))
                    simpa only [show 5640+(r-5640)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked5664 (r-5664) (List.mem_range.mpr (by omega))
                    simpa only [show 5664+(r-5664)=r by omega] using h
            ·
              by_cases cut : r < 5760
              ·
                by_cases cut : r < 5712
                ·
                  have h := List.all_eq_true.mp tupleChecked5688 (r-5688) (List.mem_range.mpr (by omega))
                  simpa only [show 5688+(r-5688)=r by omega] using h
                ·
                  by_cases cut : r < 5736
                  ·
                    have h := List.all_eq_true.mp tupleChecked5712 (r-5712) (List.mem_range.mpr (by omega))
                    simpa only [show 5712+(r-5712)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked5736 (r-5736) (List.mem_range.mpr (by omega))
                    simpa only [show 5736+(r-5736)=r by omega] using h
              ·
                by_cases cut : r < 5784
                ·
                  have h := List.all_eq_true.mp tupleChecked5760 (r-5760) (List.mem_range.mpr (by omega))
                  simpa only [show 5760+(r-5760)=r by omega] using h
                ·
                  by_cases cut : r < 5808
                  ·
                    have h := List.all_eq_true.mp tupleChecked5784 (r-5784) (List.mem_range.mpr (by omega))
                    simpa only [show 5784+(r-5784)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked5808 (r-5808) (List.mem_range.mpr (by omega))
                    simpa only [show 5808+(r-5808)=r by omega] using h
    ·
      by_cases cut : r < 6792
      ·
        by_cases cut : r < 6312
        ·
          by_cases cut : r < 6072
          ·
            by_cases cut : r < 5952
            ·
              by_cases cut : r < 5880
              ·
                by_cases cut : r < 5856
                ·
                  have h := List.all_eq_true.mp tupleChecked5832 (r-5832) (List.mem_range.mpr (by omega))
                  simpa only [show 5832+(r-5832)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked5856 (r-5856) (List.mem_range.mpr (by omega))
                  simpa only [show 5856+(r-5856)=r by omega] using h
              ·
                by_cases cut : r < 5904
                ·
                  have h := List.all_eq_true.mp tupleChecked5880 (r-5880) (List.mem_range.mpr (by omega))
                  simpa only [show 5880+(r-5880)=r by omega] using h
                ·
                  by_cases cut : r < 5928
                  ·
                    have h := List.all_eq_true.mp tupleChecked5904 (r-5904) (List.mem_range.mpr (by omega))
                    simpa only [show 5904+(r-5904)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked5928 (r-5928) (List.mem_range.mpr (by omega))
                    simpa only [show 5928+(r-5928)=r by omega] using h
            ·
              by_cases cut : r < 6000
              ·
                by_cases cut : r < 5976
                ·
                  have h := List.all_eq_true.mp tupleChecked5952 (r-5952) (List.mem_range.mpr (by omega))
                  simpa only [show 5952+(r-5952)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked5976 (r-5976) (List.mem_range.mpr (by omega))
                  simpa only [show 5976+(r-5976)=r by omega] using h
              ·
                by_cases cut : r < 6024
                ·
                  have h := List.all_eq_true.mp tupleChecked6000 (r-6000) (List.mem_range.mpr (by omega))
                  simpa only [show 6000+(r-6000)=r by omega] using h
                ·
                  by_cases cut : r < 6048
                  ·
                    have h := List.all_eq_true.mp tupleChecked6024 (r-6024) (List.mem_range.mpr (by omega))
                    simpa only [show 6024+(r-6024)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked6048 (r-6048) (List.mem_range.mpr (by omega))
                    simpa only [show 6048+(r-6048)=r by omega] using h
          ·
            by_cases cut : r < 6192
            ·
              by_cases cut : r < 6120
              ·
                by_cases cut : r < 6096
                ·
                  have h := List.all_eq_true.mp tupleChecked6072 (r-6072) (List.mem_range.mpr (by omega))
                  simpa only [show 6072+(r-6072)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked6096 (r-6096) (List.mem_range.mpr (by omega))
                  simpa only [show 6096+(r-6096)=r by omega] using h
              ·
                by_cases cut : r < 6144
                ·
                  have h := List.all_eq_true.mp tupleChecked6120 (r-6120) (List.mem_range.mpr (by omega))
                  simpa only [show 6120+(r-6120)=r by omega] using h
                ·
                  by_cases cut : r < 6168
                  ·
                    have h := List.all_eq_true.mp tupleChecked6144 (r-6144) (List.mem_range.mpr (by omega))
                    simpa only [show 6144+(r-6144)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked6168 (r-6168) (List.mem_range.mpr (by omega))
                    simpa only [show 6168+(r-6168)=r by omega] using h
            ·
              by_cases cut : r < 6240
              ·
                by_cases cut : r < 6216
                ·
                  have h := List.all_eq_true.mp tupleChecked6192 (r-6192) (List.mem_range.mpr (by omega))
                  simpa only [show 6192+(r-6192)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked6216 (r-6216) (List.mem_range.mpr (by omega))
                  simpa only [show 6216+(r-6216)=r by omega] using h
              ·
                by_cases cut : r < 6264
                ·
                  have h := List.all_eq_true.mp tupleChecked6240 (r-6240) (List.mem_range.mpr (by omega))
                  simpa only [show 6240+(r-6240)=r by omega] using h
                ·
                  by_cases cut : r < 6288
                  ·
                    have h := List.all_eq_true.mp tupleChecked6264 (r-6264) (List.mem_range.mpr (by omega))
                    simpa only [show 6264+(r-6264)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked6288 (r-6288) (List.mem_range.mpr (by omega))
                    simpa only [show 6288+(r-6288)=r by omega] using h
        ·
          by_cases cut : r < 6552
          ·
            by_cases cut : r < 6432
            ·
              by_cases cut : r < 6360
              ·
                by_cases cut : r < 6336
                ·
                  have h := List.all_eq_true.mp tupleChecked6312 (r-6312) (List.mem_range.mpr (by omega))
                  simpa only [show 6312+(r-6312)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked6336 (r-6336) (List.mem_range.mpr (by omega))
                  simpa only [show 6336+(r-6336)=r by omega] using h
              ·
                by_cases cut : r < 6384
                ·
                  have h := List.all_eq_true.mp tupleChecked6360 (r-6360) (List.mem_range.mpr (by omega))
                  simpa only [show 6360+(r-6360)=r by omega] using h
                ·
                  by_cases cut : r < 6408
                  ·
                    have h := List.all_eq_true.mp tupleChecked6384 (r-6384) (List.mem_range.mpr (by omega))
                    simpa only [show 6384+(r-6384)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked6408 (r-6408) (List.mem_range.mpr (by omega))
                    simpa only [show 6408+(r-6408)=r by omega] using h
            ·
              by_cases cut : r < 6480
              ·
                by_cases cut : r < 6456
                ·
                  have h := List.all_eq_true.mp tupleChecked6432 (r-6432) (List.mem_range.mpr (by omega))
                  simpa only [show 6432+(r-6432)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked6456 (r-6456) (List.mem_range.mpr (by omega))
                  simpa only [show 6456+(r-6456)=r by omega] using h
              ·
                by_cases cut : r < 6504
                ·
                  have h := List.all_eq_true.mp tupleChecked6480 (r-6480) (List.mem_range.mpr (by omega))
                  simpa only [show 6480+(r-6480)=r by omega] using h
                ·
                  by_cases cut : r < 6528
                  ·
                    have h := List.all_eq_true.mp tupleChecked6504 (r-6504) (List.mem_range.mpr (by omega))
                    simpa only [show 6504+(r-6504)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked6528 (r-6528) (List.mem_range.mpr (by omega))
                    simpa only [show 6528+(r-6528)=r by omega] using h
          ·
            by_cases cut : r < 6672
            ·
              by_cases cut : r < 6600
              ·
                by_cases cut : r < 6576
                ·
                  have h := List.all_eq_true.mp tupleChecked6552 (r-6552) (List.mem_range.mpr (by omega))
                  simpa only [show 6552+(r-6552)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked6576 (r-6576) (List.mem_range.mpr (by omega))
                  simpa only [show 6576+(r-6576)=r by omega] using h
              ·
                by_cases cut : r < 6624
                ·
                  have h := List.all_eq_true.mp tupleChecked6600 (r-6600) (List.mem_range.mpr (by omega))
                  simpa only [show 6600+(r-6600)=r by omega] using h
                ·
                  by_cases cut : r < 6648
                  ·
                    have h := List.all_eq_true.mp tupleChecked6624 (r-6624) (List.mem_range.mpr (by omega))
                    simpa only [show 6624+(r-6624)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked6648 (r-6648) (List.mem_range.mpr (by omega))
                    simpa only [show 6648+(r-6648)=r by omega] using h
            ·
              by_cases cut : r < 6720
              ·
                by_cases cut : r < 6696
                ·
                  have h := List.all_eq_true.mp tupleChecked6672 (r-6672) (List.mem_range.mpr (by omega))
                  simpa only [show 6672+(r-6672)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked6696 (r-6696) (List.mem_range.mpr (by omega))
                  simpa only [show 6696+(r-6696)=r by omega] using h
              ·
                by_cases cut : r < 6744
                ·
                  have h := List.all_eq_true.mp tupleChecked6720 (r-6720) (List.mem_range.mpr (by omega))
                  simpa only [show 6720+(r-6720)=r by omega] using h
                ·
                  by_cases cut : r < 6768
                  ·
                    have h := List.all_eq_true.mp tupleChecked6744 (r-6744) (List.mem_range.mpr (by omega))
                    simpa only [show 6744+(r-6744)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked6768 (r-6768) (List.mem_range.mpr (by omega))
                    simpa only [show 6768+(r-6768)=r by omega] using h
      ·
        by_cases cut : r < 7272
        ·
          by_cases cut : r < 7032
          ·
            by_cases cut : r < 6912
            ·
              by_cases cut : r < 6840
              ·
                by_cases cut : r < 6816
                ·
                  have h := List.all_eq_true.mp tupleChecked6792 (r-6792) (List.mem_range.mpr (by omega))
                  simpa only [show 6792+(r-6792)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked6816 (r-6816) (List.mem_range.mpr (by omega))
                  simpa only [show 6816+(r-6816)=r by omega] using h
              ·
                by_cases cut : r < 6864
                ·
                  have h := List.all_eq_true.mp tupleChecked6840 (r-6840) (List.mem_range.mpr (by omega))
                  simpa only [show 6840+(r-6840)=r by omega] using h
                ·
                  by_cases cut : r < 6888
                  ·
                    have h := List.all_eq_true.mp tupleChecked6864 (r-6864) (List.mem_range.mpr (by omega))
                    simpa only [show 6864+(r-6864)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked6888 (r-6888) (List.mem_range.mpr (by omega))
                    simpa only [show 6888+(r-6888)=r by omega] using h
            ·
              by_cases cut : r < 6960
              ·
                by_cases cut : r < 6936
                ·
                  have h := List.all_eq_true.mp tupleChecked6912 (r-6912) (List.mem_range.mpr (by omega))
                  simpa only [show 6912+(r-6912)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked6936 (r-6936) (List.mem_range.mpr (by omega))
                  simpa only [show 6936+(r-6936)=r by omega] using h
              ·
                by_cases cut : r < 6984
                ·
                  have h := List.all_eq_true.mp tupleChecked6960 (r-6960) (List.mem_range.mpr (by omega))
                  simpa only [show 6960+(r-6960)=r by omega] using h
                ·
                  by_cases cut : r < 7008
                  ·
                    have h := List.all_eq_true.mp tupleChecked6984 (r-6984) (List.mem_range.mpr (by omega))
                    simpa only [show 6984+(r-6984)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked7008 (r-7008) (List.mem_range.mpr (by omega))
                    simpa only [show 7008+(r-7008)=r by omega] using h
          ·
            by_cases cut : r < 7152
            ·
              by_cases cut : r < 7080
              ·
                by_cases cut : r < 7056
                ·
                  have h := List.all_eq_true.mp tupleChecked7032 (r-7032) (List.mem_range.mpr (by omega))
                  simpa only [show 7032+(r-7032)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked7056 (r-7056) (List.mem_range.mpr (by omega))
                  simpa only [show 7056+(r-7056)=r by omega] using h
              ·
                by_cases cut : r < 7104
                ·
                  have h := List.all_eq_true.mp tupleChecked7080 (r-7080) (List.mem_range.mpr (by omega))
                  simpa only [show 7080+(r-7080)=r by omega] using h
                ·
                  by_cases cut : r < 7128
                  ·
                    have h := List.all_eq_true.mp tupleChecked7104 (r-7104) (List.mem_range.mpr (by omega))
                    simpa only [show 7104+(r-7104)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked7128 (r-7128) (List.mem_range.mpr (by omega))
                    simpa only [show 7128+(r-7128)=r by omega] using h
            ·
              by_cases cut : r < 7200
              ·
                by_cases cut : r < 7176
                ·
                  have h := List.all_eq_true.mp tupleChecked7152 (r-7152) (List.mem_range.mpr (by omega))
                  simpa only [show 7152+(r-7152)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked7176 (r-7176) (List.mem_range.mpr (by omega))
                  simpa only [show 7176+(r-7176)=r by omega] using h
              ·
                by_cases cut : r < 7224
                ·
                  have h := List.all_eq_true.mp tupleChecked7200 (r-7200) (List.mem_range.mpr (by omega))
                  simpa only [show 7200+(r-7200)=r by omega] using h
                ·
                  by_cases cut : r < 7248
                  ·
                    have h := List.all_eq_true.mp tupleChecked7224 (r-7224) (List.mem_range.mpr (by omega))
                    simpa only [show 7224+(r-7224)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked7248 (r-7248) (List.mem_range.mpr (by omega))
                    simpa only [show 7248+(r-7248)=r by omega] using h
        ·
          by_cases cut : r < 7512
          ·
            by_cases cut : r < 7392
            ·
              by_cases cut : r < 7320
              ·
                by_cases cut : r < 7296
                ·
                  have h := List.all_eq_true.mp tupleChecked7272 (r-7272) (List.mem_range.mpr (by omega))
                  simpa only [show 7272+(r-7272)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked7296 (r-7296) (List.mem_range.mpr (by omega))
                  simpa only [show 7296+(r-7296)=r by omega] using h
              ·
                by_cases cut : r < 7344
                ·
                  have h := List.all_eq_true.mp tupleChecked7320 (r-7320) (List.mem_range.mpr (by omega))
                  simpa only [show 7320+(r-7320)=r by omega] using h
                ·
                  by_cases cut : r < 7368
                  ·
                    have h := List.all_eq_true.mp tupleChecked7344 (r-7344) (List.mem_range.mpr (by omega))
                    simpa only [show 7344+(r-7344)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked7368 (r-7368) (List.mem_range.mpr (by omega))
                    simpa only [show 7368+(r-7368)=r by omega] using h
            ·
              by_cases cut : r < 7440
              ·
                by_cases cut : r < 7416
                ·
                  have h := List.all_eq_true.mp tupleChecked7392 (r-7392) (List.mem_range.mpr (by omega))
                  simpa only [show 7392+(r-7392)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked7416 (r-7416) (List.mem_range.mpr (by omega))
                  simpa only [show 7416+(r-7416)=r by omega] using h
              ·
                by_cases cut : r < 7464
                ·
                  have h := List.all_eq_true.mp tupleChecked7440 (r-7440) (List.mem_range.mpr (by omega))
                  simpa only [show 7440+(r-7440)=r by omega] using h
                ·
                  by_cases cut : r < 7488
                  ·
                    have h := List.all_eq_true.mp tupleChecked7464 (r-7464) (List.mem_range.mpr (by omega))
                    simpa only [show 7464+(r-7464)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked7488 (r-7488) (List.mem_range.mpr (by omega))
                    simpa only [show 7488+(r-7488)=r by omega] using h
          ·
            by_cases cut : r < 7632
            ·
              by_cases cut : r < 7560
              ·
                by_cases cut : r < 7536
                ·
                  have h := List.all_eq_true.mp tupleChecked7512 (r-7512) (List.mem_range.mpr (by omega))
                  simpa only [show 7512+(r-7512)=r by omega] using h
                ·
                  have h := List.all_eq_true.mp tupleChecked7536 (r-7536) (List.mem_range.mpr (by omega))
                  simpa only [show 7536+(r-7536)=r by omega] using h
              ·
                by_cases cut : r < 7584
                ·
                  have h := List.all_eq_true.mp tupleChecked7560 (r-7560) (List.mem_range.mpr (by omega))
                  simpa only [show 7560+(r-7560)=r by omega] using h
                ·
                  by_cases cut : r < 7608
                  ·
                    have h := List.all_eq_true.mp tupleChecked7584 (r-7584) (List.mem_range.mpr (by omega))
                    simpa only [show 7584+(r-7584)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked7608 (r-7608) (List.mem_range.mpr (by omega))
                    simpa only [show 7608+(r-7608)=r by omega] using h
            ·
              by_cases cut : r < 7704
              ·
                by_cases cut : r < 7656
                ·
                  have h := List.all_eq_true.mp tupleChecked7632 (r-7632) (List.mem_range.mpr (by omega))
                  simpa only [show 7632+(r-7632)=r by omega] using h
                ·
                  by_cases cut : r < 7680
                  ·
                    have h := List.all_eq_true.mp tupleChecked7656 (r-7656) (List.mem_range.mpr (by omega))
                    simpa only [show 7656+(r-7656)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked7680 (r-7680) (List.mem_range.mpr (by omega))
                    simpa only [show 7680+(r-7680)=r by omega] using h
              ·
                by_cases cut : r < 7728
                ·
                  have h := List.all_eq_true.mp tupleChecked7704 (r-7704) (List.mem_range.mpr (by omega))
                  simpa only [show 7704+(r-7704)=r by omega] using h
                ·
                  by_cases cut : r < 7752
                  ·
                    have h := List.all_eq_true.mp tupleChecked7728 (r-7728) (List.mem_range.mpr (by omega))
                    simpa only [show 7728+(r-7728)=r by omega] using h
                  ·
                    have h := List.all_eq_true.mp tupleChecked7752 (r-7752) (List.mem_range.mpr (by omega))
                    simpa only [show 7752+(r-7752)=r by omega] using h

theorem perm_complete (f : Fin 5 → Fin 6) (inj : Function.Injective f) :
    ∃ r : Fin 720, ∀ i : Fin 5, perm r i.val = (f i).val := by
  let a:=(f 0).val; let b:=(f 1).val; let c:=(f 2).val; let d:=(f 3).val; let e:=(f 4).val
  have bounds : a<6 ∧ b<6 ∧ c<6 ∧ d<6 ∧ e<6 :=
    ⟨(f 0).isLt,(f 1).isLt,(f 2).isLt,(f 3).isLt,(f 4).isLt⟩
  have distinct {i j : Fin 5} (ne : i≠j) : (f i).val ≠ (f j).val :=
    fun same => ne (inj (Fin.ext same))
  have nd : [a,b,c,d,e].Nodup := by
    simp [a,b,c,d,e,distinct (i:=0) (j:=1) (by decide),distinct (i:=0) (j:=2) (by decide),
      distinct (i:=0) (j:=3) (by decide),distinct (i:=0) (j:=4) (by decide),
      distinct (i:=1) (j:=2) (by decide),distinct (i:=1) (j:=3) (by decide),
      distinct (i:=1) (j:=4) (by decide),distinct (i:=2) (j:=3) (by decide),
      distinct (i:=2) (j:=4) (by decide),distinct (i:=3) (j:=4) (by decide)]
  let t:=1296*a+216*b+36*c+6*d+e
  have ok:=tupleChecked t (by dsimp [t]; omega)
  have ha : t/1296=a := by dsimp [t]; omega
  have hb : t/216%6=b := by dsimp [t]; omega
  have hc : t/36%6=c := by dsimp [t]; omega
  have hd : t/6%6=d := by dsimp [t]; omega
  have he : t%6=e := by dsimp [t]; omega
  simp only [tupleTest,ha,hb,hc,hd,he,decide_eq_true nd,Bool.not_true,Bool.false_or,decide_eq_true_eq] at ok
  refine ⟨⟨rank a b c d e,Nat.mod_lt _ (by decide)⟩,?_⟩
  intro i
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact ok.1
  · exact ok.2.1
  · exact ok.2.2.1
  · exact ok.2.2.2.1
  · exact ok.2.2.2.2

end ErdosGyarfas.Round7Search.Geometry
