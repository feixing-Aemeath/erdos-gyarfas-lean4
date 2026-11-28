import ErdosGyarfas.Round5Proof

set_option Elab.async false

namespace ErdosGyarfas.Round7Search.Transfer
open Round5Proof.Models

def keepFirst (w i : Nat) : Bool := decide (i<w)
def keepExcept (v i : Nat) : Bool := decide (i<6 ∧ i≠v)

def goodCycle (m : Model) (vs : List Nat) : Bool :=
  [3,4,8,16].contains vs.length && decide vs.Nodup &&
    vs.all (fun i => decide (i < m.size)) &&
    (vs.zip (vs.drop 1 ++ vs.take 1)).all (fun (i,j) => m.adj i j)

def goodIso (w : Nat) (keep : Nat → Bool) (m target : Model) (ren : List Nat) : Bool :=
  Iso 0 m target ren &&
  (List.range target.size).all (fun i => keep (ren[i]?.getD 0) == decide (i < w))

def pairKey (i j : Nat) : Nat :=
  5 * min i j - min i j * (min i j + 1) / 2 + (max i j - min i j - 1)

def rootModel (p : Model) (mask : Nat) : Model :=
  ⟨p.size,fun i j => p.adj i j ||
    (decide (i<5 ∧ j<5 ∧ i≠j) && mask.testBit (pairKey i j))⟩

def starSlot (v i : Nat) := if i<v then i else i-1

def starModel (p : Model) (v mask : Nat) : Model :=
  ⟨p.size,fun i j => p.adj i j ||
    ((decide (i=v ∧ j<6 ∧ j≠v) && mask.testBit (starSlot v j)) ||
     (decide (j=v ∧ i<6 ∧ i≠v) && mask.testBit (starSlot v i)))⟩

/-- A placement numbers the shared five terminals and the remaining sixth terminal. -/
structure Placement where
  f : Nat → Nat
  g : Nat → Nat
  fb : ∀ {i}, i<6 → f i<6
  gb : ∀ {i}, i<6 → g i<6
  gf : ∀ {i}, i<6 → g (f i)=i
  fg : ∀ {i}, i<6 → f (g i)=i

def moveP (j : Model) (e : Placement) (i : Nat) := if i<5 then e.f i else j.size + (i-5)
def backP (j : Model) (e : Placement) (i : Nat) := if i<6 then e.g i else i-j.size+5
def fromP (j : Model) (e : Placement) (i : Nat) := decide ((i<6 ∧ e.g i<5) ∨ j.size≤i)

def mergeModel (j p : Model) (e : Placement) : Model :=
  ⟨j.size+(p.size-5),fun a b =>
    (decide (a<j.size ∧ b<j.size) && j.adj a b) ||
      (fromP j e a && fromP j e b && p.adj (backP j e a) (backP j e b))⟩

-- R7 TYPE TABLE BEGIN
private def Pm0 := rows [0,0,0,0,0]
private def Pm1 := rows [0,0,32,32,32,28]
private def Pm2 := rows [0,32,32,32,32,30]
private def Pm3 := rows [32,32,32,32,32,31]
private def Pm4 := rows [96,64,64,32,32,25,7]
private def Pm5 := rows [0,64,64,32,32,88,38]
private def Pm6 := rows [32,32,32,64,64,71,56]
private def Pm7 := rows [32,64,64,128,128,193,38,56]
private def Pm8 := rows [192,160,128,64,32,82,41,7]
private def Pm9 := rows [384,128,256,64,32,336,168,67,37]
private def Pm10 := rows [288,320,384,64,128,193,42,52,7]
private def Pm11 := rows [384,160,320,64,32,274,140,67,37]
private def Pm12 := rows [384,640,576,288,64,200,52,35,521,262]
private def Pm13 := rows [320,192,256,128,32,592,35,522,517,416]
private def Pm14 := rows [768,576,256,32,128,648,386,112,69,35]
private def Pm15 := rows [544,320,256,512,128,385,642,112,38,73]
private def Pm16 := rows [32,64,128,256,512,193,546,292,648,336]
private def Pm17 := rows [768,384,160,512,64,324,1072,1030,35,1033,704]
private def Pm18 := rows [576,1056,1152,512,256,386,1281,548,112,137,70]
private def Pm19 := rows [192,1536,1056,512,256,324,545,1281,176,74,134]
private def Pm20 := rows [544,512,256,64,128,321,1064,1296,164,1027,704]
private def Pm21 := rows [1536,544,1088,256,128,1282,644,336,168,67,37]
private def Pm22 := rows [96,512,1024,256,128,1537,385,1104,584,290,164]
private def Pm23 := rows [160,1088,1024,256,512,577,290,3073,2120,2096,134,896]
private def Pm24 := rows [768,384,512,64,32,3088,1160,2114,1027,2053,352,672]
private def Pm25 := rows [544,1088,1024,128,256,193,290,2088,592,2305,2054,1664]
private def Pm26 := rows [1088,1056,128,256,512,322,545,2564,2088,208,2051,1408]
private def Pm27 := rows [288,192,512,1024,2048,1153,770,2082,2113,1092,552,400]
private def Pm28 := rows [256,128,64,32,512,2312,2180,1090,1057,3088,896,608]
private def Pm29 := rows [768,512,64,32,128,5128,6148,2320,4225,1027,2592,1216,352]
private def Pm30 := rows [384,1024,512,64,32,4368,2568,4609,2081,196,6146,1344,1184]
private def Pm31 := rows [1536,128,256,64,32,3088,4616,2306,4228,2113,4129,672,1344]
private def Pm32 := rows [64,32,128,256,512,2114,1057,12292,9224,6160,4416,8736,1664,2432]
def Pshape (i : Fin 33) : Model := (if i.val<16 then (if i.val<8 then (if i.val<4 then (if i.val<2 then (if i.val<1 then Pm0 else Pm1) else (if i.val<3 then Pm2 else Pm3)) else (if i.val<6 then (if i.val<5 then Pm4 else Pm5) else (if i.val<7 then Pm6 else Pm7))) else (if i.val<12 then (if i.val<10 then (if i.val<9 then Pm8 else Pm9) else (if i.val<11 then Pm10 else Pm11)) else (if i.val<14 then (if i.val<13 then Pm12 else Pm13) else (if i.val<15 then Pm14 else Pm15)))) else (if i.val<24 then (if i.val<20 then (if i.val<18 then (if i.val<17 then Pm16 else Pm17) else (if i.val<19 then Pm18 else Pm19)) else (if i.val<22 then (if i.val<21 then Pm20 else Pm21) else (if i.val<23 then Pm22 else Pm23))) else (if i.val<28 then (if i.val<26 then (if i.val<25 then Pm24 else Pm25) else (if i.val<27 then Pm26 else Pm27)) else (if i.val<30 then (if i.val<29 then Pm28 else Pm29) else (if i.val<31 then Pm30 else (if i.val<32 then Pm31 else Pm32))))))
private def Jm0 := rows [0,0,0,0,0,0]
private def Jm1 := rows [0,0,0,64,64,64,56]
private def Jm2 := rows [0,0,64,64,64,64,60]
private def Jm3 := rows [0,64,64,64,64,64,62]
private def Jm4 := rows [0,192,64,64,128,128,14,50]
private def Jm5 := rows [192,128,128,64,64,64,57,7]
private def Jm6 := rows [64,64,64,128,128,128,7,56]
private def Jm7 := rows [0,0,64,64,128,128,140,112]
private def Jm8 := rows [0,128,128,64,64,64,184,70]
private def Jm9 := rows [0,320,384,64,128,256,138,84,38]
private def Jm10 := rows [192,320,384,64,128,256,11,21,38]
private def Jm11 := rows [320,384,128,256,64,64,177,70,11]
private def Jm12 := rows [320,256,256,64,128,128,137,112,7]
private def Jm13 := rows [384,320,256,256,128,64,162,81,15]
private def Jm14 := rows [0,256,256,128,128,64,416,88,70]
private def Jm15 := rows [768,384,640,576,256,64,168,70,19,13]
private def Jm16 := rows [0,576,640,768,256,128,386,100,88,14]
private def Jm17 := rows [576,640,128,256,256,512,385,70,88,35]
private def Jm18 := rows [768,640,256,128,512,64,416,74,69,19]
private def Jm19 := rows [640,384,64,256,512,832,164,67,42,49]
private def Jm20 := rows [576,640,768,256,128,512,385,82,76,39]
private def Jm21 := rows [0,192,384,576,256,512,266,518,84,168]
private def Jm22 := rows [640,320,576,128,256,64,166,73,530,261]
private def Jm23 := rows [384,320,512,512,128,64,162,81,515,268]
private def Jm24 := rows [768,192,128,64,256,512,522,262,145,97]
private def Jm25 := rows [384,640,576,256,64,64,180,67,521,262]
private def Jm26 := rows [0,768,128,64,256,512,392,580,82,162]
private def Jm27 := rows [1088,768,1280,512,128,1664,385,112,70,42,37]
private def Jm28 := rows [1152,768,1536,256,1024,64,672,321,138,70,21]
private def Jm29 := rows [768,1280,1536,1024,64,128,656,352,131,69,14]
private def Jm30 := rows [1152,64,1024,256,512,1792,642,321,168,112,37]
private def Jm31 := rows [0,576,1280,640,1152,256,386,88,100,1034,532]
private def Jm32 := rows [1280,640,1088,512,256,128,388,98,81,1034,517]
private def Jm33 := rows [768,1280,1152,128,512,64,416,76,67,1041,518]
private def Jm34 := rows [384,1152,1088,256,512,512,644,67,1033,112,262]
private def Jm35 := rows [1280,1152,576,512,256,128,388,98,81,1036,515]
private def Jm36 := rows [1088,384,640,1536,128,256,769,1046,98,76,137]
private def Jm37 := rows [640,192,1280,1536,128,256,770,1043,100,73,140]
private def Jm38 := rows [384,640,192,1536,1024,256,772,1031,97,74,152]
private def Jm39 := rows [0,384,640,64,256,512,1160,70,1042,1060,832]
private def Jm40 := rows [0,576,1536,256,128,1024,1282,784,200,134,100]
private def Jm41 := rows [0,576,1152,256,512,1024,1282,772,200,146,100]
private def Jm42 := rows [0,64,1024,512,256,128,386,608,1104,1160,772]
private def Jm43 := rows [1088,768,384,1152,512,1024,2305,2060,70,2066,41,704]
private def Jm44 := rows [2112,3072,768,1152,512,2048,385,584,1092,148,266,35]
private def Jm45 := rows [2112,2176,2048,1024,256,512,1281,1538,592,416,200,7]
private def Jm46 := rows [1152,384,64,1024,512,1792,2308,2051,98,2096,41,704]
private def Jm47 := rows [2112,1280,128,2048,512,3584,385,1092,578,304,162,41]
private def Jm48 := rows [192,3072,2560,1280,384,576,1057,2065,536,292,74,134]
private def Jm49 := rows [2560,768,2176,1088,256,1024,648,324,146,67,2088,1029]
private def Jm50 := rows [1088,2176,1024,256,512,2816,641,322,168,112,2053,1058]
private def Jm51 := rows [3072,2560,1088,384,512,256,2308,1544,104,146,133,67]
private def Jm52 := rows [0,640,768,1280,64,1024,2192,322,140,2054,2088,1600]
private def Jm53 := rows [0,2176,1280,1088,512,2048,2312,1538,580,400,140,98]
private def Jm54 := rows [0,192,1280,3072,512,2048,1538,2306,644,336,76,168]
private def Jm55 := rows [0,1280,64,128,512,1024,2308,2568,578,400,2082,1216]
private def Jm56 := rows [0,1088,2176,3072,256,512,2306,1540,592,416,138,76]
private def Jm57 := rows [0,192,512,256,2048,1024,770,3074,1096,2116,416,656]
private def Jm58 := rows [4224,5120,1280,2560,2112,4096,656,321,2180,1096,518,280,35]
private def Jm59 := rows [4160,4224,3072,2304,1536,4096,385,578,1096,2192,276,524,35]
private def Jm60 := rows [2112,2560,1152,1024,2048,256,385,580,4192,4226,4108,19,1792]
private def Jm61 := rows [2560,3072,1088,2048,256,128,772,4384,208,4161,4102,11,1664]
private def Jm62 := rows [2304,2560,1088,1024,2048,128,388,608,4161,4226,4108,19,1792]
private def Jm63 := rows [2176,64,256,2048,1024,3584,4610,4353,644,352,4144,41,1216]
private def Jm64 := rows [2112,4224,4352,2048,512,1024,385,1090,580,1296,672,4105,2054]
private def Jm65 := rows [0,768,3072,64,128,2048,4616,5136,6146,1090,644,292,448]
private def Jm66 := rows [0,576,1536,256,128,1024,2178,4176,6152,4102,2084,1344,896]
private def Jm67 := rows [0,576,2304,1024,128,2048,5122,4624,1540,386,328,4132,2240]
private def Jm68 := rows [0,2560,2304,128,64,1024,5136,4360,644,1282,608,4102,2240]
private def Jm69 := rows [0,320,640,4096,2048,1024,4610,4356,1154,2116,2336,1552,200]
private def Jm70 := rows [0,1024,128,64,256,512,2568,2308,4240,4192,6146,1216,1792]
private def Jm71 := rows [4608,5120,320,2176,2048,4096,644,1096,10244,8257,8322,280,35,1792]
private def Jm72 := rows [2112,2304,1536,640,1024,2048,12289,8456,4226,4108,8212,35,832,1216]
private def Jm73 := rows [4160,1280,6144,2176,4096,512,1153,328,642,8480,8258,8204,21,3584]
private def Jm74 := rows [4224,5120,2112,2304,4096,512,388,577,1096,8352,8450,8204,19,3584]
private def Jm75 := rows [5120,384,6144,2112,4096,512,1160,578,10242,8352,8257,268,21,1792]
private def Jm76 := rows [4160,5120,2304,2176,4096,512,1281,776,196,8352,8258,8204,19,3584]
private def Jm77 := rows [1536,2304,8320,8256,8192,4096,1160,2116,5122,6145,321,642,800,28]
private def Jm78 := rows [3072,2560,2048,256,64,128,4240,8288,5128,12290,8449,7,832,1664]
private def Jm79 := rows [0,1088,128,256,512,1024,2178,4164,10248,6160,8226,832,8832,5376]
private def Jm80 := rows [0,192,1024,256,512,2048,4354,10242,8264,6160,12292,672,1600,1408]
private def Jm81 := rows [0,192,2048,1024,256,512,8450,4610,4176,8352,6152,9220,1408,2624]
private def Jm82 := rows [2304,2176,1536,1024,2048,64,8736,20482,24577,16452,4108,19,9344,4416,896]
private def Jm83 := rows [3072,4352,4608,4096,64,128,18448,8736,9218,16516,16641,8257,14,2432,1600]
private def Jm84 := rows [2560,5120,4160,4096,128,256,3076,24592,16928,8449,8258,16449,14,1664,2432]
private def Jm85 := rows [2560,2176,1280,1024,2048,64,20512,24578,16900,8449,4108,19,9280,4736,448]
private def Jm86 := rows [2560,3072,1280,2048,64,128,20496,24608,16900,8449,4102,11,9280,4736,448]
private def Jm87 := rows [3072,4160,4608,4096,256,128,2306,9248,16464,24580,16513,8257,14,2688,1792]
private def Jm88 := rows [2560,4224,5120,4096,64,256,16656,24578,608,8449,10244,17409,14,1664,2240]
private def Jm89 := rows [3072,4608,4352,4096,64,128,10256,17440,16900,8450,8321,16449,14,1600,2432]
private def Jm90 := rows [2112,2304,8320,5120,8704,4096,385,1092,578,16656,16520,16387,8232,4116,3584]
private def Jm91 := rows [0,512,1024,256,64,128,2192,4192,24584,20482,10244,17472,8832,5376,2816]
private def Jm92 := rows [3072,2560,2048,64,256,128,49160,36896,24592,5122,8705,7,17024,34048,4416,8384]
private def Jm93 := rows [3072,2560,2048,64,128,256,49160,36880,9248,12290,16641,7,17024,33536,5184,8384]
private def Jm94 := rows [2560,3072,2048,64,128,256,49160,8464,32928,12289,20482,7,34304,17024,9280,4416]
private def Jm95 := rows [3072,4352,8704,8320,4096,64,34848,17416,16898,33028,32897,16449,8210,4108,2432,1600]
private def Jm96 := rows [3072,4608,8256,8448,4096,128,2564,17440,49160,32834,32897,16449,8210,4108,2432,1792]
private def Jm97 := rows [2560,5120,4352,2048,64,128,73744,81952,49156,33793,8706,4105,2054,17472,8576,66304,32960]
def Jshape (i : Fin 98) : Model := (if i.val<49 then (if i.val<24 then (if i.val<12 then (if i.val<6 then (if i.val<3 then (if i.val<1 then Jm0 else (if i.val<2 then Jm1 else Jm2)) else (if i.val<4 then Jm3 else (if i.val<5 then Jm4 else Jm5))) else (if i.val<9 then (if i.val<7 then Jm6 else (if i.val<8 then Jm7 else Jm8)) else (if i.val<10 then Jm9 else (if i.val<11 then Jm10 else Jm11)))) else (if i.val<18 then (if i.val<15 then (if i.val<13 then Jm12 else (if i.val<14 then Jm13 else Jm14)) else (if i.val<16 then Jm15 else (if i.val<17 then Jm16 else Jm17))) else (if i.val<21 then (if i.val<19 then Jm18 else (if i.val<20 then Jm19 else Jm20)) else (if i.val<22 then Jm21 else (if i.val<23 then Jm22 else Jm23))))) else (if i.val<36 then (if i.val<30 then (if i.val<27 then (if i.val<25 then Jm24 else (if i.val<26 then Jm25 else Jm26)) else (if i.val<28 then Jm27 else (if i.val<29 then Jm28 else Jm29))) else (if i.val<33 then (if i.val<31 then Jm30 else (if i.val<32 then Jm31 else Jm32)) else (if i.val<34 then Jm33 else (if i.val<35 then Jm34 else Jm35)))) else (if i.val<42 then (if i.val<39 then (if i.val<37 then Jm36 else (if i.val<38 then Jm37 else Jm38)) else (if i.val<40 then Jm39 else (if i.val<41 then Jm40 else Jm41))) else (if i.val<45 then (if i.val<43 then Jm42 else (if i.val<44 then Jm43 else Jm44)) else (if i.val<47 then (if i.val<46 then Jm45 else Jm46) else (if i.val<48 then Jm47 else Jm48)))))) else (if i.val<73 then (if i.val<61 then (if i.val<55 then (if i.val<52 then (if i.val<50 then Jm49 else (if i.val<51 then Jm50 else Jm51)) else (if i.val<53 then Jm52 else (if i.val<54 then Jm53 else Jm54))) else (if i.val<58 then (if i.val<56 then Jm55 else (if i.val<57 then Jm56 else Jm57)) else (if i.val<59 then Jm58 else (if i.val<60 then Jm59 else Jm60)))) else (if i.val<67 then (if i.val<64 then (if i.val<62 then Jm61 else (if i.val<63 then Jm62 else Jm63)) else (if i.val<65 then Jm64 else (if i.val<66 then Jm65 else Jm66))) else (if i.val<70 then (if i.val<68 then Jm67 else (if i.val<69 then Jm68 else Jm69)) else (if i.val<71 then Jm70 else (if i.val<72 then Jm71 else Jm72))))) else (if i.val<85 then (if i.val<79 then (if i.val<76 then (if i.val<74 then Jm73 else (if i.val<75 then Jm74 else Jm75)) else (if i.val<77 then Jm76 else (if i.val<78 then Jm77 else Jm78))) else (if i.val<82 then (if i.val<80 then Jm79 else (if i.val<81 then Jm80 else Jm81)) else (if i.val<83 then Jm82 else (if i.val<84 then Jm83 else Jm84)))) else (if i.val<91 then (if i.val<88 then (if i.val<86 then Jm85 else (if i.val<87 then Jm86 else Jm87)) else (if i.val<89 then Jm88 else (if i.val<90 then Jm89 else Jm90))) else (if i.val<94 then (if i.val<92 then Jm91 else (if i.val<93 then Jm92 else Jm93)) else (if i.val<96 then (if i.val<95 then Jm94 else Jm95) else (if i.val<97 then Jm96 else Jm97)))))))
-- R7 TYPE TABLE END

end ErdosGyarfas.Round7Search.Transfer
