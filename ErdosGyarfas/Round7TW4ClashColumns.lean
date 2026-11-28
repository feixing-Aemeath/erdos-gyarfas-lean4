import ErdosGyarfas.Round7TW4ClashWeak

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Clash

private def columnWords : Array Nat := #[
0x380000001f0000001c800000018000000180000001800000018000000040000000400000004000000040000000400000d880000001800000018000000180000000400000004000000040000000400000004000000040000000400000000000000000000000000000000000000000000000000000000000000400000010000000e800000004000002c0000000000000000400000388000000300000000000000018000000020000001e000000000000000800000016000000060000000000000000000000000000000600000006000000000000000080000000000000060000000400000001800000008000000100000000000000030000000100000004000000004000000c00000000400000000000000080000001000000020000000000000001800000018000000000000000000000000000000000000000000000000,
0x70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000600000000000000000000000000000000000000008000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000200000000000000000000000000000000800000008000000000000000c0000000000000000000000000000000000000000000000000000001c0000001000000019000000000000000000000000000000000000000400000004000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xc00000780000007c000000780000007800000078000000030000001c0000001c0000001c0000000100000000800000fc000001f8000001f8000000f80000007c0000007c0000003c000000030000000180000000800000004000000000000000000000000000000000000000000000000000000000007e0000000000000007f000000030000003c000007f80000000180000000400000020000000000000000000000006000000c000000000c0000012000000700000003000000000800000010000000800000034000000008000000200000005800000010000000e000000190000003c000000008000003c0000000000000000000000040000000400000006000000088000000e0000000000000001000000010000000480000000c0000006000000060000000000000000000000000000000000000000000000000,
0x0,
0xf0000000ec000001e0000001e0000000f00000000600000070000000700000003800000002000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000000780000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000100000000000000000c000000120000000000000000000000040000000000000008000000000000000000000000000000000000000000000000000000180000001800000019000000100000000000000000000000020000000400000004000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x2c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x3e0000007c0000007f000000fe000000fc0000007e000000038000003f0000003e0000001f0000000180000000c00000fc000001fc000001f8000000fc0000007e0000007c0000003e000000030000000180000000800000004000000000000000000000000000000000000000000000000000000000007f8000000001000001c0000000700000000000007fe0000000340000038000000003000003c00000001e0000000600000060000000040000001600000060000000340000000c00000001000000044000003e00000000800000030000000100000003800000180000001c0000001c000000010000001c00000000000000030000000300000004400000060000000c0000001e000000000000000180000001000000008000000100000007000000060000000000000000000000000000000000000000000000000,
0xc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000070000000000000000000000000000000000000000c000000000000000000000000000000000000000c00000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x3c0000007c0000007c000000780000007800000078000000030000001c0000001c0000001c0000000100000000800000fe000001f8000001f8000000f80000007c0000007c0000003c00000003000000018000000080000000400000070000000f0000000e000000008000001e000000018000000040007f8000000000000007f0000000300000000000007f80000003e00000007800000006000007f00000000d00000001000000e00000000400000004000000f0000000200000000e0000000100000006000000180000000c00000000800000040000000100000008800000120000003c0000000700000034000007f000000000000000020000000600000006000000060000000e00000000c000000000000002000000070000000100000000000000060000000700000006000000038000003e00000001800000070,
0x0,
0x78000000f8000000ec000001e0000001e0000000f000000006000000700000007000000038000000020000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000000180000001c0000000100000000000000000000000000000000000001a00000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000200000002000000000000001c0000000300000000e0000001800000000000000000000000800000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000200000002000000010000000000000002000000000000000000000018000000300000000c0000000000000004000000180,
0x0,
0xf8000007e0000007f000000fe000000fc0000007e000000038000003f0000003e0000001f0000000180000000c00000fe000001fc000001f8000000fc0000007e0000007c0000003e00000003000000018000000080000000400000078000000f0000000f80000000c000001f000000018000000040007fe000000060400007c0000000000000007c00007fe000000001000000060000003c0000001c0000000800000004400000e0000000070000001e000000e00000003c0000000700000003000000060000003e000000070000000680000001000000018000000d0000001f0000001c00000006000000320000002e0000000e000000040000000640000006000000170000001e00000000c0000002400000024000000700000000c000000300000006000000070000001f000000018000003e000000018000000f8,
0x0,
0xc000000000000000000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000004000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000018000000000000000c0000000000000004000000000,
0x0,
0x3f00000000c000006c4000001f0000001f8000000f80000000c000001f0000001f8000000f80000000c0000000c00000dc8000003e0000003f0000001f0000003e0000003f0000001f0000000180000001800000004000000040000007c000000f8000000f80000000c000001f0000000180000000400007f8000000780000000000000000c0000066000007f8000007c0000000700000003c000007f000000034000000070000001e0000000e0000000c00000006000000004000000e00000001c000000f800000000000000f0000000440000001800000060000000c8000000200000006000000048000001e000001fc0000000c8000000f80000006400000050000001e0000000600000000c00000008000000240000003000000018000000040000001800000078000001f000000078000001f00000001c000000f8,
0x0,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0xfc00000072000001f8000001fc000000fc000000060000007c0000007e0000003e0000000300000001000000e4000003f0000003f8000001f8000000f8000000fc0000007c00000006000000020000000100000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000001f00000000000007c00000000000000000000000000000000000000000000000000000001c00000000000000070000001c0000001f80000000000000004000000100000007000000000000000040000000c000000040000003000000000000000700000000c00000060000000000000001000000018000000100000000c000000200000001800000000000000040000000400000000000000000000000e0000000c0000000000000000000000000000000000000000000000000,
0x7e00000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000007800000038000000000000000000000000000000018000000000000007c0000000000000000000000000000003800000008000000100000000000000018000000080000000800000008000000200000003000000000000000000000000000000000000000100000000800000010000000000000001000000000000000000000000400000004000000080000000300000000000000000000000000000000000000000000000000000000000000000,
0xc000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000e000000000000000600000000000000000000000000000004000000000000000000000000000000008000000080000000000000000000000080000000000000000000000100000002000000000000000000000000000000000000000000000000000000018000000000000000000000000000000020000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000]
def column (h : Fin 27) : Nat := (columnWords[h.val]?).getD 0
def allLanes : Nat := 0x100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001

private def cell (h : Fin 27) (i : Nat) : Bool :=
  if hi : i<81 then
    ((column h >>> (32*i)) % (2^32)) == coreMask ⟨i,hi⟩ h
  else false

private def maskCell (i : Nat) := allLanes.testBit (32*i)
private theorem allLanesOK_0 : Span maskCell 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem allLanesOK_16 : Span maskCell 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem allLanesOK_32 : Span maskCell 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem allLanesOK_48 : Span maskCell 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem allLanesOK_64 : Span maskCell 64 80 := byPage _ 64 16 (by decide +kernel)
theorem allLanesOK : Span maskCell 0 80 := (splitPage 32 (splitPage 16 allLanesOK_0 allLanesOK_16) (splitPage 48 allLanesOK_32 (splitPage 64 allLanesOK_48 allLanesOK_64)))
private theorem checked0_0 : Span (cell 0) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked0_16 : Span (cell 0) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked0_32 : Span (cell 0) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked0_48 : Span (cell 0) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked0_64 : Span (cell 0) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked0_80 : Span (cell 0) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked0 : Span (cell 0) 0 81 := (splitPage 48 (splitPage 16 checked0_0 (splitPage 32 checked0_16 checked0_32)) (splitPage 64 checked0_48 (splitPage 80 checked0_64 checked0_80)))
private theorem checked1_0 : Span (cell 1) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked1_16 : Span (cell 1) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked1_32 : Span (cell 1) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked1_48 : Span (cell 1) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked1_64 : Span (cell 1) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked1_80 : Span (cell 1) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked1 : Span (cell 1) 0 81 := (splitPage 48 (splitPage 16 checked1_0 (splitPage 32 checked1_16 checked1_32)) (splitPage 64 checked1_48 (splitPage 80 checked1_64 checked1_80)))
private theorem checked2_0 : Span (cell 2) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked2_16 : Span (cell 2) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked2_32 : Span (cell 2) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked2_48 : Span (cell 2) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked2_64 : Span (cell 2) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked2_80 : Span (cell 2) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked2 : Span (cell 2) 0 81 := (splitPage 48 (splitPage 16 checked2_0 (splitPage 32 checked2_16 checked2_32)) (splitPage 64 checked2_48 (splitPage 80 checked2_64 checked2_80)))
private theorem checked3_0 : Span (cell 3) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked3_16 : Span (cell 3) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked3_32 : Span (cell 3) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked3_48 : Span (cell 3) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked3_64 : Span (cell 3) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked3_80 : Span (cell 3) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked3 : Span (cell 3) 0 81 := (splitPage 48 (splitPage 16 checked3_0 (splitPage 32 checked3_16 checked3_32)) (splitPage 64 checked3_48 (splitPage 80 checked3_64 checked3_80)))
private theorem checked4_0 : Span (cell 4) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked4_16 : Span (cell 4) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked4_32 : Span (cell 4) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked4_48 : Span (cell 4) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked4_64 : Span (cell 4) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked4_80 : Span (cell 4) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked4 : Span (cell 4) 0 81 := (splitPage 48 (splitPage 16 checked4_0 (splitPage 32 checked4_16 checked4_32)) (splitPage 64 checked4_48 (splitPage 80 checked4_64 checked4_80)))
private theorem checked5_0 : Span (cell 5) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked5_16 : Span (cell 5) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked5_32 : Span (cell 5) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked5_48 : Span (cell 5) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked5_64 : Span (cell 5) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked5_80 : Span (cell 5) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked5 : Span (cell 5) 0 81 := (splitPage 48 (splitPage 16 checked5_0 (splitPage 32 checked5_16 checked5_32)) (splitPage 64 checked5_48 (splitPage 80 checked5_64 checked5_80)))
private theorem checked6_0 : Span (cell 6) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked6_16 : Span (cell 6) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked6_32 : Span (cell 6) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked6_48 : Span (cell 6) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked6_64 : Span (cell 6) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked6_80 : Span (cell 6) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked6 : Span (cell 6) 0 81 := (splitPage 48 (splitPage 16 checked6_0 (splitPage 32 checked6_16 checked6_32)) (splitPage 64 checked6_48 (splitPage 80 checked6_64 checked6_80)))
private theorem checked7_0 : Span (cell 7) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked7_16 : Span (cell 7) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked7_32 : Span (cell 7) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked7_48 : Span (cell 7) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked7_64 : Span (cell 7) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked7_80 : Span (cell 7) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked7 : Span (cell 7) 0 81 := (splitPage 48 (splitPage 16 checked7_0 (splitPage 32 checked7_16 checked7_32)) (splitPage 64 checked7_48 (splitPage 80 checked7_64 checked7_80)))
private theorem checked8_0 : Span (cell 8) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked8_16 : Span (cell 8) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked8_32 : Span (cell 8) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked8_48 : Span (cell 8) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked8_64 : Span (cell 8) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked8_80 : Span (cell 8) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked8 : Span (cell 8) 0 81 := (splitPage 48 (splitPage 16 checked8_0 (splitPage 32 checked8_16 checked8_32)) (splitPage 64 checked8_48 (splitPage 80 checked8_64 checked8_80)))
private theorem checked9_0 : Span (cell 9) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked9_16 : Span (cell 9) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked9_32 : Span (cell 9) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked9_48 : Span (cell 9) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked9_64 : Span (cell 9) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked9_80 : Span (cell 9) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked9 : Span (cell 9) 0 81 := (splitPage 48 (splitPage 16 checked9_0 (splitPage 32 checked9_16 checked9_32)) (splitPage 64 checked9_48 (splitPage 80 checked9_64 checked9_80)))
private theorem checked10_0 : Span (cell 10) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked10_16 : Span (cell 10) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked10_32 : Span (cell 10) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked10_48 : Span (cell 10) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked10_64 : Span (cell 10) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked10_80 : Span (cell 10) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked10 : Span (cell 10) 0 81 := (splitPage 48 (splitPage 16 checked10_0 (splitPage 32 checked10_16 checked10_32)) (splitPage 64 checked10_48 (splitPage 80 checked10_64 checked10_80)))
private theorem checked11_0 : Span (cell 11) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked11_16 : Span (cell 11) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked11_32 : Span (cell 11) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked11_48 : Span (cell 11) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked11_64 : Span (cell 11) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked11_80 : Span (cell 11) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked11 : Span (cell 11) 0 81 := (splitPage 48 (splitPage 16 checked11_0 (splitPage 32 checked11_16 checked11_32)) (splitPage 64 checked11_48 (splitPage 80 checked11_64 checked11_80)))
private theorem checked12_0 : Span (cell 12) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked12_16 : Span (cell 12) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked12_32 : Span (cell 12) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked12_48 : Span (cell 12) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked12_64 : Span (cell 12) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked12_80 : Span (cell 12) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked12 : Span (cell 12) 0 81 := (splitPage 48 (splitPage 16 checked12_0 (splitPage 32 checked12_16 checked12_32)) (splitPage 64 checked12_48 (splitPage 80 checked12_64 checked12_80)))
private theorem checked13_0 : Span (cell 13) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked13_16 : Span (cell 13) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked13_32 : Span (cell 13) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked13_48 : Span (cell 13) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked13_64 : Span (cell 13) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked13_80 : Span (cell 13) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked13 : Span (cell 13) 0 81 := (splitPage 48 (splitPage 16 checked13_0 (splitPage 32 checked13_16 checked13_32)) (splitPage 64 checked13_48 (splitPage 80 checked13_64 checked13_80)))
private theorem checked14_0 : Span (cell 14) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked14_16 : Span (cell 14) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked14_32 : Span (cell 14) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked14_48 : Span (cell 14) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked14_64 : Span (cell 14) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked14_80 : Span (cell 14) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked14 : Span (cell 14) 0 81 := (splitPage 48 (splitPage 16 checked14_0 (splitPage 32 checked14_16 checked14_32)) (splitPage 64 checked14_48 (splitPage 80 checked14_64 checked14_80)))
private theorem checked15_0 : Span (cell 15) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked15_16 : Span (cell 15) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked15_32 : Span (cell 15) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked15_48 : Span (cell 15) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked15_64 : Span (cell 15) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked15_80 : Span (cell 15) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked15 : Span (cell 15) 0 81 := (splitPage 48 (splitPage 16 checked15_0 (splitPage 32 checked15_16 checked15_32)) (splitPage 64 checked15_48 (splitPage 80 checked15_64 checked15_80)))
private theorem checked16_0 : Span (cell 16) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked16_16 : Span (cell 16) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked16_32 : Span (cell 16) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked16_48 : Span (cell 16) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked16_64 : Span (cell 16) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked16_80 : Span (cell 16) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked16 : Span (cell 16) 0 81 := (splitPage 48 (splitPage 16 checked16_0 (splitPage 32 checked16_16 checked16_32)) (splitPage 64 checked16_48 (splitPage 80 checked16_64 checked16_80)))
private theorem checked17_0 : Span (cell 17) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked17_16 : Span (cell 17) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked17_32 : Span (cell 17) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked17_48 : Span (cell 17) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked17_64 : Span (cell 17) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked17_80 : Span (cell 17) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked17 : Span (cell 17) 0 81 := (splitPage 48 (splitPage 16 checked17_0 (splitPage 32 checked17_16 checked17_32)) (splitPage 64 checked17_48 (splitPage 80 checked17_64 checked17_80)))
private theorem checked18_0 : Span (cell 18) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked18_16 : Span (cell 18) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked18_32 : Span (cell 18) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked18_48 : Span (cell 18) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked18_64 : Span (cell 18) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked18_80 : Span (cell 18) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked18 : Span (cell 18) 0 81 := (splitPage 48 (splitPage 16 checked18_0 (splitPage 32 checked18_16 checked18_32)) (splitPage 64 checked18_48 (splitPage 80 checked18_64 checked18_80)))
private theorem checked19_0 : Span (cell 19) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked19_16 : Span (cell 19) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked19_32 : Span (cell 19) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked19_48 : Span (cell 19) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked19_64 : Span (cell 19) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked19_80 : Span (cell 19) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked19 : Span (cell 19) 0 81 := (splitPage 48 (splitPage 16 checked19_0 (splitPage 32 checked19_16 checked19_32)) (splitPage 64 checked19_48 (splitPage 80 checked19_64 checked19_80)))
private theorem checked20_0 : Span (cell 20) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked20_16 : Span (cell 20) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked20_32 : Span (cell 20) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked20_48 : Span (cell 20) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked20_64 : Span (cell 20) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked20_80 : Span (cell 20) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked20 : Span (cell 20) 0 81 := (splitPage 48 (splitPage 16 checked20_0 (splitPage 32 checked20_16 checked20_32)) (splitPage 64 checked20_48 (splitPage 80 checked20_64 checked20_80)))
private theorem checked21_0 : Span (cell 21) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked21_16 : Span (cell 21) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked21_32 : Span (cell 21) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked21_48 : Span (cell 21) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked21_64 : Span (cell 21) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked21_80 : Span (cell 21) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked21 : Span (cell 21) 0 81 := (splitPage 48 (splitPage 16 checked21_0 (splitPage 32 checked21_16 checked21_32)) (splitPage 64 checked21_48 (splitPage 80 checked21_64 checked21_80)))
private theorem checked22_0 : Span (cell 22) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked22_16 : Span (cell 22) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked22_32 : Span (cell 22) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked22_48 : Span (cell 22) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked22_64 : Span (cell 22) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked22_80 : Span (cell 22) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked22 : Span (cell 22) 0 81 := (splitPage 48 (splitPage 16 checked22_0 (splitPage 32 checked22_16 checked22_32)) (splitPage 64 checked22_48 (splitPage 80 checked22_64 checked22_80)))
private theorem checked23_0 : Span (cell 23) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked23_16 : Span (cell 23) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked23_32 : Span (cell 23) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked23_48 : Span (cell 23) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked23_64 : Span (cell 23) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked23_80 : Span (cell 23) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked23 : Span (cell 23) 0 81 := (splitPage 48 (splitPage 16 checked23_0 (splitPage 32 checked23_16 checked23_32)) (splitPage 64 checked23_48 (splitPage 80 checked23_64 checked23_80)))
private theorem checked24_0 : Span (cell 24) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked24_16 : Span (cell 24) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked24_32 : Span (cell 24) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked24_48 : Span (cell 24) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked24_64 : Span (cell 24) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked24_80 : Span (cell 24) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked24 : Span (cell 24) 0 81 := (splitPage 48 (splitPage 16 checked24_0 (splitPage 32 checked24_16 checked24_32)) (splitPage 64 checked24_48 (splitPage 80 checked24_64 checked24_80)))
private theorem checked25_0 : Span (cell 25) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked25_16 : Span (cell 25) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked25_32 : Span (cell 25) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked25_48 : Span (cell 25) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked25_64 : Span (cell 25) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked25_80 : Span (cell 25) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked25 : Span (cell 25) 0 81 := (splitPage 48 (splitPage 16 checked25_0 (splitPage 32 checked25_16 checked25_32)) (splitPage 64 checked25_48 (splitPage 80 checked25_64 checked25_80)))
private theorem checked26_0 : Span (cell 26) 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem checked26_16 : Span (cell 26) 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem checked26_32 : Span (cell 26) 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem checked26_48 : Span (cell 26) 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem checked26_64 : Span (cell 26) 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem checked26_80 : Span (cell 26) 80 81 := byPage _ 80 1 (by decide +kernel)
theorem checked26 : Span (cell 26) 0 81 := (splitPage 48 (splitPage 16 checked26_0 (splitPage 32 checked26_16 checked26_32)) (splitPage 64 checked26_48 (splitPage 80 checked26_64 checked26_80)))

theorem column_valid (h : Fin 27) (i : Fin 81) : ColumnSound coreMask column h i := by
  have ok : cell h i.val=true := by
    match h with
    | 0 => exact checked0 _ (Nat.zero_le _) i.isLt
    | 1 => exact checked1 _ (Nat.zero_le _) i.isLt
    | 2 => exact checked2 _ (Nat.zero_le _) i.isLt
    | 3 => exact checked3 _ (Nat.zero_le _) i.isLt
    | 4 => exact checked4 _ (Nat.zero_le _) i.isLt
    | 5 => exact checked5 _ (Nat.zero_le _) i.isLt
    | 6 => exact checked6 _ (Nat.zero_le _) i.isLt
    | 7 => exact checked7 _ (Nat.zero_le _) i.isLt
    | 8 => exact checked8 _ (Nat.zero_le _) i.isLt
    | 9 => exact checked9 _ (Nat.zero_le _) i.isLt
    | 10 => exact checked10 _ (Nat.zero_le _) i.isLt
    | 11 => exact checked11 _ (Nat.zero_le _) i.isLt
    | 12 => exact checked12 _ (Nat.zero_le _) i.isLt
    | 13 => exact checked13 _ (Nat.zero_le _) i.isLt
    | 14 => exact checked14 _ (Nat.zero_le _) i.isLt
    | 15 => exact checked15 _ (Nat.zero_le _) i.isLt
    | 16 => exact checked16 _ (Nat.zero_le _) i.isLt
    | 17 => exact checked17 _ (Nat.zero_le _) i.isLt
    | 18 => exact checked18 _ (Nat.zero_le _) i.isLt
    | 19 => exact checked19 _ (Nat.zero_le _) i.isLt
    | 20 => exact checked20 _ (Nat.zero_le _) i.isLt
    | 21 => exact checked21 _ (Nat.zero_le _) i.isLt
    | 22 => exact checked22 _ (Nat.zero_le _) i.isLt
    | 23 => exact checked23 _ (Nat.zero_le _) i.isLt
    | 24 => exact checked24 _ (Nat.zero_le _) i.isLt
    | 25 => exact checked25 _ (Nat.zero_le _) i.isLt
    | 26 => exact checked26 _ (Nat.zero_le _) i.isLt
    | ⟨j+27,h⟩ => omega
  simpa [cell,i.isLt,ColumnSound] using ok

end ErdosGyarfas.Round7Proof.WidthFour.Clash
