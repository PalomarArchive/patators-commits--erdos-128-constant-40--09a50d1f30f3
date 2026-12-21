module

public import Erdos128Const40.Flag7CertSuiteInit

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace Erdos128Flag7

/-! ### 1. Zero-BVar Closed Binary Tree (`BVec`) & Single-Constructor Strict Box (`SBox`) -/

inductive BVec (α : Type) where
  | leaf (v : α)
  | node (mid : Nat) (l r : BVec α)

def BVec.get {α : Type} : BVec α → Nat → α
  | .leaf v, _ => v
  | .node mid l r, i => bif Nat.ble i mid then l.get i else r.get i

def BMat.get {α : Type} : BVec (BVec α) → Nat → Nat → α
  | .leaf row, _, i => row.get i
  | .node mid l r, j, i => bif Nat.ble j mid then BMat.get l j i else BMat.get r j i

def BVec3.get {α : Type} : BVec (BVec (BVec α)) → Nat → Nat → Nat → α
  | .leaf mat, _, j, i => BMat.get mat j i
  | .node mid l r, b, j, i => bif Nat.ble b mid then BVec3.get l b j i else BVec3.get r b j i

inductive SBox (α : Type) where
  | mk : α → SBox α
  | nil : SBox α

def SBox.getPN : SBox PN → PN
  | .mk v => v
  | .nil => PN.zero

def boxNat (n : Nat) : SBox Nat :=
  match n with
  | 0 => .mk 0
  | m + 1 => .mk (Nat.succ m)

def boxPN (a : PN) : SBox PN :=
  match a.pos, a.neg with
  | 0, 0 => .mk PN.zero
  | 0, bn + 1 => .mk ⟨0, Nat.succ bn⟩
  | ap + 1, 0 => .mk ⟨Nat.succ ap, 0⟩
  | ap + 1, bn + 1 => .mk ⟨Nat.succ ap, Nat.succ bn⟩

/-! ### 2. Closed Precomputed Static `BVec` Lookup Tables -/

def canonR3InfoBV : BVec (Nat × Nat) := (BVec.node (nat_lit 3) (BVec.node (nat_lit 1) (BVec.node (nat_lit 0) (BVec.leaf ((nat_lit 0), (nat_lit 0))) (BVec.leaf ((nat_lit 1), (nat_lit 0)))) (BVec.node (nat_lit 2) (BVec.leaf ((nat_lit 1), (nat_lit 1))) (BVec.leaf ((nat_lit 2), (nat_lit 0))))) (BVec.node (nat_lit 5) (BVec.node (nat_lit 4) (BVec.leaf ((nat_lit 1), (nat_lit 3))) (BVec.leaf ((nat_lit 2), (nat_lit 2)))) (BVec.node (nat_lit 6) (BVec.leaf ((nat_lit 2), (nat_lit 4))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))))
def canonR5InfoBV : BVec (Nat × Nat) := (BVec.node (nat_lit 511) (BVec.node (nat_lit 255) (BVec.node (nat_lit 127) (BVec.node (nat_lit 63) (BVec.node (nat_lit 31) (BVec.node (nat_lit 15) (BVec.node (nat_lit 7) (BVec.node (nat_lit 3) (BVec.node (nat_lit 1) (BVec.node (nat_lit 0) (BVec.leaf ((nat_lit 0), (nat_lit 0))) (BVec.leaf ((nat_lit 1), (nat_lit 0)))) (BVec.node (nat_lit 2) (BVec.leaf ((nat_lit 1), (nat_lit 6))) (BVec.leaf ((nat_lit 2), (nat_lit 0))))) (BVec.node (nat_lit 5) (BVec.node (nat_lit 4) (BVec.leaf ((nat_lit 1), (nat_lit 12))) (BVec.leaf ((nat_lit 2), (nat_lit 2)))) (BVec.node (nat_lit 6) (BVec.leaf ((nat_lit 2), (nat_lit 8))) (BVec.leaf ((nat_lit 3), (nat_lit 0)))))) (BVec.node (nat_lit 11) (BVec.node (nat_lit 9) (BVec.node (nat_lit 8) (BVec.leaf ((nat_lit 1), (nat_lit 18))) (BVec.leaf ((nat_lit 2), (nat_lit 4)))) (BVec.node (nat_lit 10) (BVec.leaf ((nat_lit 2), (nat_lit 10))) (BVec.leaf ((nat_lit 3), (nat_lit 1))))) (BVec.node (nat_lit 13) (BVec.node (nat_lit 12) (BVec.leaf ((nat_lit 2), (nat_lit 16))) (BVec.leaf ((nat_lit 3), (nat_lit 3)))) (BVec.node (nat_lit 14) (BVec.leaf ((nat_lit 3), (nat_lit 9))) (BVec.leaf ((nat_lit 4), (nat_lit 0))))))) (BVec.node (nat_lit 23) (BVec.node (nat_lit 19) (BVec.node (nat_lit 17) (BVec.node (nat_lit 16) (BVec.leaf ((nat_lit 1), (nat_lit 30))) (BVec.leaf ((nat_lit 2), (nat_lit 24)))) (BVec.node (nat_lit 18) (BVec.leaf ((nat_lit 2), (nat_lit 48))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 21) (BVec.node (nat_lit 20) (BVec.leaf ((nat_lit 5), (nat_lit 0))) (BVec.leaf ((nat_lit 6), (nat_lit 0)))) (BVec.node (nat_lit 22) (BVec.leaf ((nat_lit 6), (nat_lit 6))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 27) (BVec.node (nat_lit 25) (BVec.node (nat_lit 24) (BVec.leaf ((nat_lit 5), (nat_lit 1))) (BVec.leaf ((nat_lit 6), (nat_lit 1)))) (BVec.node (nat_lit 26) (BVec.leaf ((nat_lit 6), (nat_lit 7))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 29) (BVec.node (nat_lit 28) (BVec.leaf ((nat_lit 7), (nat_lit 0))) (BVec.leaf ((nat_lit 8), (nat_lit 0)))) (BVec.node (nat_lit 30) (BVec.leaf ((nat_lit 8), (nat_lit 6))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))))) (BVec.node (nat_lit 47) (BVec.node (nat_lit 39) (BVec.node (nat_lit 35) (BVec.node (nat_lit 33) (BVec.node (nat_lit 32) (BVec.leaf ((nat_lit 1), (nat_lit 36))) (BVec.leaf ((nat_lit 2), (nat_lit 26)))) (BVec.node (nat_lit 34) (BVec.leaf ((nat_lit 5), (nat_lit 2))) (BVec.leaf ((nat_lit 6), (nat_lit 2))))) (BVec.node (nat_lit 37) (BVec.node (nat_lit 36) (BVec.leaf ((nat_lit 2), (nat_lit 72))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 38) (BVec.leaf ((nat_lit 6), (nat_lit 12))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 43) (BVec.node (nat_lit 41) (BVec.node (nat_lit 40) (BVec.leaf ((nat_lit 5), (nat_lit 3))) (BVec.leaf ((nat_lit 6), (nat_lit 3)))) (BVec.node (nat_lit 42) (BVec.leaf ((nat_lit 7), (nat_lit 2))) (BVec.leaf ((nat_lit 8), (nat_lit 2))))) (BVec.node (nat_lit 45) (BVec.node (nat_lit 44) (BVec.leaf ((nat_lit 6), (nat_lit 13))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 46) (BVec.leaf ((nat_lit 8), (nat_lit 12))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))))) (BVec.node (nat_lit 55) (BVec.node (nat_lit 51) (BVec.node (nat_lit 49) (BVec.node (nat_lit 48) (BVec.leaf ((nat_lit 2), (nat_lit 32))) (BVec.leaf ((nat_lit 3), (nat_lit 24)))) (BVec.node (nat_lit 50) (BVec.leaf ((nat_lit 6), (nat_lit 30))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 53) (BVec.node (nat_lit 52) (BVec.leaf ((nat_lit 6), (nat_lit 36))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 54) (BVec.leaf ((nat_lit 9), (nat_lit 0))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 59) (BVec.node (nat_lit 57) (BVec.node (nat_lit 56) (BVec.leaf ((nat_lit 7), (nat_lit 28))) (BVec.leaf ((nat_lit 8), (nat_lit 28)))) (BVec.node (nat_lit 58) (BVec.leaf ((nat_lit 10), (nat_lit 0))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 61) (BVec.node (nat_lit 60) (BVec.leaf ((nat_lit 10), (nat_lit 2))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 62) (BVec.leaf ((nat_lit 11), (nat_lit 0))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))))))) (BVec.node (nat_lit 95) (BVec.node (nat_lit 79) (BVec.node (nat_lit 71) (BVec.node (nat_lit 67) (BVec.node (nat_lit 65) (BVec.node (nat_lit 64) (BVec.leaf ((nat_lit 1), (nat_lit 42))) (BVec.leaf ((nat_lit 2), (nat_lit 28)))) (BVec.node (nat_lit 66) (BVec.leaf ((nat_lit 5), (nat_lit 4))) (BVec.leaf ((nat_lit 6), (nat_lit 4))))) (BVec.node (nat_lit 69) (BVec.node (nat_lit 68) (BVec.leaf ((nat_lit 5), (nat_lit 5))) (BVec.leaf ((nat_lit 6), (nat_lit 5)))) (BVec.node (nat_lit 70) (BVec.leaf ((nat_lit 7), (nat_lit 4))) (BVec.leaf ((nat_lit 8), (nat_lit 4)))))) (BVec.node (nat_lit 75) (BVec.node (nat_lit 73) (BVec.node (nat_lit 72) (BVec.leaf ((nat_lit 2), (nat_lit 96))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 74) (BVec.leaf ((nat_lit 6), (nat_lit 18))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 77) (BVec.node (nat_lit 76) (BVec.leaf ((nat_lit 6), (nat_lit 19))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 78) (BVec.leaf ((nat_lit 8), (nat_lit 18))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))))) (BVec.node (nat_lit 87) (BVec.node (nat_lit 83) (BVec.node (nat_lit 81) (BVec.node (nat_lit 80) (BVec.leaf ((nat_lit 2), (nat_lit 34))) (BVec.leaf ((nat_lit 3), (nat_lit 25)))) (BVec.node (nat_lit 82) (BVec.leaf ((nat_lit 6), (nat_lit 31))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 85) (BVec.node (nat_lit 84) (BVec.leaf ((nat_lit 7), (nat_lit 26))) (BVec.leaf ((nat_lit 8), (nat_lit 26)))) (BVec.node (nat_lit 86) (BVec.leaf ((nat_lit 10), (nat_lit 1))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 91) (BVec.node (nat_lit 89) (BVec.node (nat_lit 88) (BVec.leaf ((nat_lit 6), (nat_lit 42))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 90) (BVec.leaf ((nat_lit 9), (nat_lit 1))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 93) (BVec.node (nat_lit 92) (BVec.leaf ((nat_lit 10), (nat_lit 4))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 94) (BVec.leaf ((nat_lit 11), (nat_lit 1))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))))) (BVec.node (nat_lit 111) (BVec.node (nat_lit 103) (BVec.node (nat_lit 99) (BVec.node (nat_lit 97) (BVec.node (nat_lit 96) (BVec.leaf ((nat_lit 2), (nat_lit 40))) (BVec.leaf ((nat_lit 3), (nat_lit 27)))) (BVec.node (nat_lit 98) (BVec.leaf ((nat_lit 7), (nat_lit 24))) (BVec.leaf ((nat_lit 8), (nat_lit 24))))) (BVec.node (nat_lit 101) (BVec.node (nat_lit 100) (BVec.leaf ((nat_lit 6), (nat_lit 37))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 102) (BVec.leaf ((nat_lit 10), (nat_lit 3))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 107) (BVec.node (nat_lit 105) (BVec.node (nat_lit 104) (BVec.leaf ((nat_lit 6), (nat_lit 43))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 106) (BVec.leaf ((nat_lit 10), (nat_lit 5))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 109) (BVec.node (nat_lit 108) (BVec.leaf ((nat_lit 9), (nat_lit 3))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 110) (BVec.leaf ((nat_lit 11), (nat_lit 3))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))))) (BVec.node (nat_lit 119) (BVec.node (nat_lit 115) (BVec.node (nat_lit 113) (BVec.node (nat_lit 112) (BVec.leaf ((nat_lit 3), (nat_lit 33))) (BVec.leaf ((nat_lit 4), (nat_lit 24)))) (BVec.node (nat_lit 114) (BVec.leaf ((nat_lit 8), (nat_lit 30))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 117) (BVec.node (nat_lit 116) (BVec.leaf ((nat_lit 8), (nat_lit 36))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 118) (BVec.leaf ((nat_lit 11), (nat_lit 24))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 123) (BVec.node (nat_lit 121) (BVec.node (nat_lit 120) (BVec.leaf ((nat_lit 8), (nat_lit 42))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 122) (BVec.leaf ((nat_lit 11), (nat_lit 25))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 125) (BVec.node (nat_lit 124) (BVec.leaf ((nat_lit 11), (nat_lit 27))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 126) (BVec.leaf ((nat_lit 12), (nat_lit 0))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))))))) (BVec.node (nat_lit 191) (BVec.node (nat_lit 159) (BVec.node (nat_lit 143) (BVec.node (nat_lit 135) (BVec.node (nat_lit 131) (BVec.node (nat_lit 129) (BVec.node (nat_lit 128) (BVec.leaf ((nat_lit 1), (nat_lit 60))) (BVec.leaf ((nat_lit 5), (nat_lit 8)))) (BVec.node (nat_lit 130) (BVec.leaf ((nat_lit 2), (nat_lit 50))) (BVec.leaf ((nat_lit 6), (nat_lit 8))))) (BVec.node (nat_lit 133) (BVec.node (nat_lit 132) (BVec.leaf ((nat_lit 2), (nat_lit 74))) (BVec.leaf ((nat_lit 6), (nat_lit 14)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 139) (BVec.node (nat_lit 137) (BVec.node (nat_lit 136) (BVec.leaf ((nat_lit 5), (nat_lit 9))) (BVec.leaf ((nat_lit 7), (nat_lit 8)))) (BVec.node (nat_lit 138) (BVec.leaf ((nat_lit 6), (nat_lit 9))) (BVec.leaf ((nat_lit 8), (nat_lit 8))))) (BVec.node (nat_lit 141) (BVec.node (nat_lit 140) (BVec.leaf ((nat_lit 6), (nat_lit 15))) (BVec.leaf ((nat_lit 8), (nat_lit 14)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 151) (BVec.node (nat_lit 147) (BVec.node (nat_lit 145) (BVec.node (nat_lit 144) (BVec.leaf ((nat_lit 2), (nat_lit 56))) (BVec.leaf ((nat_lit 6), (nat_lit 32)))) (BVec.node (nat_lit 146) (BVec.leaf ((nat_lit 3), (nat_lit 48))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 149) (BVec.node (nat_lit 148) (BVec.leaf ((nat_lit 6), (nat_lit 60))) (BVec.leaf ((nat_lit 9), (nat_lit 6)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 155) (BVec.node (nat_lit 153) (BVec.node (nat_lit 152) (BVec.leaf ((nat_lit 7), (nat_lit 52))) (BVec.leaf ((nat_lit 10), (nat_lit 6)))) (BVec.node (nat_lit 154) (BVec.leaf ((nat_lit 8), (nat_lit 52))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 157) (BVec.node (nat_lit 156) (BVec.leaf ((nat_lit 10), (nat_lit 8))) (BVec.leaf ((nat_lit 11), (nat_lit 6)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))))) (BVec.node (nat_lit 175) (BVec.node (nat_lit 167) (BVec.node (nat_lit 163) (BVec.node (nat_lit 161) (BVec.node (nat_lit 160) (BVec.leaf ((nat_lit 2), (nat_lit 80))) (BVec.leaf ((nat_lit 6), (nat_lit 38)))) (BVec.node (nat_lit 162) (BVec.leaf ((nat_lit 6), (nat_lit 62))) (BVec.leaf ((nat_lit 9), (nat_lit 12))))) (BVec.node (nat_lit 165) (BVec.node (nat_lit 164) (BVec.leaf ((nat_lit 3), (nat_lit 72))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 171) (BVec.node (nat_lit 169) (BVec.node (nat_lit 168) (BVec.leaf ((nat_lit 7), (nat_lit 76))) (BVec.leaf ((nat_lit 10), (nat_lit 12)))) (BVec.node (nat_lit 170) (BVec.leaf ((nat_lit 10), (nat_lit 14))) (BVec.leaf ((nat_lit 11), (nat_lit 12))))) (BVec.node (nat_lit 173) (BVec.node (nat_lit 172) (BVec.leaf ((nat_lit 8), (nat_lit 76))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 223) (BVec.node (nat_lit 207) (BVec.node (nat_lit 199) (BVec.node (nat_lit 195) (BVec.node (nat_lit 193) (BVec.node (nat_lit 192) (BVec.leaf ((nat_lit 5), (nat_lit 33))) (BVec.leaf ((nat_lit 7), (nat_lit 32)))) (BVec.node (nat_lit 194) (BVec.leaf ((nat_lit 7), (nat_lit 58))) (BVec.leaf ((nat_lit 10), (nat_lit 30))))) (BVec.node (nat_lit 197) (BVec.node (nat_lit 196) (BVec.leaf ((nat_lit 7), (nat_lit 82))) (BVec.leaf ((nat_lit 10), (nat_lit 36)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 203) (BVec.node (nat_lit 201) (BVec.node (nat_lit 200) (BVec.leaf ((nat_lit 7), (nat_lit 112))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 202) (BVec.leaf ((nat_lit 10), (nat_lit 66))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 205) (BVec.node (nat_lit 204) (BVec.leaf ((nat_lit 10), (nat_lit 90))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 215) (BVec.node (nat_lit 211) (BVec.node (nat_lit 209) (BVec.node (nat_lit 208) (BVec.leaf ((nat_lit 6), (nat_lit 33))) (BVec.leaf ((nat_lit 8), (nat_lit 32)))) (BVec.node (nat_lit 210) (BVec.leaf ((nat_lit 8), (nat_lit 58))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 213) (BVec.node (nat_lit 212) (BVec.leaf ((nat_lit 10), (nat_lit 38))) (BVec.leaf ((nat_lit 11), (nat_lit 36)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 219) (BVec.node (nat_lit 217) (BVec.node (nat_lit 216) (BVec.leaf ((nat_lit 10), (nat_lit 68))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 218) (BVec.leaf ((nat_lit 11), (nat_lit 66))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 221) (BVec.node (nat_lit 220) (BVec.leaf ((nat_lit 13), (nat_lit 0))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))))) (BVec.node (nat_lit 239) (BVec.node (nat_lit 231) (BVec.node (nat_lit 227) (BVec.node (nat_lit 225) (BVec.node (nat_lit 224) (BVec.leaf ((nat_lit 6), (nat_lit 39))) (BVec.leaf ((nat_lit 8), (nat_lit 38)))) (BVec.node (nat_lit 226) (BVec.leaf ((nat_lit 10), (nat_lit 32))) (BVec.leaf ((nat_lit 11), (nat_lit 30))))) (BVec.node (nat_lit 229) (BVec.node (nat_lit 228) (BVec.leaf ((nat_lit 8), (nat_lit 82))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 235) (BVec.node (nat_lit 233) (BVec.node (nat_lit 232) (BVec.leaf ((nat_lit 10), (nat_lit 92))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 234) (BVec.leaf ((nat_lit 13), (nat_lit 2))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 237) (BVec.node (nat_lit 236) (BVec.leaf ((nat_lit 11), (nat_lit 90))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))))) (BVec.node (nat_lit 383) (BVec.node (nat_lit 319) (BVec.node (nat_lit 287) (BVec.node (nat_lit 271) (BVec.node (nat_lit 263) (BVec.node (nat_lit 259) (BVec.node (nat_lit 257) (BVec.node (nat_lit 256) (BVec.leaf ((nat_lit 1), (nat_lit 66))) (BVec.leaf ((nat_lit 5), (nat_lit 10)))) (BVec.node (nat_lit 258) (BVec.leaf ((nat_lit 2), (nat_lit 52))) (BVec.leaf ((nat_lit 6), (nat_lit 10))))) (BVec.node (nat_lit 261) (BVec.node (nat_lit 260) (BVec.leaf ((nat_lit 5), (nat_lit 11))) (BVec.leaf ((nat_lit 7), (nat_lit 10)))) (BVec.node (nat_lit 262) (BVec.leaf ((nat_lit 6), (nat_lit 11))) (BVec.leaf ((nat_lit 8), (nat_lit 10)))))) (BVec.node (nat_lit 267) (BVec.node (nat_lit 265) (BVec.node (nat_lit 264) (BVec.leaf ((nat_lit 2), (nat_lit 98))) (BVec.leaf ((nat_lit 6), (nat_lit 20)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 269) (BVec.node (nat_lit 268) (BVec.leaf ((nat_lit 6), (nat_lit 21))) (BVec.leaf ((nat_lit 8), (nat_lit 20)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 279) (BVec.node (nat_lit 275) (BVec.node (nat_lit 273) (BVec.node (nat_lit 272) (BVec.leaf ((nat_lit 2), (nat_lit 58))) (BVec.leaf ((nat_lit 6), (nat_lit 34)))) (BVec.node (nat_lit 274) (BVec.leaf ((nat_lit 3), (nat_lit 49))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 277) (BVec.node (nat_lit 276) (BVec.leaf ((nat_lit 7), (nat_lit 50))) (BVec.leaf ((nat_lit 10), (nat_lit 7)))) (BVec.node (nat_lit 278) (BVec.leaf ((nat_lit 8), (nat_lit 50))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 283) (BVec.node (nat_lit 281) (BVec.node (nat_lit 280) (BVec.leaf ((nat_lit 6), (nat_lit 66))) (BVec.leaf ((nat_lit 9), (nat_lit 7)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 285) (BVec.node (nat_lit 284) (BVec.leaf ((nat_lit 10), (nat_lit 10))) (BVec.leaf ((nat_lit 11), (nat_lit 7)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))))) (BVec.node (nat_lit 303) (BVec.node (nat_lit 295) (BVec.node (nat_lit 291) (BVec.node (nat_lit 289) (BVec.node (nat_lit 288) (BVec.leaf ((nat_lit 5), (nat_lit 35))) (BVec.leaf ((nat_lit 7), (nat_lit 34)))) (BVec.node (nat_lit 290) (BVec.leaf ((nat_lit 7), (nat_lit 56))) (BVec.leaf ((nat_lit 10), (nat_lit 31))))) (BVec.node (nat_lit 293) (BVec.node (nat_lit 292) (BVec.leaf ((nat_lit 7), (nat_lit 88))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 294) (BVec.leaf ((nat_lit 10), (nat_lit 60))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 299) (BVec.node (nat_lit 297) (BVec.node (nat_lit 296) (BVec.leaf ((nat_lit 7), (nat_lit 106))) (BVec.leaf ((nat_lit 10), (nat_lit 42)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 301) (BVec.node (nat_lit 300) (BVec.leaf ((nat_lit 10), (nat_lit 91))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 311) (BVec.node (nat_lit 307) (BVec.node (nat_lit 305) (BVec.node (nat_lit 304) (BVec.leaf ((nat_lit 6), (nat_lit 35))) (BVec.leaf ((nat_lit 8), (nat_lit 34)))) (BVec.node (nat_lit 306) (BVec.leaf ((nat_lit 8), (nat_lit 56))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 309) (BVec.node (nat_lit 308) (BVec.leaf ((nat_lit 10), (nat_lit 62))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 310) (BVec.leaf ((nat_lit 11), (nat_lit 60))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 315) (BVec.node (nat_lit 313) (BVec.node (nat_lit 312) (BVec.leaf ((nat_lit 10), (nat_lit 44))) (BVec.leaf ((nat_lit 11), (nat_lit 42)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 317) (BVec.node (nat_lit 316) (BVec.leaf ((nat_lit 13), (nat_lit 1))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))))) (BVec.node (nat_lit 351) (BVec.node (nat_lit 335) (BVec.node (nat_lit 327) (BVec.node (nat_lit 323) (BVec.node (nat_lit 321) (BVec.node (nat_lit 320) (BVec.leaf ((nat_lit 2), (nat_lit 104))) (BVec.leaf ((nat_lit 6), (nat_lit 44)))) (BVec.node (nat_lit 322) (BVec.leaf ((nat_lit 6), (nat_lit 68))) (BVec.leaf ((nat_lit 9), (nat_lit 18))))) (BVec.node (nat_lit 325) (BVec.node (nat_lit 324) (BVec.leaf ((nat_lit 7), (nat_lit 100))) (BVec.leaf ((nat_lit 10), (nat_lit 18)))) (BVec.node (nat_lit 326) (BVec.leaf ((nat_lit 10), (nat_lit 20))) (BVec.leaf ((nat_lit 11), (nat_lit 18)))))) (BVec.node (nat_lit 331) (BVec.node (nat_lit 329) (BVec.node (nat_lit 328) (BVec.leaf ((nat_lit 3), (nat_lit 96))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 333) (BVec.node (nat_lit 332) (BVec.leaf ((nat_lit 8), (nat_lit 100))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 367) (BVec.node (nat_lit 359) (BVec.node (nat_lit 355) (BVec.node (nat_lit 353) (BVec.node (nat_lit 352) (BVec.leaf ((nat_lit 6), (nat_lit 45))) (BVec.leaf ((nat_lit 8), (nat_lit 44)))) (BVec.node (nat_lit 354) (BVec.leaf ((nat_lit 10), (nat_lit 34))) (BVec.leaf ((nat_lit 11), (nat_lit 31))))) (BVec.node (nat_lit 357) (BVec.node (nat_lit 356) (BVec.leaf ((nat_lit 10), (nat_lit 93))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 358) (BVec.leaf ((nat_lit 13), (nat_lit 4))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 363) (BVec.node (nat_lit 361) (BVec.node (nat_lit 360) (BVec.leaf ((nat_lit 8), (nat_lit 106))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 365) (BVec.node (nat_lit 364) (BVec.leaf ((nat_lit 11), (nat_lit 114))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 447) (BVec.node (nat_lit 415) (BVec.node (nat_lit 399) (BVec.node (nat_lit 391) (BVec.node (nat_lit 387) (BVec.node (nat_lit 385) (BVec.node (nat_lit 384) (BVec.leaf ((nat_lit 2), (nat_lit 64))) (BVec.leaf ((nat_lit 7), (nat_lit 48)))) (BVec.node (nat_lit 386) (BVec.leaf ((nat_lit 3), (nat_lit 51))) (BVec.leaf ((nat_lit 8), (nat_lit 48))))) (BVec.node (nat_lit 389) (BVec.node (nat_lit 388) (BVec.leaf ((nat_lit 6), (nat_lit 61))) (BVec.leaf ((nat_lit 10), (nat_lit 9)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 395) (BVec.node (nat_lit 393) (BVec.node (nat_lit 392) (BVec.leaf ((nat_lit 6), (nat_lit 67))) (BVec.leaf ((nat_lit 10), (nat_lit 11)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 397) (BVec.node (nat_lit 396) (BVec.leaf ((nat_lit 9), (nat_lit 9))) (BVec.leaf ((nat_lit 11), (nat_lit 9)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 407) (BVec.node (nat_lit 403) (BVec.node (nat_lit 401) (BVec.node (nat_lit 400) (BVec.leaf ((nat_lit 3), (nat_lit 57))) (BVec.leaf ((nat_lit 8), (nat_lit 54)))) (BVec.node (nat_lit 402) (BVec.leaf ((nat_lit 4), (nat_lit 48))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 405) (BVec.node (nat_lit 404) (BVec.leaf ((nat_lit 8), (nat_lit 60))) (BVec.leaf ((nat_lit 11), (nat_lit 48)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 411) (BVec.node (nat_lit 409) (BVec.node (nat_lit 408) (BVec.leaf ((nat_lit 8), (nat_lit 66))) (BVec.leaf ((nat_lit 11), (nat_lit 49)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 413) (BVec.node (nat_lit 412) (BVec.leaf ((nat_lit 11), (nat_lit 51))) (BVec.leaf ((nat_lit 12), (nat_lit 6)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))))) (BVec.node (nat_lit 431) (BVec.node (nat_lit 423) (BVec.node (nat_lit 419) (BVec.node (nat_lit 417) (BVec.node (nat_lit 416) (BVec.leaf ((nat_lit 6), (nat_lit 63))) (BVec.leaf ((nat_lit 10), (nat_lit 33)))) (BVec.node (nat_lit 418) (BVec.leaf ((nat_lit 8), (nat_lit 62))) (BVec.leaf ((nat_lit 11), (nat_lit 54))))) (BVec.node (nat_lit 421) (BVec.node (nat_lit 420) (BVec.leaf ((nat_lit 8), (nat_lit 88))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 427) (BVec.node (nat_lit 425) (BVec.node (nat_lit 424) (BVec.leaf ((nat_lit 10), (nat_lit 94))) (BVec.leaf ((nat_lit 13), (nat_lit 8)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 429) (BVec.node (nat_lit 428) (BVec.leaf ((nat_lit 11), (nat_lit 91))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 479) (BVec.node (nat_lit 463) (BVec.node (nat_lit 455) (BVec.node (nat_lit 451) (BVec.node (nat_lit 449) (BVec.node (nat_lit 448) (BVec.leaf ((nat_lit 6), (nat_lit 69))) (BVec.leaf ((nat_lit 10), (nat_lit 35)))) (BVec.node (nat_lit 450) (BVec.leaf ((nat_lit 8), (nat_lit 68))) (BVec.leaf ((nat_lit 11), (nat_lit 55))))) (BVec.node (nat_lit 453) (BVec.node (nat_lit 452) (BVec.leaf ((nat_lit 10), (nat_lit 95))) (BVec.leaf ((nat_lit 13), (nat_lit 10)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 459) (BVec.node (nat_lit 457) (BVec.node (nat_lit 456) (BVec.leaf ((nat_lit 8), (nat_lit 112))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 461) (BVec.node (nat_lit 460) (BVec.leaf ((nat_lit 11), (nat_lit 115))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 495) (BVec.node (nat_lit 487) (BVec.node (nat_lit 483) (BVec.node (nat_lit 481) (BVec.node (nat_lit 480) (BVec.leaf ((nat_lit 9), (nat_lit 33))) (BVec.leaf ((nat_lit 11), (nat_lit 33)))) (BVec.node (nat_lit 482) (BVec.leaf ((nat_lit 11), (nat_lit 57))) (BVec.leaf ((nat_lit 12), (nat_lit 30))))) (BVec.node (nat_lit 485) (BVec.node (nat_lit 484) (BVec.leaf ((nat_lit 11), (nat_lit 93))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 491) (BVec.node (nat_lit 489) (BVec.node (nat_lit 488) (BVec.leaf ((nat_lit 11), (nat_lit 117))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 493) (BVec.node (nat_lit 492) (BVec.leaf ((nat_lit 12), (nat_lit 90))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))))) (BVec.node (nat_lit 767) (BVec.node (nat_lit 639) (BVec.node (nat_lit 575) (BVec.node (nat_lit 543) (BVec.node (nat_lit 527) (BVec.node (nat_lit 519) (BVec.node (nat_lit 515) (BVec.node (nat_lit 513) (BVec.node (nat_lit 512) (BVec.leaf ((nat_lit 1), (nat_lit 90))) (BVec.leaf ((nat_lit 5), (nat_lit 16)))) (BVec.node (nat_lit 514) (BVec.leaf ((nat_lit 5), (nat_lit 17))) (BVec.leaf ((nat_lit 7), (nat_lit 16))))) (BVec.node (nat_lit 517) (BVec.node (nat_lit 516) (BVec.leaf ((nat_lit 2), (nat_lit 76))) (BVec.leaf ((nat_lit 6), (nat_lit 16)))) (BVec.node (nat_lit 518) (BVec.leaf ((nat_lit 6), (nat_lit 17))) (BVec.leaf ((nat_lit 8), (nat_lit 16)))))) (BVec.node (nat_lit 523) (BVec.node (nat_lit 521) (BVec.node (nat_lit 520) (BVec.leaf ((nat_lit 2), (nat_lit 100))) (BVec.leaf ((nat_lit 6), (nat_lit 22)))) (BVec.node (nat_lit 522) (BVec.leaf ((nat_lit 6), (nat_lit 23))) (BVec.leaf ((nat_lit 8), (nat_lit 22))))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 535) (BVec.node (nat_lit 531) (BVec.node (nat_lit 529) (BVec.node (nat_lit 528) (BVec.leaf ((nat_lit 5), (nat_lit 41))) (BVec.leaf ((nat_lit 7), (nat_lit 40)))) (BVec.node (nat_lit 530) (BVec.leaf ((nat_lit 7), (nat_lit 64))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 533) (BVec.node (nat_lit 532) (BVec.leaf ((nat_lit 7), (nat_lit 80))) (BVec.leaf ((nat_lit 10), (nat_lit 37)))) (BVec.node (nat_lit 534) (BVec.leaf ((nat_lit 10), (nat_lit 61))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 539) (BVec.node (nat_lit 537) (BVec.node (nat_lit 536) (BVec.leaf ((nat_lit 7), (nat_lit 104))) (BVec.leaf ((nat_lit 10), (nat_lit 43)))) (BVec.node (nat_lit 538) (BVec.leaf ((nat_lit 10), (nat_lit 67))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 559) (BVec.node (nat_lit 551) (BVec.node (nat_lit 547) (BVec.node (nat_lit 545) (BVec.node (nat_lit 544) (BVec.leaf ((nat_lit 2), (nat_lit 82))) (BVec.leaf ((nat_lit 6), (nat_lit 40)))) (BVec.node (nat_lit 546) (BVec.leaf ((nat_lit 7), (nat_lit 74))) (BVec.leaf ((nat_lit 10), (nat_lit 13))))) (BVec.node (nat_lit 549) (BVec.node (nat_lit 548) (BVec.leaf ((nat_lit 3), (nat_lit 73))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 550) (BVec.leaf ((nat_lit 8), (nat_lit 74))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 555) (BVec.node (nat_lit 553) (BVec.node (nat_lit 552) (BVec.leaf ((nat_lit 6), (nat_lit 90))) (BVec.leaf ((nat_lit 9), (nat_lit 13)))) (BVec.node (nat_lit 554) (BVec.leaf ((nat_lit 10), (nat_lit 16))) (BVec.leaf ((nat_lit 11), (nat_lit 13))))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 567) (BVec.node (nat_lit 563) (BVec.node (nat_lit 561) (BVec.node (nat_lit 560) (BVec.leaf ((nat_lit 6), (nat_lit 41))) (BVec.leaf ((nat_lit 8), (nat_lit 40)))) (BVec.node (nat_lit 562) (BVec.leaf ((nat_lit 10), (nat_lit 63))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 565) (BVec.node (nat_lit 564) (BVec.leaf ((nat_lit 8), (nat_lit 80))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 566) (BVec.leaf ((nat_lit 11), (nat_lit 84))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 571) (BVec.node (nat_lit 569) (BVec.node (nat_lit 568) (BVec.leaf ((nat_lit 10), (nat_lit 46))) (BVec.leaf ((nat_lit 11), (nat_lit 43)))) (BVec.node (nat_lit 570) (BVec.leaf ((nat_lit 13), (nat_lit 3))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))))) (BVec.node (nat_lit 607) (BVec.node (nat_lit 591) (BVec.node (nat_lit 583) (BVec.node (nat_lit 579) (BVec.node (nat_lit 577) (BVec.node (nat_lit 576) (BVec.leaf ((nat_lit 2), (nat_lit 106))) (BVec.leaf ((nat_lit 6), (nat_lit 46)))) (BVec.node (nat_lit 578) (BVec.leaf ((nat_lit 7), (nat_lit 98))) (BVec.leaf ((nat_lit 10), (nat_lit 19))))) (BVec.node (nat_lit 581) (BVec.node (nat_lit 580) (BVec.leaf ((nat_lit 6), (nat_lit 92))) (BVec.leaf ((nat_lit 9), (nat_lit 19)))) (BVec.node (nat_lit 582) (BVec.leaf ((nat_lit 10), (nat_lit 22))) (BVec.leaf ((nat_lit 11), (nat_lit 19)))))) (BVec.node (nat_lit 587) (BVec.node (nat_lit 585) (BVec.node (nat_lit 584) (BVec.leaf ((nat_lit 3), (nat_lit 97))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 586) (BVec.leaf ((nat_lit 8), (nat_lit 98))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 599) (BVec.node (nat_lit 595) (BVec.node (nat_lit 593) (BVec.node (nat_lit 592) (BVec.leaf ((nat_lit 6), (nat_lit 47))) (BVec.leaf ((nat_lit 8), (nat_lit 46)))) (BVec.node (nat_lit 594) (BVec.leaf ((nat_lit 10), (nat_lit 69))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 597) (BVec.node (nat_lit 596) (BVec.leaf ((nat_lit 10), (nat_lit 40))) (BVec.leaf ((nat_lit 11), (nat_lit 37)))) (BVec.node (nat_lit 598) (BVec.leaf ((nat_lit 13), (nat_lit 5))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 603) (BVec.node (nat_lit 601) (BVec.node (nat_lit 600) (BVec.leaf ((nat_lit 8), (nat_lit 104))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 602) (BVec.leaf ((nat_lit 11), (nat_lit 108))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 703) (BVec.node (nat_lit 671) (BVec.node (nat_lit 655) (BVec.node (nat_lit 647) (BVec.node (nat_lit 643) (BVec.node (nat_lit 641) (BVec.node (nat_lit 640) (BVec.leaf ((nat_lit 2), (nat_lit 88))) (BVec.leaf ((nat_lit 7), (nat_lit 72)))) (BVec.node (nat_lit 642) (BVec.leaf ((nat_lit 6), (nat_lit 64))) (BVec.leaf ((nat_lit 10), (nat_lit 15))))) (BVec.node (nat_lit 645) (BVec.node (nat_lit 644) (BVec.leaf ((nat_lit 3), (nat_lit 75))) (BVec.leaf ((nat_lit 8), (nat_lit 72)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 651) (BVec.node (nat_lit 649) (BVec.node (nat_lit 648) (BVec.leaf ((nat_lit 6), (nat_lit 91))) (BVec.leaf ((nat_lit 10), (nat_lit 17)))) (BVec.node (nat_lit 650) (BVec.leaf ((nat_lit 9), (nat_lit 15))) (BVec.leaf ((nat_lit 11), (nat_lit 15))))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 663) (BVec.node (nat_lit 659) (BVec.node (nat_lit 657) (BVec.node (nat_lit 656) (BVec.leaf ((nat_lit 6), (nat_lit 65))) (BVec.leaf ((nat_lit 10), (nat_lit 39)))) (BVec.node (nat_lit 658) (BVec.leaf ((nat_lit 8), (nat_lit 64))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 661) (BVec.node (nat_lit 660) (BVec.leaf ((nat_lit 8), (nat_lit 86))) (BVec.leaf ((nat_lit 11), (nat_lit 78)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 667) (BVec.node (nat_lit 665) (BVec.node (nat_lit 664) (BVec.leaf ((nat_lit 10), (nat_lit 70))) (BVec.leaf ((nat_lit 13), (nat_lit 9)))) (BVec.node (nat_lit 666) (BVec.leaf ((nat_lit 11), (nat_lit 67))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 687) (BVec.node (nat_lit 679) (BVec.node (nat_lit 675) (BVec.node (nat_lit 673) (BVec.node (nat_lit 672) (BVec.leaf ((nat_lit 3), (nat_lit 81))) (BVec.leaf ((nat_lit 8), (nat_lit 78)))) (BVec.node (nat_lit 674) (BVec.leaf ((nat_lit 8), (nat_lit 84))) (BVec.leaf ((nat_lit 11), (nat_lit 72))))) (BVec.node (nat_lit 677) (BVec.node (nat_lit 676) (BVec.leaf ((nat_lit 4), (nat_lit 72))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 683) (BVec.node (nat_lit 681) (BVec.node (nat_lit 680) (BVec.leaf ((nat_lit 8), (nat_lit 90))) (BVec.leaf ((nat_lit 11), (nat_lit 73)))) (BVec.node (nat_lit 682) (BVec.leaf ((nat_lit 11), (nat_lit 75))) (BVec.leaf ((nat_lit 12), (nat_lit 12))))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 735) (BVec.node (nat_lit 719) (BVec.node (nat_lit 711) (BVec.node (nat_lit 707) (BVec.node (nat_lit 705) (BVec.node (nat_lit 704) (BVec.leaf ((nat_lit 6), (nat_lit 93))) (BVec.leaf ((nat_lit 10), (nat_lit 41)))) (BVec.node (nat_lit 706) (BVec.leaf ((nat_lit 10), (nat_lit 71))) (BVec.leaf ((nat_lit 13), (nat_lit 16))))) (BVec.node (nat_lit 709) (BVec.node (nat_lit 708) (BVec.leaf ((nat_lit 8), (nat_lit 92))) (BVec.leaf ((nat_lit 11), (nat_lit 79)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 715) (BVec.node (nat_lit 713) (BVec.node (nat_lit 712) (BVec.leaf ((nat_lit 8), (nat_lit 118))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 714) (BVec.leaf ((nat_lit 11), (nat_lit 109))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 727) (BVec.node (nat_lit 723) (BVec.node (nat_lit 721) (BVec.node (nat_lit 720) (BVec.leaf ((nat_lit 9), (nat_lit 39))) (BVec.leaf ((nat_lit 11), (nat_lit 39)))) (BVec.node (nat_lit 722) (BVec.leaf ((nat_lit 11), (nat_lit 69))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 725) (BVec.node (nat_lit 724) (BVec.leaf ((nat_lit 11), (nat_lit 81))) (BVec.leaf ((nat_lit 12), (nat_lit 36)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 731) (BVec.node (nat_lit 729) (BVec.node (nat_lit 728) (BVec.leaf ((nat_lit 11), (nat_lit 111))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 730) (BVec.leaf ((nat_lit 12), (nat_lit 66))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 895) (BVec.node (nat_lit 831) (BVec.node (nat_lit 799) (BVec.node (nat_lit 783) (BVec.node (nat_lit 775) (BVec.node (nat_lit 771) (BVec.node (nat_lit 769) (BVec.node (nat_lit 768) (BVec.leaf ((nat_lit 2), (nat_lit 112))) (BVec.leaf ((nat_lit 7), (nat_lit 96)))) (BVec.node (nat_lit 770) (BVec.leaf ((nat_lit 6), (nat_lit 70))) (BVec.leaf ((nat_lit 10), (nat_lit 21))))) (BVec.node (nat_lit 773) (BVec.node (nat_lit 772) (BVec.leaf ((nat_lit 6), (nat_lit 94))) (BVec.leaf ((nat_lit 10), (nat_lit 23)))) (BVec.node (nat_lit 774) (BVec.leaf ((nat_lit 9), (nat_lit 21))) (BVec.leaf ((nat_lit 11), (nat_lit 21)))))) (BVec.node (nat_lit 779) (BVec.node (nat_lit 777) (BVec.node (nat_lit 776) (BVec.leaf ((nat_lit 3), (nat_lit 99))) (BVec.leaf ((nat_lit 8), (nat_lit 96)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 791) (BVec.node (nat_lit 787) (BVec.node (nat_lit 785) (BVec.node (nat_lit 784) (BVec.leaf ((nat_lit 6), (nat_lit 71))) (BVec.leaf ((nat_lit 10), (nat_lit 45)))) (BVec.node (nat_lit 786) (BVec.leaf ((nat_lit 8), (nat_lit 70))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 789) (BVec.node (nat_lit 788) (BVec.leaf ((nat_lit 10), (nat_lit 64))) (BVec.leaf ((nat_lit 13), (nat_lit 11)))) (BVec.node (nat_lit 790) (BVec.leaf ((nat_lit 11), (nat_lit 61))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 795) (BVec.node (nat_lit 793) (BVec.node (nat_lit 792) (BVec.leaf ((nat_lit 8), (nat_lit 110))) (BVec.leaf ((nat_lit 11), (nat_lit 102)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 815) (BVec.node (nat_lit 807) (BVec.node (nat_lit 803) (BVec.node (nat_lit 801) (BVec.node (nat_lit 800) (BVec.leaf ((nat_lit 6), (nat_lit 95))) (BVec.leaf ((nat_lit 10), (nat_lit 47)))) (BVec.node (nat_lit 802) (BVec.leaf ((nat_lit 10), (nat_lit 65))) (BVec.leaf ((nat_lit 13), (nat_lit 17))))) (BVec.node (nat_lit 805) (BVec.node (nat_lit 804) (BVec.leaf ((nat_lit 8), (nat_lit 94))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 806) (BVec.leaf ((nat_lit 11), (nat_lit 85))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 811) (BVec.node (nat_lit 809) (BVec.node (nat_lit 808) (BVec.leaf ((nat_lit 8), (nat_lit 116))) (BVec.leaf ((nat_lit 11), (nat_lit 103)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 823) (BVec.node (nat_lit 819) (BVec.node (nat_lit 817) (BVec.node (nat_lit 816) (BVec.leaf ((nat_lit 9), (nat_lit 45))) (BVec.leaf ((nat_lit 11), (nat_lit 45)))) (BVec.node (nat_lit 818) (BVec.leaf ((nat_lit 11), (nat_lit 63))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.node (nat_lit 821) (BVec.node (nat_lit 820) (BVec.leaf ((nat_lit 11), (nat_lit 87))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.node (nat_lit 822) (BVec.leaf ((nat_lit 12), (nat_lit 60))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))))) (BVec.node (nat_lit 827) (BVec.node (nat_lit 825) (BVec.node (nat_lit 824) (BVec.leaf ((nat_lit 11), (nat_lit 105))) (BVec.leaf ((nat_lit 12), (nat_lit 42)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))))) (BVec.node (nat_lit 863) (BVec.node (nat_lit 847) (BVec.node (nat_lit 839) (BVec.node (nat_lit 835) (BVec.node (nat_lit 833) (BVec.node (nat_lit 832) (BVec.leaf ((nat_lit 3), (nat_lit 105))) (BVec.leaf ((nat_lit 8), (nat_lit 102)))) (BVec.node (nat_lit 834) (BVec.leaf ((nat_lit 8), (nat_lit 108))) (BVec.leaf ((nat_lit 11), (nat_lit 96))))) (BVec.node (nat_lit 837) (BVec.node (nat_lit 836) (BVec.leaf ((nat_lit 8), (nat_lit 114))) (BVec.leaf ((nat_lit 11), (nat_lit 97)))) (BVec.node (nat_lit 838) (BVec.leaf ((nat_lit 11), (nat_lit 99))) (BVec.leaf ((nat_lit 12), (nat_lit 18)))))) (BVec.node (nat_lit 843) (BVec.node (nat_lit 841) (BVec.node (nat_lit 840) (BVec.leaf ((nat_lit 4), (nat_lit 96))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.leaf ((nat_lit 0), (nat_lit 0)))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))) (BVec.leaf ((nat_lit 0), (nat_lit 0))))))
def perm3BV : BVec Perm3 := (BVec.node (nat_lit 2) (BVec.node (nat_lit 1) (BVec.node (nat_lit 0) (BVec.leaf (Perm3.mk (nat_lit 0) (nat_lit 1) (nat_lit 2))) (BVec.leaf (Perm3.mk (nat_lit 0) (nat_lit 2) (nat_lit 1)))) (BVec.leaf (Perm3.mk (nat_lit 1) (nat_lit 0) (nat_lit 2)))) (BVec.node (nat_lit 4) (BVec.node (nat_lit 3) (BVec.leaf (Perm3.mk (nat_lit 1) (nat_lit 2) (nat_lit 0))) (BVec.leaf (Perm3.mk (nat_lit 2) (nat_lit 0) (nat_lit 1)))) (BVec.leaf (Perm3.mk (nat_lit 2) (nat_lit 1) (nat_lit 0)))))
def perm5BV : BVec Perm5 := (BVec.node (nat_lit 59) (BVec.node (nat_lit 29) (BVec.node (nat_lit 14) (BVec.node (nat_lit 7) (BVec.node (nat_lit 3) (BVec.node (nat_lit 1) (BVec.node (nat_lit 0) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 1) (nat_lit 2) (nat_lit 3) (nat_lit 4))) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 1) (nat_lit 2) (nat_lit 4) (nat_lit 3)))) (BVec.node (nat_lit 2) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 1) (nat_lit 3) (nat_lit 2) (nat_lit 4))) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 1) (nat_lit 3) (nat_lit 4) (nat_lit 2))))) (BVec.node (nat_lit 5) (BVec.node (nat_lit 4) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 1) (nat_lit 4) (nat_lit 2) (nat_lit 3))) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 1) (nat_lit 4) (nat_lit 3) (nat_lit 2)))) (BVec.node (nat_lit 6) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 2) (nat_lit 1) (nat_lit 3) (nat_lit 4))) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 2) (nat_lit 1) (nat_lit 4) (nat_lit 3)))))) (BVec.node (nat_lit 11) (BVec.node (nat_lit 9) (BVec.node (nat_lit 8) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 2) (nat_lit 3) (nat_lit 1) (nat_lit 4))) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 2) (nat_lit 3) (nat_lit 4) (nat_lit 1)))) (BVec.node (nat_lit 10) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 2) (nat_lit 4) (nat_lit 1) (nat_lit 3))) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 2) (nat_lit 4) (nat_lit 3) (nat_lit 1))))) (BVec.node (nat_lit 13) (BVec.node (nat_lit 12) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 3) (nat_lit 1) (nat_lit 2) (nat_lit 4))) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 3) (nat_lit 1) (nat_lit 4) (nat_lit 2)))) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 3) (nat_lit 2) (nat_lit 1) (nat_lit 4)))))) (BVec.node (nat_lit 22) (BVec.node (nat_lit 18) (BVec.node (nat_lit 16) (BVec.node (nat_lit 15) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 3) (nat_lit 2) (nat_lit 4) (nat_lit 1))) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 3) (nat_lit 4) (nat_lit 1) (nat_lit 2)))) (BVec.node (nat_lit 17) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 3) (nat_lit 4) (nat_lit 2) (nat_lit 1))) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 4) (nat_lit 1) (nat_lit 2) (nat_lit 3))))) (BVec.node (nat_lit 20) (BVec.node (nat_lit 19) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 4) (nat_lit 1) (nat_lit 3) (nat_lit 2))) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 4) (nat_lit 2) (nat_lit 1) (nat_lit 3)))) (BVec.node (nat_lit 21) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 4) (nat_lit 2) (nat_lit 3) (nat_lit 1))) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 4) (nat_lit 3) (nat_lit 1) (nat_lit 2)))))) (BVec.node (nat_lit 26) (BVec.node (nat_lit 24) (BVec.node (nat_lit 23) (BVec.leaf (Perm5.mk (nat_lit 0) (nat_lit 4) (nat_lit 3) (nat_lit 2) (nat_lit 1))) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 0) (nat_lit 2) (nat_lit 3) (nat_lit 4)))) (BVec.node (nat_lit 25) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 0) (nat_lit 2) (nat_lit 4) (nat_lit 3))) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 0) (nat_lit 3) (nat_lit 2) (nat_lit 4))))) (BVec.node (nat_lit 28) (BVec.node (nat_lit 27) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 0) (nat_lit 3) (nat_lit 4) (nat_lit 2))) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 0) (nat_lit 4) (nat_lit 2) (nat_lit 3)))) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 0) (nat_lit 4) (nat_lit 3) (nat_lit 2))))))) (BVec.node (nat_lit 44) (BVec.node (nat_lit 37) (BVec.node (nat_lit 33) (BVec.node (nat_lit 31) (BVec.node (nat_lit 30) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 2) (nat_lit 0) (nat_lit 3) (nat_lit 4))) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 2) (nat_lit 0) (nat_lit 4) (nat_lit 3)))) (BVec.node (nat_lit 32) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 2) (nat_lit 3) (nat_lit 0) (nat_lit 4))) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 2) (nat_lit 3) (nat_lit 4) (nat_lit 0))))) (BVec.node (nat_lit 35) (BVec.node (nat_lit 34) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 2) (nat_lit 4) (nat_lit 0) (nat_lit 3))) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 2) (nat_lit 4) (nat_lit 3) (nat_lit 0)))) (BVec.node (nat_lit 36) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 3) (nat_lit 0) (nat_lit 2) (nat_lit 4))) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 3) (nat_lit 0) (nat_lit 4) (nat_lit 2)))))) (BVec.node (nat_lit 41) (BVec.node (nat_lit 39) (BVec.node (nat_lit 38) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 3) (nat_lit 2) (nat_lit 0) (nat_lit 4))) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 3) (nat_lit 2) (nat_lit 4) (nat_lit 0)))) (BVec.node (nat_lit 40) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 3) (nat_lit 4) (nat_lit 0) (nat_lit 2))) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 3) (nat_lit 4) (nat_lit 2) (nat_lit 0))))) (BVec.node (nat_lit 43) (BVec.node (nat_lit 42) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 4) (nat_lit 0) (nat_lit 2) (nat_lit 3))) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 4) (nat_lit 0) (nat_lit 3) (nat_lit 2)))) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 4) (nat_lit 2) (nat_lit 0) (nat_lit 3)))))) (BVec.node (nat_lit 52) (BVec.node (nat_lit 48) (BVec.node (nat_lit 46) (BVec.node (nat_lit 45) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 4) (nat_lit 2) (nat_lit 3) (nat_lit 0))) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 4) (nat_lit 3) (nat_lit 0) (nat_lit 2)))) (BVec.node (nat_lit 47) (BVec.leaf (Perm5.mk (nat_lit 1) (nat_lit 4) (nat_lit 3) (nat_lit 2) (nat_lit 0))) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 0) (nat_lit 1) (nat_lit 3) (nat_lit 4))))) (BVec.node (nat_lit 50) (BVec.node (nat_lit 49) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 0) (nat_lit 1) (nat_lit 4) (nat_lit 3))) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 0) (nat_lit 3) (nat_lit 1) (nat_lit 4)))) (BVec.node (nat_lit 51) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 0) (nat_lit 3) (nat_lit 4) (nat_lit 1))) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 0) (nat_lit 4) (nat_lit 1) (nat_lit 3)))))) (BVec.node (nat_lit 56) (BVec.node (nat_lit 54) (BVec.node (nat_lit 53) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 0) (nat_lit 4) (nat_lit 3) (nat_lit 1))) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 1) (nat_lit 0) (nat_lit 3) (nat_lit 4)))) (BVec.node (nat_lit 55) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 1) (nat_lit 0) (nat_lit 4) (nat_lit 3))) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 1) (nat_lit 3) (nat_lit 0) (nat_lit 4))))) (BVec.node (nat_lit 58) (BVec.node (nat_lit 57) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 1) (nat_lit 3) (nat_lit 4) (nat_lit 0))) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 1) (nat_lit 4) (nat_lit 0) (nat_lit 3)))) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 1) (nat_lit 4) (nat_lit 3) (nat_lit 0)))))))) (BVec.node (nat_lit 89) (BVec.node (nat_lit 74) (BVec.node (nat_lit 67) (BVec.node (nat_lit 63) (BVec.node (nat_lit 61) (BVec.node (nat_lit 60) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 3) (nat_lit 0) (nat_lit 1) (nat_lit 4))) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 3) (nat_lit 0) (nat_lit 4) (nat_lit 1)))) (BVec.node (nat_lit 62) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 3) (nat_lit 1) (nat_lit 0) (nat_lit 4))) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 3) (nat_lit 1) (nat_lit 4) (nat_lit 0))))) (BVec.node (nat_lit 65) (BVec.node (nat_lit 64) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 3) (nat_lit 4) (nat_lit 0) (nat_lit 1))) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 3) (nat_lit 4) (nat_lit 1) (nat_lit 0)))) (BVec.node (nat_lit 66) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 4) (nat_lit 0) (nat_lit 1) (nat_lit 3))) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 4) (nat_lit 0) (nat_lit 3) (nat_lit 1)))))) (BVec.node (nat_lit 71) (BVec.node (nat_lit 69) (BVec.node (nat_lit 68) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 4) (nat_lit 1) (nat_lit 0) (nat_lit 3))) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 4) (nat_lit 1) (nat_lit 3) (nat_lit 0)))) (BVec.node (nat_lit 70) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 4) (nat_lit 3) (nat_lit 0) (nat_lit 1))) (BVec.leaf (Perm5.mk (nat_lit 2) (nat_lit 4) (nat_lit 3) (nat_lit 1) (nat_lit 0))))) (BVec.node (nat_lit 73) (BVec.node (nat_lit 72) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 0) (nat_lit 1) (nat_lit 2) (nat_lit 4))) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 0) (nat_lit 1) (nat_lit 4) (nat_lit 2)))) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 0) (nat_lit 2) (nat_lit 1) (nat_lit 4)))))) (BVec.node (nat_lit 82) (BVec.node (nat_lit 78) (BVec.node (nat_lit 76) (BVec.node (nat_lit 75) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 0) (nat_lit 2) (nat_lit 4) (nat_lit 1))) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 0) (nat_lit 4) (nat_lit 1) (nat_lit 2)))) (BVec.node (nat_lit 77) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 0) (nat_lit 4) (nat_lit 2) (nat_lit 1))) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 1) (nat_lit 0) (nat_lit 2) (nat_lit 4))))) (BVec.node (nat_lit 80) (BVec.node (nat_lit 79) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 1) (nat_lit 0) (nat_lit 4) (nat_lit 2))) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 1) (nat_lit 2) (nat_lit 0) (nat_lit 4)))) (BVec.node (nat_lit 81) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 1) (nat_lit 2) (nat_lit 4) (nat_lit 0))) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 1) (nat_lit 4) (nat_lit 0) (nat_lit 2)))))) (BVec.node (nat_lit 86) (BVec.node (nat_lit 84) (BVec.node (nat_lit 83) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 1) (nat_lit 4) (nat_lit 2) (nat_lit 0))) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 2) (nat_lit 0) (nat_lit 1) (nat_lit 4)))) (BVec.node (nat_lit 85) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 2) (nat_lit 0) (nat_lit 4) (nat_lit 1))) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 2) (nat_lit 1) (nat_lit 0) (nat_lit 4))))) (BVec.node (nat_lit 88) (BVec.node (nat_lit 87) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 2) (nat_lit 1) (nat_lit 4) (nat_lit 0))) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 2) (nat_lit 4) (nat_lit 0) (nat_lit 1)))) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 2) (nat_lit 4) (nat_lit 1) (nat_lit 0))))))) (BVec.node (nat_lit 104) (BVec.node (nat_lit 97) (BVec.node (nat_lit 93) (BVec.node (nat_lit 91) (BVec.node (nat_lit 90) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 4) (nat_lit 0) (nat_lit 1) (nat_lit 2))) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 4) (nat_lit 0) (nat_lit 2) (nat_lit 1)))) (BVec.node (nat_lit 92) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 4) (nat_lit 1) (nat_lit 0) (nat_lit 2))) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 4) (nat_lit 1) (nat_lit 2) (nat_lit 0))))) (BVec.node (nat_lit 95) (BVec.node (nat_lit 94) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 4) (nat_lit 2) (nat_lit 0) (nat_lit 1))) (BVec.leaf (Perm5.mk (nat_lit 3) (nat_lit 4) (nat_lit 2) (nat_lit 1) (nat_lit 0)))) (BVec.node (nat_lit 96) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 0) (nat_lit 1) (nat_lit 2) (nat_lit 3))) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 0) (nat_lit 1) (nat_lit 3) (nat_lit 2)))))) (BVec.node (nat_lit 101) (BVec.node (nat_lit 99) (BVec.node (nat_lit 98) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 0) (nat_lit 2) (nat_lit 1) (nat_lit 3))) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 0) (nat_lit 2) (nat_lit 3) (nat_lit 1)))) (BVec.node (nat_lit 100) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 0) (nat_lit 3) (nat_lit 1) (nat_lit 2))) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 0) (nat_lit 3) (nat_lit 2) (nat_lit 1))))) (BVec.node (nat_lit 103) (BVec.node (nat_lit 102) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 1) (nat_lit 0) (nat_lit 2) (nat_lit 3))) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 1) (nat_lit 0) (nat_lit 3) (nat_lit 2)))) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 1) (nat_lit 2) (nat_lit 0) (nat_lit 3)))))) (BVec.node (nat_lit 112) (BVec.node (nat_lit 108) (BVec.node (nat_lit 106) (BVec.node (nat_lit 105) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 1) (nat_lit 2) (nat_lit 3) (nat_lit 0))) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 1) (nat_lit 3) (nat_lit 0) (nat_lit 2)))) (BVec.node (nat_lit 107) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 1) (nat_lit 3) (nat_lit 2) (nat_lit 0))) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 2) (nat_lit 0) (nat_lit 1) (nat_lit 3))))) (BVec.node (nat_lit 110) (BVec.node (nat_lit 109) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 2) (nat_lit 0) (nat_lit 3) (nat_lit 1))) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 2) (nat_lit 1) (nat_lit 0) (nat_lit 3)))) (BVec.node (nat_lit 111) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 2) (nat_lit 1) (nat_lit 3) (nat_lit 0))) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 2) (nat_lit 3) (nat_lit 0) (nat_lit 1)))))) (BVec.node (nat_lit 116) (BVec.node (nat_lit 114) (BVec.node (nat_lit 113) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 2) (nat_lit 3) (nat_lit 1) (nat_lit 0))) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 3) (nat_lit 0) (nat_lit 1) (nat_lit 2)))) (BVec.node (nat_lit 115) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 3) (nat_lit 0) (nat_lit 2) (nat_lit 1))) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 3) (nat_lit 1) (nat_lit 0) (nat_lit 2))))) (BVec.node (nat_lit 118) (BVec.node (nat_lit 117) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 3) (nat_lit 1) (nat_lit 2) (nat_lit 0))) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 3) (nat_lit 2) (nat_lit 0) (nat_lit 1)))) (BVec.leaf (Perm5.mk (nat_lit 4) (nat_lit 3) (nat_lit 2) (nat_lit 1) (nat_lit 0)))))))))
def permH24BV : BVec Perm7 := (BVec.node (nat_lit 11) (BVec.node (nat_lit 5) (BVec.node (nat_lit 2) (BVec.node (nat_lit 1) (BVec.node (nat_lit 0) (BVec.leaf (Perm7.mk (nat_lit 0) (nat_lit 1) (nat_lit 2) (nat_lit 3) (nat_lit 4) (nat_lit 5) (nat_lit 6))) (BVec.leaf (Perm7.mk (nat_lit 0) (nat_lit 1) (nat_lit 2) (nat_lit 6) (nat_lit 4) (nat_lit 5) (nat_lit 3)))) (BVec.leaf (Perm7.mk (nat_lit 0) (nat_lit 1) (nat_lit 3) (nat_lit 2) (nat_lit 4) (nat_lit 5) (nat_lit 6)))) (BVec.node (nat_lit 4) (BVec.node (nat_lit 3) (BVec.leaf (Perm7.mk (nat_lit 0) (nat_lit 1) (nat_lit 3) (nat_lit 6) (nat_lit 4) (nat_lit 5) (nat_lit 2))) (BVec.leaf (Perm7.mk (nat_lit 0) (nat_lit 1) (nat_lit 6) (nat_lit 2) (nat_lit 4) (nat_lit 5) (nat_lit 3)))) (BVec.leaf (Perm7.mk (nat_lit 0) (nat_lit 1) (nat_lit 6) (nat_lit 3) (nat_lit 4) (nat_lit 5) (nat_lit 2))))) (BVec.node (nat_lit 8) (BVec.node (nat_lit 7) (BVec.node (nat_lit 6) (BVec.leaf (Perm7.mk (nat_lit 0) (nat_lit 1) (nat_lit 2) (nat_lit 3) (nat_lit 5) (nat_lit 4) (nat_lit 6))) (BVec.leaf (Perm7.mk (nat_lit 0) (nat_lit 1) (nat_lit 2) (nat_lit 6) (nat_lit 5) (nat_lit 4) (nat_lit 3)))) (BVec.leaf (Perm7.mk (nat_lit 0) (nat_lit 1) (nat_lit 3) (nat_lit 2) (nat_lit 5) (nat_lit 4) (nat_lit 6)))) (BVec.node (nat_lit 10) (BVec.node (nat_lit 9) (BVec.leaf (Perm7.mk (nat_lit 0) (nat_lit 1) (nat_lit 3) (nat_lit 6) (nat_lit 5) (nat_lit 4) (nat_lit 2))) (BVec.leaf (Perm7.mk (nat_lit 0) (nat_lit 1) (nat_lit 6) (nat_lit 2) (nat_lit 5) (nat_lit 4) (nat_lit 3)))) (BVec.leaf (Perm7.mk (nat_lit 0) (nat_lit 1) (nat_lit 6) (nat_lit 3) (nat_lit 5) (nat_lit 4) (nat_lit 2)))))) (BVec.node (nat_lit 17) (BVec.node (nat_lit 14) (BVec.node (nat_lit 13) (BVec.node (nat_lit 12) (BVec.leaf (Perm7.mk (nat_lit 1) (nat_lit 0) (nat_lit 2) (nat_lit 3) (nat_lit 4) (nat_lit 5) (nat_lit 6))) (BVec.leaf (Perm7.mk (nat_lit 1) (nat_lit 0) (nat_lit 2) (nat_lit 6) (nat_lit 4) (nat_lit 5) (nat_lit 3)))) (BVec.leaf (Perm7.mk (nat_lit 1) (nat_lit 0) (nat_lit 3) (nat_lit 2) (nat_lit 4) (nat_lit 5) (nat_lit 6)))) (BVec.node (nat_lit 16) (BVec.node (nat_lit 15) (BVec.leaf (Perm7.mk (nat_lit 1) (nat_lit 0) (nat_lit 3) (nat_lit 6) (nat_lit 4) (nat_lit 5) (nat_lit 2))) (BVec.leaf (Perm7.mk (nat_lit 1) (nat_lit 0) (nat_lit 6) (nat_lit 2) (nat_lit 4) (nat_lit 5) (nat_lit 3)))) (BVec.leaf (Perm7.mk (nat_lit 1) (nat_lit 0) (nat_lit 6) (nat_lit 3) (nat_lit 4) (nat_lit 5) (nat_lit 2))))) (BVec.node (nat_lit 20) (BVec.node (nat_lit 19) (BVec.node (nat_lit 18) (BVec.leaf (Perm7.mk (nat_lit 1) (nat_lit 0) (nat_lit 2) (nat_lit 3) (nat_lit 5) (nat_lit 4) (nat_lit 6))) (BVec.leaf (Perm7.mk (nat_lit 1) (nat_lit 0) (nat_lit 2) (nat_lit 6) (nat_lit 5) (nat_lit 4) (nat_lit 3)))) (BVec.leaf (Perm7.mk (nat_lit 1) (nat_lit 0) (nat_lit 3) (nat_lit 2) (nat_lit 5) (nat_lit 4) (nat_lit 6)))) (BVec.node (nat_lit 22) (BVec.node (nat_lit 21) (BVec.leaf (Perm7.mk (nat_lit 1) (nat_lit 0) (nat_lit 3) (nat_lit 6) (nat_lit 5) (nat_lit 4) (nat_lit 2))) (BVec.leaf (Perm7.mk (nat_lit 1) (nat_lit 0) (nat_lit 6) (nat_lit 2) (nat_lit 5) (nat_lit 4) (nat_lit 3)))) (BVec.leaf (Perm7.mk (nat_lit 1) (nat_lit 0) (nat_lit 6) (nat_lit 3) (nat_lit 5) (nat_lit 4) (nat_lit 2)))))))
def fR1MaskBV : BVec Nat := (BVec.node (nat_lit 31) (BVec.node (nat_lit 15) (BVec.node (nat_lit 7) (BVec.node (nat_lit 3) (BVec.node (nat_lit 1) (BVec.node (nat_lit 0) (BVec.leaf (nat_lit 0)) (BVec.leaf (nat_lit 1))) (BVec.node (nat_lit 2) (BVec.leaf (nat_lit 1)) (BVec.leaf (nat_lit 2)))) (BVec.node (nat_lit 5) (BVec.node (nat_lit 4) (BVec.leaf (nat_lit 1)) (BVec.leaf (nat_lit 2))) (BVec.node (nat_lit 6) (BVec.leaf (nat_lit 2)) (BVec.leaf (nat_lit 3))))) (BVec.node (nat_lit 11) (BVec.node (nat_lit 9) (BVec.node (nat_lit 8) (BVec.leaf (nat_lit 4)) (BVec.leaf (nat_lit 5))) (BVec.node (nat_lit 10) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 0)))) (BVec.node (nat_lit 13) (BVec.node (nat_lit 12) (BVec.leaf (nat_lit 6)) (BVec.leaf (nat_lit 7))) (BVec.node (nat_lit 14) (BVec.leaf (nat_lit 7)) (BVec.leaf (nat_lit 0)))))) (BVec.node (nat_lit 23) (BVec.node (nat_lit 19) (BVec.node (nat_lit 17) (BVec.node (nat_lit 16) (BVec.leaf (nat_lit 4)) (BVec.leaf (nat_lit 5))) (BVec.node (nat_lit 18) (BVec.leaf (nat_lit 6)) (BVec.leaf (nat_lit 7)))) (BVec.node (nat_lit 21) (BVec.node (nat_lit 20) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 0))) (BVec.node (nat_lit 22) (BVec.leaf (nat_lit 7)) (BVec.leaf (nat_lit 0))))) (BVec.node (nat_lit 27) (BVec.node (nat_lit 25) (BVec.node (nat_lit 24) (BVec.leaf (nat_lit 8)) (BVec.leaf (nat_lit 9))) (BVec.node (nat_lit 26) (BVec.leaf (nat_lit 10)) (BVec.leaf (nat_lit 0)))) (BVec.node (nat_lit 29) (BVec.node (nat_lit 28) (BVec.leaf (nat_lit 10)) (BVec.leaf (nat_lit 0))) (BVec.node (nat_lit 30) (BVec.leaf (nat_lit 11)) (BVec.leaf (nat_lit 0))))))) (BVec.node (nat_lit 47) (BVec.node (nat_lit 39) (BVec.node (nat_lit 35) (BVec.node (nat_lit 33) (BVec.node (nat_lit 32) (BVec.leaf (nat_lit 4)) (BVec.leaf (nat_lit 6))) (BVec.node (nat_lit 34) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 7)))) (BVec.node (nat_lit 37) (BVec.node (nat_lit 36) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 7))) (BVec.leaf (nat_lit 0)))) (BVec.node (nat_lit 43) (BVec.node (nat_lit 41) (BVec.node (nat_lit 40) (BVec.leaf (nat_lit 8)) (BVec.leaf (nat_lit 10))) (BVec.node (nat_lit 42) (BVec.leaf (nat_lit 9)) (BVec.leaf (nat_lit 0)))) (BVec.node (nat_lit 45) (BVec.node (nat_lit 44) (BVec.leaf (nat_lit 10)) (BVec.leaf (nat_lit 11))) (BVec.leaf (nat_lit 0))))) (BVec.node (nat_lit 55) (BVec.node (nat_lit 51) (BVec.node (nat_lit 49) (BVec.node (nat_lit 48) (BVec.leaf (nat_lit 8)) (BVec.leaf (nat_lit 10))) (BVec.node (nat_lit 50) (BVec.leaf (nat_lit 10)) (BVec.leaf (nat_lit 11)))) (BVec.node (nat_lit 53) (BVec.node (nat_lit 52) (BVec.leaf (nat_lit 9)) (BVec.leaf (nat_lit 0))) (BVec.leaf (nat_lit 0)))) (BVec.leaf (nat_lit 0)))))
def r3PairLoBV : BVec Nat := (BVec.node (nat_lit 35) (BVec.node (nat_lit 17) (BVec.node (nat_lit 8) (BVec.node (nat_lit 4) (BVec.leaf (nat_lit 0)) (BVec.node (nat_lit 6) (BVec.leaf (nat_lit 0)) (BVec.node (nat_lit 7) (BVec.leaf (nat_lit 0)) (BVec.leaf (nat_lit 1))))) (BVec.node (nat_lit 13) (BVec.leaf (nat_lit 1)) (BVec.node (nat_lit 15) (BVec.node (nat_lit 14) (BVec.leaf (nat_lit 1)) (BVec.leaf (nat_lit 2))) (BVec.leaf (nat_lit 2))))) (BVec.node (nat_lit 26) (BVec.node (nat_lit 22) (BVec.node (nat_lit 20) (BVec.leaf (nat_lit 2)) (BVec.leaf (nat_lit 3))) (BVec.node (nat_lit 24) (BVec.leaf (nat_lit 3)) (BVec.node (nat_lit 25) (BVec.leaf (nat_lit 3)) (BVec.leaf (nat_lit 4))))) (BVec.node (nat_lit 31) (BVec.node (nat_lit 29) (BVec.leaf (nat_lit 4)) (BVec.leaf (nat_lit 5))) (BVec.node (nat_lit 33) (BVec.node (nat_lit 32) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 6))) (BVec.node (nat_lit 34) (BVec.leaf (nat_lit 6)) (BVec.leaf (nat_lit 7))))))) (BVec.node (nat_lit 53) (BVec.node (nat_lit 44) (BVec.node (nat_lit 40) (BVec.leaf (nat_lit 0)) (BVec.node (nat_lit 42) (BVec.leaf (nat_lit 0)) (BVec.node (nat_lit 43) (BVec.leaf (nat_lit 0)) (BVec.leaf (nat_lit 1))))) (BVec.node (nat_lit 49) (BVec.leaf (nat_lit 1)) (BVec.node (nat_lit 51) (BVec.node (nat_lit 50) (BVec.leaf (nat_lit 1)) (BVec.leaf (nat_lit 2))) (BVec.leaf (nat_lit 2))))) (BVec.node (nat_lit 62) (BVec.node (nat_lit 58) (BVec.node (nat_lit 56) (BVec.leaf (nat_lit 2)) (BVec.leaf (nat_lit 3))) (BVec.node (nat_lit 60) (BVec.leaf (nat_lit 3)) (BVec.node (nat_lit 61) (BVec.leaf (nat_lit 3)) (BVec.leaf (nat_lit 4))))) (BVec.node (nat_lit 67) (BVec.node (nat_lit 65) (BVec.leaf (nat_lit 4)) (BVec.leaf (nat_lit 5))) (BVec.node (nat_lit 69) (BVec.node (nat_lit 68) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 6))) (BVec.node (nat_lit 70) (BVec.leaf (nat_lit 6)) (BVec.leaf (nat_lit 7))))))))
def r3PairHiBV : BVec Nat := (BVec.node (nat_lit 35) (BVec.node (nat_lit 17) (BVec.node (nat_lit 8) (BVec.node (nat_lit 4) (BVec.node (nat_lit 2) (BVec.node (nat_lit 1) (BVec.node (nat_lit 0) (BVec.leaf (nat_lit 0)) (BVec.leaf (nat_lit 1))) (BVec.leaf (nat_lit 2))) (BVec.node (nat_lit 3) (BVec.leaf (nat_lit 3)) (BVec.leaf (nat_lit 4)))) (BVec.node (nat_lit 6) (BVec.node (nat_lit 5) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 6))) (BVec.node (nat_lit 7) (BVec.leaf (nat_lit 7)) (BVec.leaf (nat_lit 1))))) (BVec.node (nat_lit 13) (BVec.node (nat_lit 11) (BVec.node (nat_lit 10) (BVec.node (nat_lit 9) (BVec.leaf (nat_lit 2)) (BVec.leaf (nat_lit 3))) (BVec.leaf (nat_lit 4))) (BVec.node (nat_lit 12) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 6)))) (BVec.node (nat_lit 15) (BVec.node (nat_lit 14) (BVec.leaf (nat_lit 7)) (BVec.leaf (nat_lit 2))) (BVec.node (nat_lit 16) (BVec.leaf (nat_lit 3)) (BVec.leaf (nat_lit 4)))))) (BVec.node (nat_lit 26) (BVec.node (nat_lit 22) (BVec.node (nat_lit 20) (BVec.node (nat_lit 19) (BVec.node (nat_lit 18) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 6))) (BVec.leaf (nat_lit 7))) (BVec.node (nat_lit 21) (BVec.leaf (nat_lit 3)) (BVec.leaf (nat_lit 4)))) (BVec.node (nat_lit 24) (BVec.node (nat_lit 23) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 6))) (BVec.node (nat_lit 25) (BVec.leaf (nat_lit 7)) (BVec.leaf (nat_lit 4))))) (BVec.node (nat_lit 31) (BVec.node (nat_lit 29) (BVec.node (nat_lit 28) (BVec.node (nat_lit 27) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 6))) (BVec.leaf (nat_lit 7))) (BVec.node (nat_lit 30) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 6)))) (BVec.node (nat_lit 33) (BVec.node (nat_lit 32) (BVec.leaf (nat_lit 7)) (BVec.leaf (nat_lit 6))) (BVec.leaf (nat_lit 7)))))) (BVec.node (nat_lit 53) (BVec.node (nat_lit 44) (BVec.node (nat_lit 40) (BVec.node (nat_lit 38) (BVec.node (nat_lit 37) (BVec.node (nat_lit 36) (BVec.leaf (nat_lit 0)) (BVec.leaf (nat_lit 1))) (BVec.leaf (nat_lit 2))) (BVec.node (nat_lit 39) (BVec.leaf (nat_lit 3)) (BVec.leaf (nat_lit 4)))) (BVec.node (nat_lit 42) (BVec.node (nat_lit 41) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 6))) (BVec.node (nat_lit 43) (BVec.leaf (nat_lit 7)) (BVec.leaf (nat_lit 1))))) (BVec.node (nat_lit 49) (BVec.node (nat_lit 47) (BVec.node (nat_lit 46) (BVec.node (nat_lit 45) (BVec.leaf (nat_lit 2)) (BVec.leaf (nat_lit 3))) (BVec.leaf (nat_lit 4))) (BVec.node (nat_lit 48) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 6)))) (BVec.node (nat_lit 51) (BVec.node (nat_lit 50) (BVec.leaf (nat_lit 7)) (BVec.leaf (nat_lit 2))) (BVec.node (nat_lit 52) (BVec.leaf (nat_lit 3)) (BVec.leaf (nat_lit 4)))))) (BVec.node (nat_lit 62) (BVec.node (nat_lit 58) (BVec.node (nat_lit 56) (BVec.node (nat_lit 55) (BVec.node (nat_lit 54) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 6))) (BVec.leaf (nat_lit 7))) (BVec.node (nat_lit 57) (BVec.leaf (nat_lit 3)) (BVec.leaf (nat_lit 4)))) (BVec.node (nat_lit 60) (BVec.node (nat_lit 59) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 6))) (BVec.node (nat_lit 61) (BVec.leaf (nat_lit 7)) (BVec.leaf (nat_lit 4))))) (BVec.node (nat_lit 67) (BVec.node (nat_lit 65) (BVec.node (nat_lit 64) (BVec.node (nat_lit 63) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 6))) (BVec.leaf (nat_lit 7))) (BVec.node (nat_lit 66) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 6)))) (BVec.node (nat_lit 69) (BVec.node (nat_lit 68) (BVec.leaf (nat_lit 7)) (BVec.leaf (nat_lit 6))) (BVec.leaf (nat_lit 7)))))))
def edSwBV : BVec Nat := (BVec.node (nat_lit 4) (BVec.node (nat_lit 2) (BVec.node (nat_lit 1) (BVec.node (nat_lit 0) (BVec.leaf (nat_lit 0)) (BVec.leaf (nat_lit 2))) (BVec.leaf (nat_lit 1))) (BVec.node (nat_lit 3) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 4)))) (BVec.node (nat_lit 7) (BVec.node (nat_lit 6) (BVec.node (nat_lit 5) (BVec.leaf (nat_lit 3)) (BVec.leaf (nat_lit 9))) (BVec.leaf (nat_lit 8))) (BVec.node (nat_lit 8) (BVec.leaf (nat_lit 7)) (BVec.leaf (nat_lit 6)))))
def neSwBV : BVec Nat := (BVec.node (nat_lit 9) (BVec.node (nat_lit 4) (BVec.node (nat_lit 2) (BVec.node (nat_lit 1) (BVec.node (nat_lit 0) (BVec.leaf (nat_lit 10)) (BVec.leaf (nat_lit 4))) (BVec.leaf (nat_lit 11))) (BVec.node (nat_lit 3) (BVec.leaf (nat_lit 12)) (BVec.leaf (nat_lit 1)))) (BVec.node (nat_lit 7) (BVec.node (nat_lit 6) (BVec.node (nat_lit 5) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 6))) (BVec.leaf (nat_lit 13))) (BVec.node (nat_lit 8) (BVec.leaf (nat_lit 14)) (BVec.leaf (nat_lit 15))))) (BVec.node (nat_lit 14) (BVec.node (nat_lit 12) (BVec.node (nat_lit 11) (BVec.node (nat_lit 10) (BVec.leaf (nat_lit 0)) (BVec.leaf (nat_lit 2))) (BVec.leaf (nat_lit 3))) (BVec.node (nat_lit 13) (BVec.leaf (nat_lit 7)) (BVec.leaf (nat_lit 8)))) (BVec.node (nat_lit 17) (BVec.node (nat_lit 16) (BVec.node (nat_lit 15) (BVec.leaf (nat_lit 9)) (BVec.leaf (nat_lit 16))) (BVec.leaf (nat_lit 17))) (BVec.node (nat_lit 18) (BVec.leaf (nat_lit 18)) (BVec.leaf (nat_lit 19))))))
def neTripABV : BVec Nat := (BVec.node (nat_lit 9) (BVec.leaf (nat_lit 0)) (BVec.node (nat_lit 14) (BVec.leaf (nat_lit 1)) (BVec.node (nat_lit 17) (BVec.node (nat_lit 16) (BVec.node (nat_lit 15) (BVec.leaf (nat_lit 1)) (BVec.leaf (nat_lit 2))) (BVec.leaf (nat_lit 2))) (BVec.node (nat_lit 18) (BVec.leaf (nat_lit 2)) (BVec.leaf (nat_lit 3))))))
def neTripBBV : BVec Nat := (BVec.node (nat_lit 9) (BVec.node (nat_lit 4) (BVec.node (nat_lit 2) (BVec.leaf (nat_lit 0)) (BVec.node (nat_lit 3) (BVec.leaf (nat_lit 0)) (BVec.leaf (nat_lit 1)))) (BVec.node (nat_lit 7) (BVec.node (nat_lit 6) (BVec.leaf (nat_lit 1)) (BVec.leaf (nat_lit 2))) (BVec.node (nat_lit 8) (BVec.leaf (nat_lit 2)) (BVec.leaf (nat_lit 3))))) (BVec.node (nat_lit 14) (BVec.node (nat_lit 12) (BVec.leaf (nat_lit 1)) (BVec.leaf (nat_lit 2))) (BVec.node (nat_lit 17) (BVec.node (nat_lit 16) (BVec.node (nat_lit 15) (BVec.leaf (nat_lit 3)) (BVec.leaf (nat_lit 2))) (BVec.leaf (nat_lit 2))) (BVec.leaf (nat_lit 3)))))
def neTripCBV : BVec Nat := (BVec.node (nat_lit 9) (BVec.node (nat_lit 4) (BVec.node (nat_lit 2) (BVec.node (nat_lit 1) (BVec.node (nat_lit 0) (BVec.leaf (nat_lit 0)) (BVec.leaf (nat_lit 1))) (BVec.leaf (nat_lit 2))) (BVec.node (nat_lit 3) (BVec.leaf (nat_lit 3)) (BVec.leaf (nat_lit 1)))) (BVec.node (nat_lit 7) (BVec.node (nat_lit 6) (BVec.node (nat_lit 5) (BVec.leaf (nat_lit 2)) (BVec.leaf (nat_lit 3))) (BVec.leaf (nat_lit 2))) (BVec.leaf (nat_lit 3)))) (BVec.node (nat_lit 14) (BVec.node (nat_lit 12) (BVec.node (nat_lit 11) (BVec.node (nat_lit 10) (BVec.leaf (nat_lit 1)) (BVec.leaf (nat_lit 2))) (BVec.leaf (nat_lit 3))) (BVec.node (nat_lit 13) (BVec.leaf (nat_lit 2)) (BVec.leaf (nat_lit 3)))) (BVec.node (nat_lit 17) (BVec.node (nat_lit 16) (BVec.node (nat_lit 15) (BVec.leaf (nat_lit 3)) (BVec.leaf (nat_lit 2))) (BVec.leaf (nat_lit 3))) (BVec.leaf (nat_lit 3)))))
def trip4Of64BV : BVec Nat := (BVec.node (nat_lit 31) (BVec.node (nat_lit 15) (BVec.node (nat_lit 7) (BVec.node (nat_lit 3) (BVec.node (nat_lit 1) (BVec.node (nat_lit 0) (BVec.leaf (nat_lit 0)) (BVec.leaf (nat_lit 1))) (BVec.node (nat_lit 2) (BVec.leaf (nat_lit 2)) (BVec.leaf (nat_lit 3)))) (BVec.node (nat_lit 5) (BVec.node (nat_lit 4) (BVec.leaf (nat_lit 1)) (BVec.leaf (nat_lit 4))) (BVec.node (nat_lit 6) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 6))))) (BVec.node (nat_lit 11) (BVec.node (nat_lit 9) (BVec.node (nat_lit 8) (BVec.leaf (nat_lit 2)) (BVec.leaf (nat_lit 5))) (BVec.node (nat_lit 10) (BVec.leaf (nat_lit 7)) (BVec.leaf (nat_lit 8)))) (BVec.node (nat_lit 13) (BVec.node (nat_lit 12) (BVec.leaf (nat_lit 3)) (BVec.leaf (nat_lit 6))) (BVec.node (nat_lit 14) (BVec.leaf (nat_lit 8)) (BVec.leaf (nat_lit 9)))))) (BVec.node (nat_lit 23) (BVec.node (nat_lit 19) (BVec.node (nat_lit 17) (BVec.node (nat_lit 16) (BVec.leaf (nat_lit 1)) (BVec.leaf (nat_lit 4))) (BVec.node (nat_lit 18) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 6)))) (BVec.node (nat_lit 21) (BVec.node (nat_lit 20) (BVec.leaf (nat_lit 4)) (BVec.leaf (nat_lit 10))) (BVec.node (nat_lit 22) (BVec.leaf (nat_lit 11)) (BVec.leaf (nat_lit 12))))) (BVec.node (nat_lit 27) (BVec.node (nat_lit 25) (BVec.node (nat_lit 24) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 11))) (BVec.node (nat_lit 26) (BVec.leaf (nat_lit 13)) (BVec.leaf (nat_lit 14)))) (BVec.node (nat_lit 29) (BVec.node (nat_lit 28) (BVec.leaf (nat_lit 6)) (BVec.leaf (nat_lit 12))) (BVec.node (nat_lit 30) (BVec.leaf (nat_lit 14)) (BVec.leaf (nat_lit 15))))))) (BVec.node (nat_lit 47) (BVec.node (nat_lit 39) (BVec.node (nat_lit 35) (BVec.node (nat_lit 33) (BVec.node (nat_lit 32) (BVec.leaf (nat_lit 2)) (BVec.leaf (nat_lit 5))) (BVec.node (nat_lit 34) (BVec.leaf (nat_lit 7)) (BVec.leaf (nat_lit 8)))) (BVec.node (nat_lit 37) (BVec.node (nat_lit 36) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 11))) (BVec.node (nat_lit 38) (BVec.leaf (nat_lit 13)) (BVec.leaf (nat_lit 14))))) (BVec.node (nat_lit 43) (BVec.node (nat_lit 41) (BVec.node (nat_lit 40) (BVec.leaf (nat_lit 7)) (BVec.leaf (nat_lit 13))) (BVec.node (nat_lit 42) (BVec.leaf (nat_lit 16)) (BVec.leaf (nat_lit 17)))) (BVec.node (nat_lit 45) (BVec.node (nat_lit 44) (BVec.leaf (nat_lit 8)) (BVec.leaf (nat_lit 14))) (BVec.node (nat_lit 46) (BVec.leaf (nat_lit 17)) (BVec.leaf (nat_lit 18)))))) (BVec.node (nat_lit 55) (BVec.node (nat_lit 51) (BVec.node (nat_lit 49) (BVec.node (nat_lit 48) (BVec.leaf (nat_lit 3)) (BVec.leaf (nat_lit 6))) (BVec.node (nat_lit 50) (BVec.leaf (nat_lit 8)) (BVec.leaf (nat_lit 9)))) (BVec.node (nat_lit 53) (BVec.node (nat_lit 52) (BVec.leaf (nat_lit 6)) (BVec.leaf (nat_lit 12))) (BVec.node (nat_lit 54) (BVec.leaf (nat_lit 14)) (BVec.leaf (nat_lit 15))))) (BVec.node (nat_lit 59) (BVec.node (nat_lit 57) (BVec.node (nat_lit 56) (BVec.leaf (nat_lit 8)) (BVec.leaf (nat_lit 14))) (BVec.node (nat_lit 58) (BVec.leaf (nat_lit 17)) (BVec.leaf (nat_lit 18)))) (BVec.node (nat_lit 61) (BVec.node (nat_lit 60) (BVec.leaf (nat_lit 9)) (BVec.leaf (nat_lit 15))) (BVec.node (nat_lit 62) (BVec.leaf (nat_lit 18)) (BVec.leaf (nat_lit 19))))))))
def pair4Of16BV : BVec Nat := (BVec.node (nat_lit 7) (BVec.node (nat_lit 3) (BVec.node (nat_lit 1) (BVec.node (nat_lit 0) (BVec.leaf (nat_lit 0)) (BVec.leaf (nat_lit 1))) (BVec.node (nat_lit 2) (BVec.leaf (nat_lit 2)) (BVec.leaf (nat_lit 3)))) (BVec.node (nat_lit 5) (BVec.node (nat_lit 4) (BVec.leaf (nat_lit 1)) (BVec.leaf (nat_lit 4))) (BVec.node (nat_lit 6) (BVec.leaf (nat_lit 5)) (BVec.leaf (nat_lit 6))))) (BVec.node (nat_lit 11) (BVec.node (nat_lit 9) (BVec.node (nat_lit 8) (BVec.leaf (nat_lit 2)) (BVec.leaf (nat_lit 5))) (BVec.node (nat_lit 10) (BVec.leaf (nat_lit 7)) (BVec.leaf (nat_lit 8)))) (BVec.node (nat_lit 13) (BVec.node (nat_lit 12) (BVec.leaf (nat_lit 3)) (BVec.leaf (nat_lit 6))) (BVec.node (nat_lit 14) (BVec.leaf (nat_lit 8)) (BVec.leaf (nat_lit 9))))))
def canonG7BV : BVec Graph7 := (BVec.node (nat_lit 53) (BVec.node (nat_lit 26) (BVec.node (nat_lit 13) (BVec.node (nat_lit 6) (BVec.node (nat_lit 3) (BVec.node (nat_lit 1) (BVec.node (nat_lit 0) (BVec.leaf (Graph7.mk false false false false false false false false false false false false false false false false false false false false false)) (BVec.leaf (Graph7.mk true false false false false false false false false false false false false false false false false false false false false))) (BVec.node (nat_lit 2) (BVec.leaf (Graph7.mk true true false false false false false false false false false false false false false false false false false false false)) (BVec.leaf (Graph7.mk true true true false false false false false false false false false false false false false false false false false false)))) (BVec.node (nat_lit 5) (BVec.node (nat_lit 4) (BVec.leaf (Graph7.mk true true true true false false false false false false false false false false false false false false false false false)) (BVec.leaf (Graph7.mk true true true true true false false false false false false false false false false false false false false false false))) (BVec.leaf (Graph7.mk false false true false false false true false false false false false false false false false false false false false false)))) (BVec.node (nat_lit 10) (BVec.node (nat_lit 8) (BVec.node (nat_lit 7) (BVec.leaf (Graph7.mk true false true false false false true false false false false false false false false false false false false false false)) (BVec.leaf (Graph7.mk false false true true false false true false false false false false false false false false false false false false false))) (BVec.node (nat_lit 9) (BVec.leaf (Graph7.mk true false true true false false true false false false false false false false false false false false false false false)) (BVec.leaf (Graph7.mk false false true true true false true false false false false false false false false false false false false false false)))) (BVec.node (nat_lit 12) (BVec.node (nat_lit 11) (BVec.leaf (Graph7.mk true false true true true false true false false false false false false false false false false false false false false)) (BVec.leaf (Graph7.mk false true true false false false true true false false false false false false false false false false false false false))) (BVec.leaf (Graph7.mk false true false true false false true true false false false false false false false false false false false false false))))) (BVec.node (nat_lit 20) (BVec.node (nat_lit 17) (BVec.node (nat_lit 15) (BVec.node (nat_lit 14) (BVec.leaf (Graph7.mk false true true true false false true true false false false false false false false false false false false false false)) (BVec.leaf (Graph7.mk false false false true true false true true false false false false false false false false false false false false false))) (BVec.node (nat_lit 16) (BVec.leaf (Graph7.mk true false false true true false true true false false false false false false false false false false false false false)) (BVec.leaf (Graph7.mk false true false true true false true true false false false false false false false false false false false false false)))) (BVec.node (nat_lit 19) (BVec.node (nat_lit 18) (BVec.leaf (Graph7.mk false true true true true false true true false false false false false false false false false false false false false)) (BVec.leaf (Graph7.mk false true true true false false true true true false false false false false false false false false false false false))) (BVec.leaf (Graph7.mk false true true false true false true true true false false false false false false false false false false false false)))) (BVec.node (nat_lit 23) (BVec.node (nat_lit 22) (BVec.node (nat_lit 21) (BVec.leaf (Graph7.mk false true true true true false true true true false false false false false false false false false false false false)) (BVec.leaf (Graph7.mk false true true true true false true true true true false false false false false false false false false false false))) (BVec.leaf (Graph7.mk false false false false true false false false true false false true false false false false false false false false false))) (BVec.node (nat_lit 25) (BVec.node (nat_lit 24) (BVec.leaf (Graph7.mk true false false false true false false false true false false true false false false false false false false false false)) (BVec.leaf (Graph7.mk true true false false true false false false true false false true false false false false false false false false false))) (BVec.leaf (Graph7.mk false false true true false false true false true false false true false false false false false false false false false)))))) (BVec.node (nat_lit 40) (BVec.node (nat_lit 33) (BVec.node (nat_lit 30) (BVec.node (nat_lit 28) (BVec.node (nat_lit 27) (BVec.leaf (Graph7.mk false false true false true false true false true false false true false false false false false false false false false)) (BVec.leaf (Graph7.mk true false true false true false true false true false false true false false false false false false false false false))) (BVec.node (nat_lit 29) (BVec.leaf (Graph7.mk false false true true true false true false true false false true false false false false false false false false false)) (BVec.leaf (Graph7.mk false false false true true false false false true true false true false false false false false false false false false)))) (BVec.node (nat_lit 32) (BVec.node (nat_lit 31) (BVec.leaf (Graph7.mk false true false true true false false false true true false true false false false false false false false false false)) (BVec.leaf (Graph7.mk false true false true true false true false true true false true false false false false false false false false false))) (BVec.leaf (Graph7.mk false false true true true false true false true true false true false false false false false false false false false)))) (BVec.node (nat_lit 37) (BVec.node (nat_lit 35) (BVec.node (nat_lit 34) (BVec.leaf (Graph7.mk false false false true true false false true false true false true true false false false false false false false false)) (BVec.leaf (Graph7.mk false false true true true false false true false true false true true false false false false false false false false))) (BVec.node (nat_lit 36) (BVec.leaf (Graph7.mk false false true true true false false true true true false true true false false false false false false false false)) (BVec.leaf (Graph7.mk false false true true true false false true true true false true true true false false false false false false false)))) (BVec.node (nat_lit 39) (BVec.node (nat_lit 38) (BVec.leaf (Graph7.mk true true true true true true false false false false false false false false false false false false false false false)) (BVec.leaf (Graph7.mk false false true true true true true false false false false false false false false false false false false false false))) (BVec.leaf (Graph7.mk true false true true true true true false false false false false false false false false false false false false false))))) (BVec.node (nat_lit 47) (BVec.node (nat_lit 44) (BVec.node (nat_lit 42) (BVec.node (nat_lit 41) (BVec.leaf (Graph7.mk false false false true true true true true false false false false false false false false false false false false false)) (BVec.leaf (Graph7.mk true false false true true true true true false false false false false false false false false false false false false))) (BVec.node (nat_lit 43) (BVec.leaf (Graph7.mk false true false true true true true true false false false false false false false false false false false false false)) (BVec.leaf (Graph7.mk false true true true true true true true false false false false false false false false false false false false false)))) (BVec.node (nat_lit 46) (BVec.node (nat_lit 45) (BVec.leaf (Graph7.mk false true false false true true true true true false false false false false false false false false false false false)) (BVec.leaf (Graph7.mk false true true false true true true true true false false false false false false false false false false false false))) (BVec.leaf (Graph7.mk false true true true true true true true true false false false false false false false false false false false false)))) (BVec.node (nat_lit 50) (BVec.node (nat_lit 49) (BVec.node (nat_lit 48) (BVec.leaf (Graph7.mk false true true true false true true true true true false false false false false false false false false false false)) (BVec.leaf (Graph7.mk false true true true true true true true true true false false false false false false false false false false false))) (BVec.leaf (Graph7.mk false false false false true true false false true false false true false false false false false false false false false))) (BVec.node (nat_lit 52) (BVec.node (nat_lit 51) (BVec.leaf (Graph7.mk true false false false true true false false true false false true false false false false false false false false false)) (BVec.leaf (Graph7.mk true true false false true true false false true false false true false false false false false false false false false))) (BVec.leaf (Graph7.mk false false false false true true true false true false false true false false false false false false false false false))))))) (BVec.node (nat_lit 80) (BVec.node (nat_lit 67) (BVec.node (nat_lit 60) (BVec.node (nat_lit 57) (BVec.node (nat_lit 55) (BVec.node (nat_lit 54) (BVec.leaf (Graph7.mk true false false false true true true false true false false true false false false false false false false false false)) (BVec.leaf (Graph7.mk false false true false true true true false true false false true false false false false false false false false false))) (BVec.node (nat_lit 56) (BVec.leaf (Graph7.mk true false true false true true true false true false false true false false false false false false false false false)) (BVec.leaf (Graph7.mk false false true true true true true false true false false true false false false false false false false false false)))) (BVec.node (nat_lit 59) (BVec.node (nat_lit 58) (BVec.leaf (Graph7.mk false false false true false true false false true true false true false false false false false false false false false)) (BVec.leaf (Graph7.mk false true false true false true false false true true false true false false false false false false false false false))) (BVec.leaf (Graph7.mk false false false true true true false false true true false true false false false false false false false false false)))) (BVec.node (nat_lit 64) (BVec.node (nat_lit 62) (BVec.node (nat_lit 61) (BVec.leaf (Graph7.mk false true false true true true false false true true false true false false false false false false false false false)) (BVec.leaf (Graph7.mk false true false true false true true false true true false true false false false false false false false false false))) (BVec.node (nat_lit 63) (BVec.leaf (Graph7.mk false false true true false true true false true true false true false false false false false false false false false)) (BVec.leaf (Graph7.mk false false false true true true true false true true false true false false false false false false false false false)))) (BVec.node (nat_lit 66) (BVec.node (nat_lit 65) (BVec.leaf (Graph7.mk false true false true true true true false true true false true false false false false false false false false false)) (BVec.leaf (Graph7.mk false false true true true true true false true true false true false false false false false false false false false))) (BVec.leaf (Graph7.mk false false false false true true false true true false false true true false false false false false false false false))))) (BVec.node (nat_lit 74) (BVec.node (nat_lit 71) (BVec.node (nat_lit 69) (BVec.node (nat_lit 68) (BVec.leaf (Graph7.mk true false false false true true false true true false false true true false false false false false false false false)) (BVec.leaf (Graph7.mk true true false false true true false true true false false true true false false false false false false false false))) (BVec.node (nat_lit 70) (BVec.leaf (Graph7.mk false false true false false true false true false true false true true false false false false false false false false)) (BVec.leaf (Graph7.mk false false false true false true false true false true false true true false false false false false false false false)))) (BVec.node (nat_lit 73) (BVec.node (nat_lit 72) (BVec.leaf (Graph7.mk true false false true false true false true false true false true true false false false false false false false false)) (BVec.leaf (Graph7.mk false false true true false true false true false true false true true false false false false false false false false))) (BVec.leaf (Graph7.mk false false false true true true false true false true false true true false false false false false false false false)))) (BVec.node (nat_lit 77) (BVec.node (nat_lit 76) (BVec.node (nat_lit 75) (BVec.leaf (Graph7.mk false false true true true true false true false true false true true false false false false false false false false)) (BVec.leaf (Graph7.mk false false true true false true false true true true false true true false false false false false false false false))) (BVec.leaf (Graph7.mk false false false false true true false true true true false true true false false false false false false false false))) (BVec.node (nat_lit 79) (BVec.node (nat_lit 78) (BVec.leaf (Graph7.mk false true false false true true false true true true false true true false false false false false false false false)) (BVec.leaf (Graph7.mk false false true false true true false true true true false true true false false false false false false false false))) (BVec.leaf (Graph7.mk false false true true true true false true true true false true true false false false false false false false false)))))) (BVec.node (nat_lit 93) (BVec.node (nat_lit 87) (BVec.node (nat_lit 84) (BVec.node (nat_lit 82) (BVec.node (nat_lit 81) (BVec.leaf (Graph7.mk false false false false false true false true true true false true true true false false false false false false false)) (BVec.leaf (Graph7.mk true false false false false true false true true true false true true true false false false false false false false))) (BVec.node (nat_lit 83) (BVec.leaf (Graph7.mk true true false false false true false true true true false true true true false false false false false false false)) (BVec.leaf (Graph7.mk false false true false false true false true true true false true true true false false false false false false false)))) (BVec.node (nat_lit 86) (BVec.node (nat_lit 85) (BVec.leaf (Graph7.mk false false true true false true false true true true false true true true false false false false false false false)) (BVec.leaf (Graph7.mk false false true true true true false true true true false true true true false false false false false false false))) (BVec.leaf (Graph7.mk false false false false false true false false true true false true false true false true false false false false false)))) (BVec.node (nat_lit 90) (BVec.node (nat_lit 89) (BVec.node (nat_lit 88) (BVec.leaf (Graph7.mk true false false false false true false false true true false true false true false true false false false false false)) (BVec.leaf (Graph7.mk true true false false false true false false true true false true false true false true false false false false false))) (BVec.leaf (Graph7.mk false true true true true true true true true true true false false false false false false false false false false))) (BVec.node (nat_lit 92) (BVec.node (nat_lit 91) (BVec.leaf (Graph7.mk false false true true true true true false true true true true false false false false false false false false false)) (BVec.leaf (Graph7.mk false false true true true true false false false true true true true false false false false false false false false))) (BVec.leaf (Graph7.mk false false true true true true true false false true true true true false false false false false false false false))))) (BVec.node (nat_lit 100) (BVec.node (nat_lit 97) (BVec.node (nat_lit 95) (BVec.node (nat_lit 94) (BVec.leaf (Graph7.mk false false false true true true false true false true true true true false false false false false false false false)) (BVec.leaf (Graph7.mk false false true true true true false true false true true true true false false false false false false false false))) (BVec.node (nat_lit 96) (BVec.leaf (Graph7.mk false false true true true true false true true true true true true false false false false false false false false)) (BVec.leaf (Graph7.mk false false true false true true false true true false true true true true false false false false false false false)))) (BVec.node (nat_lit 99) (BVec.node (nat_lit 98) (BVec.leaf (Graph7.mk false false true true true true false true true false true true true true false false false false false false false)) (BVec.leaf (Graph7.mk false false true true true true false true true true true true true true false false false false false false false))) (BVec.leaf (Graph7.mk false false false true true true true true false false true false false true false true false false false false false)))) (BVec.node (nat_lit 103) (BVec.node (nat_lit 102) (BVec.node (nat_lit 101) (BVec.leaf (Graph7.mk false false false false true true false false true false true true false true false true false false false false false)) (BVec.leaf (Graph7.mk false false true false true true false false true false true true false true false true false false false false false))) (BVec.leaf (Graph7.mk false false true false true true true false true false true true false true false true false false false false false))) (BVec.node (nat_lit 105) (BVec.node (nat_lit 104) (BVec.leaf (Graph7.mk false false false true true true false false true true true true false true false true false false false false false)) (BVec.leaf (Graph7.mk false false false true true true true true false false true false true true false true true false false false false))) (BVec.leaf (Graph7.mk false false true true true true false true true true true true true true true false false false false false false))))))))

/-! ### 3. Range Splitting Combinator (`allRange`) & Strict Arithmetic -/

def allRange (P : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | lo, len + 1 => P lo && allRange P (lo + 1) len

theorem allRange_append (P : Nat → Bool) (lo a b : Nat)
    (h1 : allRange P lo a = true) (h2 : allRange P (lo + a) b = true) :
    allRange P lo (a + b) = true := by
  induction a generalizing lo with
  | zero => rw [Nat.zero_add]; rw [Nat.add_zero] at h2; exact h2
  | succ a ih =>
    rw [Nat.succ_add]
    dsimp only [allRange] at h1 ⊢
    rw [Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih (lo + 1) h1.2 ?_⟩
    rw [show lo + 1 + a = lo + (a + 1) by omega]; exact h2

theorem allRange_get (P : Nat → Bool) :
    ∀ (len lo i : Nat), allRange P lo len = true → lo ≤ i → i < lo + len → P i = true
  | 0, lo, i, _, hlo, hhi => by omega
  | len + 1, lo, i, h, hlo, hhi => by
    dsimp only [allRange] at h
    rw [Bool.and_eq_true] at h
    by_cases heq : i = lo
    · subst heq; exact h.1
    · exact allRange_get P len (lo + 1) i h.2 (by omega) (by omega)

theorem list_range_all_of_allRange (P : Nat → Bool) (n : Nat)
    (h : allRange P 0 n = true) : (List.range n).all P = true := by
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  exact allRange_get P n 0 i h (Nat.zero_le _) (by omega)

def strictNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

def strictBool {α : Type} (b : Bool) (k : Bool → α) : α :=
  match b with
  | false => k false
  | true => k true

def strictPN {α : Type} (a : PN) (k : PN → α) : α :=
  match a.pos, a.neg with
  | 0, 0 => k PN.zero
  | 0, bn + 1 => k ⟨0, Nat.succ bn⟩
  | ap + 1, 0 => k ⟨Nat.succ ap, 0⟩
  | ap + 1, bn + 1 => k ⟨Nat.succ ap, Nat.succ bn⟩

def fastMulPN (a b : PN) : PN :=
  match a.pos, a.neg with
  | 0, 0 => PN.zero
  | ap + 1, 0 =>
    match b.pos, b.neg with
    | 0, 0 => PN.zero
    | bp + 1, 0 => ⟨Nat.succ ap * Nat.succ bp, 0⟩
    | 0, bn + 1 => ⟨0, Nat.succ ap * Nat.succ bn⟩
    | bp + 1, bn + 1 => ⟨Nat.succ ap * Nat.succ bp, Nat.succ ap * Nat.succ bn⟩
  | 0, an + 1 =>
    match b.pos, b.neg with
    | 0, 0 => PN.zero
    | bp + 1, 0 => ⟨0, Nat.succ an * Nat.succ bp⟩
    | 0, bn + 1 => ⟨Nat.succ an * Nat.succ bn, 0⟩
    | bp + 1, bn + 1 => ⟨Nat.succ an * Nat.succ bn, Nat.succ an * Nat.succ bp⟩
  | ap + 1, an + 1 =>
    match b.pos, b.neg with
    | 0, 0 => PN.zero
    | bp, bn => ⟨Nat.succ ap * bp + Nat.succ an * bn, Nat.succ ap * bn + Nat.succ an * bp⟩

def sMulPN (a b : PN) : SBox PN := boxPN (fastMulPN a b)

def fastEqbPN (a b : PN) : Bool :=
  strictPN a fun sa => strictPN b fun sb => sa.eqb sb

def sEqbPN (a b : PN) : Bool :=
  match boxPN a, boxPN b with
  | .mk sa, .mk sb => sa.eqb sb
  | _, _ => false

def sLebPN (a b : PN) : Bool :=
  match boxPN a, boxPN b with
  | .mk sa, .mk sb => sa.leb sb
  | _, _ => false

def fastPnSumList : List PN → PN
  | [] => PN.zero
  | x :: xs => strictPN x fun sx => strictPN (fastPnSumList xs) fun sxs => PN.add sx sxs

def boxPnSum : List PN → SBox PN
  | [] => .mk PN.zero
  | x :: xs =>
    match boxPN x, boxPnSum xs with
    | .mk sx, .mk sxs => boxPN (PN.add sx sxs)
    | _, _ => .nil

def strictListPN {α : Type} : List PN → (List PN → α) → α
  | [], k => k []
  | x :: xs, k => strictPN x fun sx => strictListPN xs fun sxs => k (sx :: sxs)

def forceLeafPN (a : PN) : BVec PN :=
  match a.pos, a.neg with
  | 0, 0 => .leaf PN.zero
  | 0, bn + 1 => .leaf ⟨0, Nat.succ bn⟩
  | ap + 1, 0 => .leaf ⟨Nat.succ ap, 0⟩
  | ap + 1, bn + 1 => .leaf ⟨Nat.succ ap, Nat.succ bn⟩

def forceLeafNat (n : Nat) : BVec Nat :=
  match n with
  | 0 => .leaf 0
  | m + 1 => .leaf (Nat.succ m)

def forceLeafBVec {vT : Type} (row : BVec vT) : BVec (BVec vT) :=
  match row with
  | .leaf v => .leaf (.leaf v)
  | .node m l r => .leaf (.node m l r)

def forceNode {vT : Type} (mid : Nat) (l r : BVec vT) : BVec vT :=
  match l with
  | .leaf lv =>
    match r with
    | .leaf rv => .node mid (.leaf lv) (.leaf rv)
    | .node rm rl rr => .node mid (.leaf lv) (.node rm rl rr)
  | .node lm ll lr =>
    match r with
    | .leaf rv => .node mid (.node lm ll lr) (.leaf rv)
    | .node rm rl rr => .node mid (.node lm ll lr) (.node rm rl rr)

def strictBVecFuel {vT : Type} (mkLeaf : vT → BVec vT) (f : Nat → vT) :
    Nat → Nat → Nat → BVec vT
  | 0, lo, _ => mkLeaf (f lo)
  | fuel + 1, lo, hi =>
    bif Nat.ble hi lo then mkLeaf (f lo)
    else
      let mid := (lo + hi) / 2
      forceNode mid (strictBVecFuel mkLeaf f fuel lo mid) (strictBVecFuel mkLeaf f fuel (mid + 1) hi)

def strictTriBMatFuel (colFuel hi : Nat) (f : Nat → Nat → PN) (rowFuel : Nat) : BVec (BVec PN) :=
  strictBVecFuel forceLeafBVec
    (fun j => strictBVecFuel forceLeafPN (fun i => bif Nat.ble j i then f j i else PN.zero) colFuel 0 hi)
    rowFuel 0 hi

def strictListBVecNat (fuel hi : Nat) : List (Nat → Nat) → List (BVec Nat)
  | [] => []
  | f :: fs =>
    match strictBVecFuel forceLeafNat f fuel 0 hi with
    | .leaf v => (.leaf v) :: strictListBVecNat fuel hi fs
    | .node m l r => (.node m l r) :: strictListBVecNat fuel hi fs

def withBVec {vT α : Type} (bv : BVec vT) (k : BVec vT → α) : α :=
  match bv with
  | .leaf v => k (.leaf v)
  | .node m l r => k (.node m l r)

def withList {vT α : Type} (l : List vT) (k : List vT → α) : α :=
  let rec forceLen : List vT → Bool
    | [] => true
    | _ :: xs => forceLen xs
  bif forceLen l then k l else k l

@[inline] def symAtBMat (m : BVec (BVec PN)) (u v : Nat) : PN :=
  bif Nat.ble u v then BMat.get m u v else BMat.get m v u

/-! ### 4. Fast Certificate Checkers -/

def fastDotWithVis : List (Nat → PN) → List PN → Nat → PN
  | [], [], _ => PN.zero
  | v :: vs, vi :: vis, j =>
    let rest := fastDotWithVis vs vis j
    match vi.pos, vi.neg with
    | 0, 0 => rest
    | _, _ => strictPN (fastMulPN (v j) vi) fun p => strictPN rest fun sr => PN.add p sr
  | _, _, _ => PN.zero

def fastWR3RawRow (sd : SliceData7) (b i : Nat) : Bool :=
  let sq := sd.sqR3 b
  strictListPN (sq.map fun v => v i) fun vis =>
    (List.range (i + 1)).all fun j =>
      fastEqbPN (sd.wR3Raw b j i) (fastDotWithVis sq vis j)

def fastCheckWR5RawB (sd : SliceData7) (b : Nat) : Bool :=
  let sq := sd.sqR5 b
  (List.range 32).all fun i =>
    strictListPN (sq.map fun v => v i) fun vis =>
      (List.range (i + 1)).all fun j =>
        fastEqbPN (sd.wR5Raw b j i) (fastDotWithVis sq vis j)

@[inline] def fastPermR3Pair (q : Perm3) (idx : Nat) : Nat :=
  r3PairOrdN (permMask3P q (r3PairLoBV.get idx)) (permMask3P q (r3PairHiBV.get idx)) (Nat.ble 36 idx)

def fastCheckWR3SymB (sd : SliceData7) (b : Nat) : Bool :=
  let autFns := ((autR3IdxList b).map perm3BV.get).map fun q => fun idx => fastPermR3Pair q idx
  withList (strictListBVecNat 7 71 autFns) fun actBVs =>
    (List.range 72).all fun i => (List.range (i + 1)).all fun j =>
      let rhs := fastPnSumList (actBVs.map fun act =>
        strictNat (act.get j) fun jq => strictNat (act.get i) fun iq =>
          symAt (sd.wR3Raw b) jq iq)
      fastEqbPN (sd.wR3Sym b j i) rhs

def fastCheckWR5SymB (sd : SliceData7) (b : Nat) : Bool :=
  let autFns := ((autR5IdxList b).map perm5BV.get).map fun q => fun m => permMask5P q m
  withList (strictListBVecNat 5 31 autFns) fun actBVs =>
    (List.range 32).all fun i => (List.range (i + 1)).all fun j =>
      let rhs := fastPnSumList (actBVs.map fun act =>
        strictNat (act.get j) fun jq => strictNat (act.get i) fun iq =>
          symAt (sd.wR5Raw b) jq iq)
      fastEqbPN (sd.wR5Sym b j i) rhs

def fastValS3CutPN (c : S3Cut) (i34 i56 : Nat) : PN :=
  let in3 := bit c.cellMask (r3PairLoBV.get i34)
  let in4 := bit c.cellMask (r3PairHiBV.get i34)
  let in5 := bit c.cellMask (r3PairLoBV.get i56)
  let in6 := bit c.cellMask (r3PairHiBV.get i56)
  let e56 := Nat.ble 36 i56
  let in3N := bif in3 then 1 else 0
  let in4N := bif in4 then 1 else 0
  let uSum := in3N + in4N
  let u2 := in3N * in4N
  let omu2 := (1 - in3N) * (1 - in4N)
  let eq34 := beqB in3 in4
  let e56N := bif e56 then 1 else 0
  let euN := bif (e56 && in5 && in6) then 1 else 0
  let euwN := bif (e56 && !beqB in5 in6) then 1 else 0
  let ewN := bif (e56 && !in5 && !in6) then 1 else 0
  let ha2 := c.ad + 2 * c.an
  let qu4PN : PN := ⟨ha2 * ha2 + 4 * c.ad * c.ad * u2, 2 * c.ad * ha2 * uSum⟩
  match c.kind with
  | 0 =>
    let t1 : PN := ⟨c.an * (c.ad + c.an), (10 * c.an * c.ad + 5 * c.an * c.an) * e56N⟩
    let tS2Base : PN := ⟨c.ad * (c.an + c.ad), 5 * c.ad * c.ad * e56N⟩
    let tS2 : PN := bif eq34 then tS2Base else tS2Base.negate
    PN.add (PN.add t1 tS2) ⟨10 * c.an * c.ad * euwN, 0⟩
  | 1 =>
    let tBase : PN := ⟨8 * c.an * c.ad * u2, 40 * c.an * c.ad * euN⟩
    let tQu : PN := (qu4PN.mulNat (5 * euwN)).negate
    let tEw : PN := bif eq34 then ⟨0, 40 * c.an * c.ad * ewN⟩ else ⟨40 * c.an * c.ad * ewN, 0⟩
    PN.add (PN.add tBase tQu) tEw
  | _ =>
    let tBase : PN := ⟨8 * c.an * c.ad * omu2, 160 * c.an * c.ad * omu2 * euN⟩
    let tQu : PN := (qu4PN.mulNat (5 * euwN)).negate
    let tRest : PN := bif eq34 then ⟨0, 40 * c.an * c.ad * (euwN + ewN)⟩ else ⟨40 * c.an * c.ad * (euwN + ewN), 0⟩
    PN.add (PN.add tBase tQu) tRest

def fastCheckTab105B (sd : SliceData7) (b : Nat) : Bool :=
  let cutsB := sd.s3Cuts.filter fun c => Nat.beq c.b b
  let autFns := ((autR3IdxList b).map perm3BV.get).map fun q => fun idx => fastPermR3Pair q idx
  let rawPair (j i : Nat) : PN :=
    fastPnSumList (cutsB.map fun c =>
      strictPN (fastValS3CutPN c j i) fun v1 =>
      strictPN (fastValS3CutPN c i j) fun v2 =>
      (PN.add v1 v2).mulNat (4 * c.wt))
  withList (strictListBVecNat 7 71 autFns) fun actBVs =>
  withBVec (strictTriBMatFuel 7 71 rawPair 7) fun mRaw =>
    (List.range 72).all fun i => (List.range (i + 1)).all fun j =>
      let cutSum := fastPnSumList (actBVs.map fun act =>
        strictNat (act.get j) fun jq => strictNat (act.get i) fun iq =>
          symAtBMat mRaw jq iq)
      let rhs := PN.sub cutSum ((sd.wR3Sym b j i).mulNat 8)
      fastEqbPN (sd.tab105 b j i) rhs

def fastCheckTab21Half (sd : SliceData7) (b : Nat) (e56 : Bool) : Bool :=
  let cutsB := sd.r5Cuts.filter fun c => Nat.beq c.b b
  let degsB := sd.deg6Cuts.filter fun d => Nat.beq d.b b
  let autsIdx := autR5IdxList b
  let nAut := autsIdx.length
  let autFns := (autsIdx.map perm5BV.get).map fun q => fun m => permMask5P q m
  withList (strictListBVecNat 5 31 autFns) fun actBVs =>
    let e56N := bif e56 then 1 else 0
    strictPN ((PN.add ((PN.mk (200 * e56N) sd.p1_400).mulNat (sd.lam_le b))
                      ((PN.mk sd.p0_400 (200 * e56N)).mulNat (sd.lam_ge b))).mulNat (2 * nAut)) fun winPN =>
    let degVal : PN := ⟨500 * e56N, 181⟩
    let rawPair (j i : Nat) : PN :=
      let dWt : Nat := (degsB.map fun d =>
        d.wt * ((bif Nat.beq j d.m0 then 1 else 0) + (bif Nat.beq i d.m0 then 1 else 0))).foldl (· + ·) 0
      let rSum := fastPnSumList (cutsB.map fun c => (valR5CutPN c sd.p1_400 j i e56).mulNat (2 * c.wt))
      PN.add (degVal.mulNat dWt) rSum
    withBVec (strictTriBMatFuel 5 31 rawPair 5) fun mRaw =>
      (List.range 32).all fun i => (List.range (i + 1)).all fun j =>
        let linAut := fastPnSumList (actBVs.map fun act =>
          strictNat (act.get j) fun jq => strictNat (act.get i) fun iq =>
            symAtBMat mRaw jq iq)
        let rhs := PN.sub (PN.add winPN linAut) ((sd.wR5Sym b j i).mulNat 2)
        fastEqbPN (sd.tab21 b j i e56) rhs

def fastCheckTab21B (sd : SliceData7) (b : Nat) : Bool :=
  fastCheckTab21Half sd b false && fastCheckTab21Half sd b true

def boxPermGraph7 (p : Perm7) (g : Graph7) : SBox Graph7 :=
  match p with
  | ⟨p0, p1, p2, p3, p4, p5, p6⟩ =>
    .mk (permGraph7P ⟨p0, p1, p2, p3, p4, p5, p6⟩ g)

def fastRepGraph210 (e01 : Bool) (s236 s45 : Nat) : Graph7 :=
  let a := neTripABV.get s236; let b := neTripBBV.get s236; let c := neTripCBV.get s236
  let hasE45 := Nat.ble 1 s45
  let p4 := bif hasE45 then pair4Lo (s45 - 1) else 3
  let p5 := bif hasE45 then pair4Hi (s45 - 1) else 3
  ⟨e01,
   partBit0 a, partBit0 b, partBit0 p4, partBit0 p5, partBit0 c,
   partBit1 a, partBit1 b, partBit1 p4, partBit1 p5, partBit1 c,
   false, false, false, false,
   false, false, false,
   hasE45, false, false⟩

def noCpsRawEd3 (ec : Ed3Cert) (g : Graph7) : PN :=
  bif !g.e01 then PN.zero else
    let w4 := !g.e04 && !g.e14
    let w5 := !g.e05 && !g.e15
    let isAB := g.e45 && g.e04 && g.e15
    let isAW := g.e45 && g.e04 && w5
    let isBW := g.e45 && g.e14 && w5
    let isWW := g.e45 && w4 && w5
    (boxPnSum ((List.range 10).map fun m =>
      bif !edMonOrdBool m g then PN.zero else
        let t0 := ec.p0 m
        let t1 := bif isAB then (ec.pAB m).mulNat 40 else PN.zero
        let t2 := bif isAW then (ec.pAW m).mulNat 40 else PN.zero
        let t3 := bif isBW then (ec.pAW (edSwBV.get m)).mulNat 40 else PN.zero
        let t4 := bif isWW then (ec.pWW m).mulNat 20 else PN.zero
        PN.sub t0 (PN.add (PN.add t1 t2) (PN.add t3 t4)))).getPN

def noCpsRawNe3At (nc : Ne3Cert) (e45 : Bool) (m p4 p5 : Nat) : PN :=
  let t0 := nc.p0 m
  let t1 := bif (e45 && Nat.beq p4 0 && Nat.beq p5 1) then (nc.pAB m).mulNat 40 else PN.zero
  let t2 := bif (e45 && Nat.beq p4 0 && Nat.beq p5 3) then (nc.pAW m).mulNat 40 else PN.zero
  let t3 := bif (e45 && Nat.beq p4 1 && Nat.beq p5 3) then (nc.pAW (neSwBV.get m)).mulNat 40 else PN.zero
  let t4 := bif (e45 && Nat.beq p4 2 && Nat.beq p5 3) then (nc.pIW m).mulNat 40 else PN.zero
  let t5 := bif (e45 && Nat.beq p4 3 && Nat.beq p5 3) then (nc.pWW m).mulNat 20 else PN.zero
  PN.sub t0 (PN.add (PN.add t1 t2) (PN.add t3 (PN.add t4 t5)))

def noCpsRawNe3 (nc : Ne3Cert) (g : Graph7) : PN :=
  bif g.e01 then PN.zero else
    match boxNat (part01N g.e02 g.e12), boxNat (part01N g.e03 g.e13), boxNat (part01N g.e06 g.e16) with
    | .mk p2, .mk p3, .mk p6 =>
      bif !(Nat.ble p2 p3 && Nat.ble p3 p6) then PN.zero else
        match boxNat (trip4Of64BV.get (p2 * 16 + p3 * 4 + p6)),
              boxNat (part01N g.e04 g.e14), boxNat (part01N g.e05 g.e15) with
        | .mk m, .mk p4, .mk p5 => noCpsRawNe3At nc g.e45 m p4 p5
        | _, _, _ => PN.zero
    | _, _, _ => PN.zero

def noCpsTab210Cell (sd : SliceData7) (s236 s45 : Nat) : Bool :=
  let gT := fastRepGraph210 true s236 s45
  let gF := fastRepGraph210 false s236 s45
  let rhsT := (boxPnSum ((List.range 24).map fun h =>
    match boxPermGraph7 (permH24BV.get h) gT with
    | .mk gh => (boxPnSum (sd.ed3Certs.map fun ec => (noCpsRawEd3 ec gh).mulNat ec.wt)).getPN
    | .nil => PN.zero)).getPN
  let rhsF := (boxPnSum ((List.range 24).map fun h =>
    match boxPermGraph7 (permH24BV.get h) gF with
    | .mk gh => (boxPnSum (sd.ne3Certs.map fun nc => (noCpsRawNe3 nc gh).mulNat nc.wt)).getPN
    | .nil => PN.zero)).getPN
  sEqbPN (sd.tab210 true s236 s45) rhsT && sEqbPN (sd.tab210 false s236 s45) rhsF

def fastTab210Row (sd : SliceData7) (s236 : Nat) : Bool :=
  (List.range 11).all fun s45 => noCpsTab210Cell sd s236 s45

-- Zero-CPS `Ed3` & `Ne3` Checkers!
def noCpsAddScaled (wt : Nat) : List PN → List PN → List PN
  | [], _ => []
  | _, [] => []
  | a :: as_, b :: bs =>
    match boxPN (PN.add a (b.mulNat wt)) with
    | .mk h => h :: noCpsAddScaled wt as_ bs
    | .nil => []

def noCpsZipLe : List PN → List PN → Bool
  | [], [] => true
  | a :: as_, b :: bs => sLebPN a b && noCpsZipLe as_ bs
  | _, _ => false

def noCpsEvalEdHom (p : Nat → PN) (x y z : PN) : SBox PN :=
  match boxPN x, boxPN y, boxPN z with
  | .mk x, .mk y, .mk z =>
    match sMulPN x x, sMulPN x y, sMulPN y y, sMulPN z z with
    | .mk x2, .mk xy, .mk y2, .mk z2 =>
      boxPnSum [
        fastMulPN (p 0) (fastMulPN z2 z),
        fastMulPN (p 1) (fastMulPN y z2), fastMulPN (p 2) (fastMulPN x z2),
        fastMulPN (p 3) (fastMulPN y2 z), fastMulPN (p 4) (fastMulPN xy z), fastMulPN (p 5) (fastMulPN x2 z),
        fastMulPN (p 6) (fastMulPN y2 y), fastMulPN (p 7) (fastMulPN x y2), fastMulPN (p 8) (fastMulPN x2 y),
        fastMulPN (p 9) (fastMulPN x2 x)
      ]
    | _, _, _, _ => .nil
  | _, _, _ => .nil

def noCpsBlossomEd (p : Nat → PN) (swXY : Bool) (x0 y0 x1 y1 x2 y2 den : Nat) : List PN :=
  let ev (xa ya za : PN) : SBox PN :=
    bif swXY then noCpsEvalEdHom p ya xa za else noCpsEvalEdHom p xa ya za
  let v0x := PN.ofNat x0; let v0y := PN.ofNat y0; let vz := PN.ofNat den
  let v1x := PN.ofNat x1; let v1y := PN.ofNat y1
  let v2x := PN.ofNat x2; let v2y := PN.ofNat y2
  let vz2 := PN.ofNat (2 * den); let vz3 := PN.ofNat (3 * den)
  match ev v0x v0y vz, ev v1x v1y vz, ev v2x v2y vz,
        ev (PN.add v0x v1x) (PN.add v0y v1y) vz2, ev (PN.sub v0x v1x) (PN.sub v0y v1y) PN.zero,
        ev (PN.add v0x v2x) (PN.add v0y v2y) vz2, ev (PN.sub v0x v2x) (PN.sub v0y v2y) PN.zero,
        ev (PN.add v1x v2x) (PN.add v1y v2y) vz2, ev (PN.sub v1x v2x) (PN.sub v1y v2y) PN.zero,
        ev (PN.add (PN.add v0x v1x) v2x) (PN.add (PN.add v0y v1y) v2y) vz3 with
  | .mk p0, .mk p1, .mk p2, .mk p01p, .mk p01m, .mk p02p, .mk p02m, .mk p12p, .mk p12m, .mk p012 =>
    [
      p0.mulNat 6,
      PN.sub (PN.sub p01p p01m) (p1.mulNat 2),
      PN.sub (PN.sub p02p p02m) (p2.mulNat 2),
      PN.sub (PN.add p01p p01m) (p0.mulNat 2),
      PN.add (PN.sub p012 (PN.add (PN.add p01p p02p) p12p)) (PN.add (PN.add p0 p1) p2),
      PN.sub (PN.add p02p p02m) (p0.mulNat 2),
      p1.mulNat 6,
      PN.sub (PN.sub p12p p12m) (p2.mulNat 2),
      PN.sub (PN.add p12p p12m) (p1.mulNat 2),
      p2.mulNat 6
    ]
  | _, _, _, _, _, _, _, _, _, _ => []

def noCpsQuadTri (a0 a1 a2 b0 b1 b2 : PN) : List PN :=
  match sMulPN a0 b0, sMulPN a1 b1, sMulPN a2 b2 with
  | .mk d0, .mk d1, .mk d2 =>
    let sst (as_ at_ bs bt ds : PN) : PN :=
      (PN.add ds (PN.add (fastMulPN as_ bt) (fastMulPN at_ bs))).mulNat 2
    let s012 := PN.sub
      (fastMulPN (PN.add (PN.add a0 a1) a2) (PN.add (PN.add b0 b1) b2))
      (PN.add (PN.add d0 d1) d2)
    [
      d0.mulNat 6, sst a0 a1 b0 b1 d0, sst a0 a2 b0 b2 d0,
      sst a1 a0 b1 b0 d1, s012, sst a2 a0 b2 b0 d2,
      d1.mulNat 6, sst a1 a2 b1 b2 d1, sst a2 a1 b2 b1 d2, d2.mulNat 6
    ]
  | _, _, _ => []

def noCpsEdCorner (den halfY : Nat) (yDenPN : PN) (w : Ed3Wit) (xk yk : Nat) :
    Bool × SBox PN × SBox PN × SBox PN :=
  let wk := den - xk - yk
  let ba := boxPN (PN.add (PN.ofNat halfY) (PN.add (w.uA.mulNat (2 * wk)) (w.v.mulNat (2 * yk))))
  let bb := boxPN (PN.add (PN.ofNat halfY) (PN.sub (w.uB.mulNat (2 * wk)) (w.v.mulNat (2 * xk))))
  let bg := boxPN (PN.sub (PN.ofNat halfY) (PN.add (w.uA.mulNat (2 * xk)) (w.uB.mulNat (2 * yk))))
  match ba, bb, bg with
  | .mk al, .mk be, .mk ga =>
    let ok := PN.zero.leb al && al.leb yDenPN && PN.zero.leb be && be.leb yDenPN && PN.zero.leb ga && ga.leb yDenPN
    (ok, .mk al, .mk be, .mk ga)
  | _, _, _ => (false, .nil, .nil, .nil)

def noCpsEdLoopW (den halfY : Nat) (yDenPN : PN) (x0 y0 x1 y1 x2 y2 : Nat) :
    List Ed3Wit → Nat → List PN → List PN → List PN → List PN →
    Bool × Nat × List PN × List PN × List PN × List PN
  | [], wSum, qAB, qAW, qBW, qWW => (true, wSum, qAB, qAW, qBW, qWW)
  | w :: ws, wSum, qAB, qAW, qBW, qWW =>
    match noCpsEdCorner den halfY yDenPN w x0 y0,
          noCpsEdCorner den halfY yDenPN w x1 y1,
          noCpsEdCorner den halfY yDenPN w x2 y2 with
    | (ok0, .mk a0, .mk b0, .mk g0), (ok1, .mk a1, .mk b1, .mk g1), (ok2, .mk a2, .mk b2, .mk g2) =>
      bif !(ok0 && ok1 && ok2) then (false, 0, [], [], [], []) else
        match boxNat (wSum + w.wt) with
        | .mk wSum' =>
          noCpsEdLoopW den halfY yDenPN x0 y0 x1 y1 x2 y2 ws wSum'
            (noCpsAddScaled w.wt qAB (noCpsQuadTri a0 a1 a2 b0 b1 b2))
            (noCpsAddScaled w.wt qAW (noCpsQuadTri a0 a1 a2 g0 g1 g2))
            (noCpsAddScaled w.wt qBW (noCpsQuadTri b0 b1 b2 g0 g1 g2))
            (noCpsAddScaled w.wt qWW (noCpsQuadTri g0 g1 g2 g0 g1 g2))
        | .nil => (false, 0, [], [], [], [])
    | _, _, _ => (false, 0, [], [], [], [])

def fastCheckEd3Cell (ec : Ed3Cert) (s t : Nat) (upper : Bool) : Bool :=
  let den := 500 * ec.mSub
  let ratio := 800000 / ec.mSub
  let den3x6 := 6 * den * den * den
  let halfY := 10000 * den
  let yDenPN := PN.ofNat (20000 * den)
  let x0 := 181 * s; let y0 := 181 * t
  let x1 := 181 * (s + 1); let y1 := bif upper then 181 * (t + 1) else 181 * t
  let x2 := bif upper then 181 * s else 181 * (s + 1); let y2 := 181 * (t + 1)
  let wits := ec.cellWits (s * s + 2 * t + (bif upper then 1 else 0))
  let zeros10 := List.replicate 10 PN.zero
  match noCpsEdLoopW den halfY yDenPN x0 y0 x1 y1 x2 y2 wits 0 zeros10 zeros10 zeros10 zeros10 with
  | (false, _, _, _, _, _) => false
  | (true, wSum, qAB, qAW, qBW, qWW) =>
    let bP0  := noCpsBlossomEd ec.p0  false x0 y0 x1 y1 x2 y2 den
    let bPAB := (noCpsBlossomEd ec.pAB false x0 y0 x1 y1 x2 y2 den).map (fun v => v.mulNat ratio)
    let bPAW := (noCpsBlossomEd ec.pAW false x0 y0 x1 y1 x2 y2 den).map (fun v => v.mulNat ratio)
    let bPBW := (noCpsBlossomEd ec.pAW true  x0 y0 x1 y1 x2 y2 den).map (fun v => v.mulNat ratio)
    let bPWW := (noCpsBlossomEd ec.pWW false x0 y0 x1 y1 x2 y2 den).map (fun v => v.mulNat ratio)
    let cap0 := PN.ofNat (den3x6 * wSum)
    (bP0.all fun v => sLebPN v cap0) &&
    noCpsZipLe qAB bPAB && noCpsZipLe qAW bPAW && noCpsZipLe qBW bPBW && noCpsZipLe qWW bPWW

def fastEd3Meta (ec : Ed3Cert) : Bool :=
  Nat.blt 0 ec.mSub && Nat.beq (800000 % ec.mSub) 0 &&
  ((List.range 10).all fun m =>
    sEqbPN (ec.p0 m) (ec.p0 (edSwBV.get m)) && sEqbPN (ec.pAB m) (ec.pAB (edSwBV.get m)) && sEqbPN (ec.pWW m) (ec.pWW (edSwBV.get m)))

def fastEd3Row (ec : Ed3Cert) (s : Nat) : Bool :=
  (List.range (s + 1)).all fun t =>
    fastCheckEd3Cell ec s t false && (bif Nat.blt t s then fastCheckEd3Cell ec s t true else true)

def noCpsEvalNeHom (p : Nat → PN) (a b i w : PN) : SBox PN :=
  match boxPN a, boxPN b, boxPN i, boxPN w with
  | .mk a, .mk b, .mk i, .mk w =>
    match sMulPN a a, sMulPN b b, sMulPN i i, sMulPN w w, sMulPN a b, sMulPN a i, sMulPN b i with
    | .mk a2, .mk b2, .mk i2, .mk w2, .mk ab, .mk ai, .mk bi =>
      boxPnSum [
        fastMulPN (p 0) (fastMulPN a2 a), fastMulPN (p 1) (fastMulPN a2 b),
        fastMulPN (p 2) (fastMulPN a2 i), fastMulPN (p 3) (fastMulPN a2 w),
        fastMulPN (p 4) (fastMulPN a b2), fastMulPN (p 5) (fastMulPN ab i),
        fastMulPN (p 6) (fastMulPN ab w),
        fastMulPN (p 7) (fastMulPN a i2), fastMulPN (p 8) (fastMulPN ai w),
        fastMulPN (p 9) (fastMulPN a w2),
        fastMulPN (p 10) (fastMulPN b2 b), fastMulPN (p 11) (fastMulPN b2 i),
        fastMulPN (p 12) (fastMulPN b2 w),
        fastMulPN (p 13) (fastMulPN b i2), fastMulPN (p 14) (fastMulPN bi w),
        fastMulPN (p 15) (fastMulPN b w2),
        fastMulPN (p 16) (fastMulPN i2 i), fastMulPN (p 17) (fastMulPN i2 w),
        fastMulPN (p 18) (fastMulPN i w2),
        fastMulPN (p 19) (fastMulPN w2 w)
      ]
    | _, _, _, _, _, _, _ => .nil
  | _, _, _, _ => .nil

def noCpsBlossomNe (p : Nat → PN) (swAB : Bool) (c0 c1 c2 c3 : PN × PN × PN × PN) : List PN :=
  let ev (v : PN × PN × PN × PN) : SBox PN :=
    bif swAB then noCpsEvalNeHom p v.2.1 v.1 v.2.2.1 v.2.2.2
    else noCpsEvalNeHom p v.1 v.2.1 v.2.2.1 v.2.2.2
  let add4 (u v : PN × PN × PN × PN) : PN × PN × PN × PN :=
    (PN.add u.1 v.1, PN.add u.2.1 v.2.1, PN.add u.2.2.1 v.2.2.1, PN.add u.2.2.2 v.2.2.2)
  let sub4 (u v : PN × PN × PN × PN) : PN × PN × PN × PN :=
    (PN.sub u.1 v.1, PN.sub u.2.1 v.2.1, PN.sub u.2.2.1 v.2.2.1, PN.sub u.2.2.2 v.2.2.2)
  match ev c0, ev c1, ev c2, ev c3,
        ev (add4 c0 c1), ev (sub4 c0 c1), ev (add4 c0 c2), ev (sub4 c0 c2),
        ev (add4 c0 c3), ev (sub4 c0 c3), ev (add4 c1 c2), ev (sub4 c1 c2),
        ev (add4 c1 c3), ev (sub4 c1 c3), ev (add4 c2 c3), ev (sub4 c2 c3),
        ev (add4 (add4 c0 c1) c2), ev (add4 (add4 c0 c1) c3),
        ev (add4 (add4 c0 c2) c3), ev (add4 (add4 c1 c2) c3) with
  | .mk p0, .mk p1, .mk p2, .mk p3,
    .mk p01p, .mk p01m, .mk p02p, .mk p02m,
    .mk p03p, .mk p03m, .mk p12p, .mk p12m,
    .mk p13p, .mk p13m, .mk p23p, .mk p23m,
    .mk p012, .mk p013, .mk p023, .mk p123 =>
    [
      p0.mulNat 6,
      PN.sub (PN.sub p01p p01m) (p1.mulNat 2),
      PN.sub (PN.sub p02p p02m) (p2.mulNat 2),
      PN.sub (PN.sub p03p p03m) (p3.mulNat 2),
      PN.sub (PN.add p01p p01m) (p0.mulNat 2),
      PN.add (PN.sub p012 (PN.add (PN.add p01p p02p) p12p)) (PN.add (PN.add p0 p1) p2),
      PN.add (PN.sub p013 (PN.add (PN.add p01p p03p) p13p)) (PN.add (PN.add p0 p1) p3),
      PN.sub (PN.add p02p p02m) (p0.mulNat 2),
      PN.add (PN.sub p023 (PN.add (PN.add p02p p03p) p23p)) (PN.add (PN.add p0 p2) p3),
      PN.sub (PN.add p03p p03m) (p0.mulNat 2),
      p1.mulNat 6,
      PN.sub (PN.sub p12p p12m) (p2.mulNat 2),
      PN.sub (PN.sub p13p p13m) (p3.mulNat 2),
      PN.sub (PN.add p12p p12m) (p1.mulNat 2),
      PN.add (PN.sub p123 (PN.add (PN.add p12p p13p) p23p)) (PN.add (PN.add p1 p2) p3),
      PN.sub (PN.add p13p p13m) (p1.mulNat 2),
      p2.mulNat 6,
      PN.sub (PN.sub p23p p23m) (p3.mulNat 2),
      PN.sub (PN.add p23p p23m) (p2.mulNat 2),
      p3.mulNat 6
    ]
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => []

def noCpsQuadTet (a0 a1 a2 a3 b0 b1 b2 b3 : PN) : List PN :=
  match sMulPN a0 b0, sMulPN a1 b1, sMulPN a2 b2, sMulPN a3 b3 with
  | .mk d0, .mk d1, .mk d2, .mk d3 =>
    let sst (as_ at_ bs bt ds : PN) : PN :=
      (PN.add ds (PN.add (fastMulPN as_ bt) (fastMulPN at_ bs))).mulNat 2
    let stu (as_ at_ au bs bt bu ds dt du : PN) : PN :=
      PN.sub (fastMulPN (PN.add (PN.add as_ at_) au) (PN.add (PN.add bs bt) bu)) (PN.add (PN.add ds dt) du)
    [
      d0.mulNat 6, sst a0 a1 b0 b1 d0, sst a0 a2 b0 b2 d0, sst a0 a3 b0 b3 d0,
      sst a1 a0 b1 b0 d1, stu a0 a1 a2 b0 b1 b2 d0 d1 d2, stu a0 a1 a3 b0 b1 b3 d0 d1 d3,
      sst a2 a0 b2 b0 d2, stu a0 a2 a3 b0 b2 b3 d0 d2 d3, sst a3 a0 b3 b0 d3,
      d1.mulNat 6, sst a1 a2 b1 b2 d1, sst a1 a3 b1 b3 d1, sst a2 a1 b2 b1 d2,
      stu a1 a2 a3 b1 b2 b3 d1 d2 d3, sst a3 a1 b3 b1 d3,
      d2.mulNat 6, sst a2 a3 b2 b3 d2, sst a3 a2 b3 b2 d3, d3.mulNat 6
    ]
  | _, _, _, _ => []

def noCpsNeCorner (halfY : Nat) (yDenPN : PN) (w : Ne3Wit) (c : PN × PN × PN × PN) :
    Bool × SBox PN × SBox PN × SBox PN × SBox PN :=
  let av := c.1.pos; let bv := c.2.1.pos; let iv := c.2.2.1.pos; let wv := c.2.2.2.pos
  let ba := boxPN (PN.add (PN.ofNat halfY) (PN.add (w.lAW.mulNat (2 * wv)) (PN.add (w.lAB.mulNat (2 * bv)) (w.lAI.mulNat (2 * iv)))))
  let bb := boxPN (PN.add (PN.ofNat halfY) (PN.add (PN.sub (w.lBW.mulNat (2 * wv)) (w.lAB.mulNat (2 * av))) (w.lBI.mulNat (2 * iv))))
  let bi := boxPN (PN.add (PN.ofNat halfY) (PN.sub (w.lIW.mulNat (2 * wv)) (PN.add (w.lAI.mulNat (2 * av)) (w.lBI.mulNat (2 * bv)))))
  let bw := boxPN (PN.sub (PN.ofNat halfY) (PN.add (w.lAW.mulNat (2 * av)) (PN.add (w.lBW.mulNat (2 * bv)) (w.lIW.mulNat (2 * iv)))))
  match ba, bb, bi, bw with
  | .mk yA, .mk yB, .mk yI, .mk yW =>
    let ok := PN.zero.leb yA && yA.leb yDenPN && PN.zero.leb yB && yB.leb yDenPN &&
              PN.zero.leb yI && yI.leb yDenPN && PN.zero.leb yW && yW.leb yDenPN
    (ok, .mk yA, .mk yB, .mk yI, .mk yW)
  | _, _, _, _ => (false, .nil, .nil, .nil, .nil)

def noCpsNeLoopW (halfY : Nat) (yDenPN : PN) (c0 c1 c2 c3 : PN × PN × PN × PN) :
    List Ne3Wit → Nat → List PN → List PN → List PN → List PN → List PN →
    Bool × Nat × List PN × List PN × List PN × List PN × List PN
  | [], wSum, qAB, qAW, qBW, qIW, qWW => (true, wSum, qAB, qAW, qBW, qIW, qWW)
  | w :: ws, wSum, qAB, qAW, qBW, qIW, qWW =>
    match noCpsNeCorner halfY yDenPN w c0, noCpsNeCorner halfY yDenPN w c1,
          noCpsNeCorner halfY yDenPN w c2, noCpsNeCorner halfY yDenPN w c3 with
    | (ok0, .mk a0, .mk b0, .mk i0, .mk w0), (ok1, .mk a1, .mk b1, .mk i1, .mk w1),
      (ok2, .mk a2, .mk b2, .mk i2, .mk w2), (ok3, .mk a3, .mk b3, .mk i3, .mk w3) =>
      bif !(ok0 && ok1 && ok2 && ok3) then (false, 0, [], [], [], [], []) else
        match boxNat (wSum + w.wt) with
        | .mk wSum' =>
          noCpsNeLoopW halfY yDenPN c0 c1 c2 c3 ws wSum'
            (noCpsAddScaled w.wt qAB (noCpsQuadTet a0 a1 a2 a3 b0 b1 b2 b3))
            (noCpsAddScaled w.wt qAW (noCpsQuadTet a0 a1 a2 a3 w0 w1 w2 w3))
            (noCpsAddScaled w.wt qBW (noCpsQuadTet b0 b1 b2 b3 w0 w1 w2 w3))
            (noCpsAddScaled w.wt qIW (noCpsQuadTet i0 i1 i2 i3 w0 w1 w2 w3))
            (noCpsAddScaled w.wt qWW (noCpsQuadTet w0 w1 w2 w3 w0 w1 w2 w3))
        | .nil => (false, 0, [], [], [], [], [])
    | _, _, _, _ => (false, 0, [], [], [], [], [])

def boxKfCorner (den x y z : Nat) : SBox (PN × PN × PN × PN) :=
  match boxNat (181 * (x - z)), boxNat (181 * (y - z)), boxNat (181 * z) with
  | .mk a, .mk b, .mk iv =>
    match boxNat (den - a - b - iv) with
    | .mk w => .mk (PN.ofNat a, PN.ofNat b, PN.ofNat iv, PN.ofNat w)
    | .nil => .nil
  | _, _, _ => .nil

def fastCheckNe3Cell (nc : Ne3Cert) (x y z qi : Nat) : Bool :=
  match perm3BV.get qi with
  | ⟨q0, q1, q2⟩ =>
    let x1 := x + kfStepX q0; let y1 := y + kfStepY q0; let z1 := z + kfStepZ q0
    let x2 := x1 + kfStepX q1; let y2 := y1 + kfStepY q1; let z2 := z1 + kfStepZ q1
    let x3 := x2 + kfStepX q2; let y3 := y2 + kfStepY q2; let z3 := z2 + kfStepZ q2
    let validGrid :=
      Nat.ble z y && Nat.ble y x && Nat.ble x nc.kSub &&
      Nat.ble z1 y1 && Nat.ble y1 x1 && Nat.ble x1 nc.kSub &&
      Nat.ble z2 y2 && Nat.ble y2 x2 && Nat.ble x2 nc.kSub &&
      Nat.ble z3 y3 && Nat.ble y3 x3 && Nat.ble x3 nc.kSub
    bif !validGrid then true else
      let den := 500 * nc.kSub
      let ratio := 800000 / nc.kSub
      let den3x6 := 6 * den * den * den
      let halfY := 10000 * den
      let yDenPN := PN.ofNat (20000 * den)
      let zeros20 := List.replicate 20 PN.zero
      match boxKfCorner den x y z, boxKfCorner den x1 y1 z1,
            boxKfCorner den x2 y2 z2, boxKfCorner den x3 y3 z3 with
      | .mk c0, .mk c1, .mk c2, .mk c3 =>
        let wits := nc.cellWits (((x * nc.kSub + y) * nc.kSub + z) * 6 + qi)
        match noCpsNeLoopW halfY yDenPN c0 c1 c2 c3 wits 0 zeros20 zeros20 zeros20 zeros20 zeros20 with
        | (false, _, _, _, _, _, _) => false
        | (true, wSum, qAB, qAW, qBW, qIW, qWW) =>
          let bP0  := noCpsBlossomNe nc.p0  false c0 c1 c2 c3
          let bPAB := (noCpsBlossomNe nc.pAB false c0 c1 c2 c3).map (fun v => v.mulNat ratio)
          let bPAW := (noCpsBlossomNe nc.pAW false c0 c1 c2 c3).map (fun v => v.mulNat ratio)
          let bPBW := (noCpsBlossomNe nc.pAW true  c0 c1 c2 c3).map (fun v => v.mulNat ratio)
          let bPIW := (noCpsBlossomNe nc.pIW false c0 c1 c2 c3).map (fun v => v.mulNat ratio)
          let bPWW := (noCpsBlossomNe nc.pWW false c0 c1 c2 c3).map (fun v => v.mulNat ratio)
          let cap0 := PN.ofNat (den3x6 * wSum)
          (bP0.all fun v => sLebPN v cap0) &&
          noCpsZipLe qAB bPAB && noCpsZipLe qAW bPAW && noCpsZipLe qBW bPBW &&
          noCpsZipLe qIW bPIW && noCpsZipLe qWW bPWW
      | _, _, _, _ => false

def fastNe3Meta (nc : Ne3Cert) : Bool :=
  Nat.blt 0 nc.kSub && Nat.beq (800000 % nc.kSub) 0 &&
  ((List.range 20).all fun m =>
    sEqbPN (nc.p0 m) (nc.p0 (neSwBV.get m)) && sEqbPN (nc.pAB m) (nc.pAB (neSwBV.get m)) &&
    sEqbPN (nc.pIW m) (nc.pIW (neSwBV.get m)) && sEqbPN (nc.pWW m) (nc.pWW (neSwBV.get m)))

def fastNe3XY (nc : Ne3Cert) (x y : Nat) : Bool :=
  (List.range (y + 1)).all fun z => (List.range 6).all fun qi => fastCheckNe3Cell nc x y z qi

def fastNe3XRow (nc : Ne3Cert) (x : Nat) : Bool :=
  (List.range (x + 1)).all fun y => fastNe3XY nc x y

-- Fast Unrolled `Slack7`!
@[inline] def fastEvalSlot70PN (sd : SliceData7) (g : Graph7) : PN :=
  strictNat (fR1MaskBV.get (pack6N g.e01 g.e02 g.e03 g.e12 g.e13 g.e23)) fun i1 =>
  strictNat (fR1MaskBV.get (pack6N g.e04 g.e05 g.e06 g.e45 g.e46 g.e56)) fun i2 =>
  ((symAt sd.wR1 i1 i2).mulNat 72).negate

@[inline] def fastEvalSlot105PN (sd : SliceData7) (g : Graph7) : PN :=
  match canonR3InfoBV.get (packR3N (root3Of g)) with
  | (b, qi) =>
    match perm3BV.get qi with
    | ⟨q0, q1, q2⟩ =>
      strictNat (fR3PairN (adj7N g q0 3) (adj7N g q1 3) (adj7N g q2 3)
                          (adj7N g q0 4) (adj7N g q1 4) (adj7N g q2 4) g.e34) fun i0 =>
      strictNat (fR3PairN (adj7N g q0 5) (adj7N g q1 5) (adj7N g q2 5)
                          (adj7N g q0 6) (adj7N g q1 6) (adj7N g q2 6) g.e56) fun j0 =>
      symAt (sd.tab105 b) i0 j0

@[inline] def fastEvalSlot210PN (sd : SliceData7) (g : Graph7) : PN :=
  strictNat (trip4Of64BV.get (part01N g.e02 g.e12 * 16 + part01N g.e03 g.e13 * 4 + part01N g.e06 g.e16)) fun s236 =>
  strictNat (bif g.e45 then 1 + pair4Of16BV.get (part01N g.e04 g.e14 * 4 + part01N g.e05 g.e15) else 0) fun s45 =>
  sd.tab210 g.e01 s236 s45

@[inline] def fastEvalSlot21PN (sd : SliceData7) (g : Graph7) : PN :=
  match canonR5InfoBV.get (packR5N (root5Of g)) with
  | (b, qi) =>
    match perm5BV.get qi with
    | ⟨q0, q1, q2, q3, q4⟩ =>
      strictNat (mask5N (adj7N g q0 5) (adj7N g q1 5) (adj7N g q2 5) (adj7N g q3 5) (adj7N g q4 5)) fun m5 =>
      strictNat (mask5N (adj7N g q0 6) (adj7N g q1 6) (adj7N g q2 6) (adj7N g q3 6) (adj7N g q4 6)) fun m6 =>
      bif Nat.ble m5 m6 then sd.tab21 b m5 m6 g.e56 else sd.tab21 b m6 m5 g.e56

def fastSum70DirectPN_c0 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot70PN sd ⟨g.e01, g.e02, g.e03, g.e04, g.e05, g.e06, g.e12, g.e13, g.e14, g.e15, g.e16, g.e23, g.e24, g.e25, g.e26, g.e34, g.e35, g.e36, g.e45, g.e46, g.e56⟩)) (fastEvalSlot70PN sd ⟨g.e01, g.e02, g.e04, g.e03, g.e05, g.e06, g.e12, g.e14, g.e13, g.e15, g.e16, g.e24, g.e23, g.e25, g.e26, g.e34, g.e45, g.e46, g.e35, g.e36, g.e56⟩)) (fastEvalSlot70PN sd ⟨g.e01, g.e02, g.e05, g.e03, g.e04, g.e06, g.e12, g.e15, g.e13, g.e14, g.e16, g.e25, g.e23, g.e24, g.e26, g.e35, g.e45, g.e56, g.e34, g.e36, g.e46⟩)) (fastEvalSlot70PN sd ⟨g.e01, g.e02, g.e06, g.e03, g.e04, g.e05, g.e12, g.e16, g.e13, g.e14, g.e15, g.e26, g.e23, g.e24, g.e25, g.e36, g.e46, g.e56, g.e34, g.e35, g.e45⟩)) (fastEvalSlot70PN sd ⟨g.e01, g.e03, g.e04, g.e02, g.e05, g.e06, g.e13, g.e14, g.e12, g.e15, g.e16, g.e34, g.e23, g.e35, g.e36, g.e24, g.e45, g.e46, g.e25, g.e26, g.e56⟩)) (fastEvalSlot70PN sd ⟨g.e01, g.e03, g.e05, g.e02, g.e04, g.e06, g.e13, g.e15, g.e12, g.e14, g.e16, g.e35, g.e23, g.e34, g.e36, g.e25, g.e45, g.e56, g.e24, g.e26, g.e46⟩)) (fastEvalSlot70PN sd ⟨g.e01, g.e03, g.e06, g.e02, g.e04, g.e05, g.e13, g.e16, g.e12, g.e14, g.e15, g.e36, g.e23, g.e34, g.e35, g.e26, g.e46, g.e56, g.e24, g.e25, g.e45⟩)) (fastEvalSlot70PN sd ⟨g.e01, g.e04, g.e05, g.e02, g.e03, g.e06, g.e14, g.e15, g.e12, g.e13, g.e16, g.e45, g.e24, g.e34, g.e46, g.e25, g.e35, g.e56, g.e23, g.e26, g.e36⟩)) (fastEvalSlot70PN sd ⟨g.e01, g.e04, g.e06, g.e02, g.e03, g.e05, g.e14, g.e16, g.e12, g.e13, g.e15, g.e46, g.e24, g.e34, g.e45, g.e26, g.e36, g.e56, g.e23, g.e25, g.e35⟩)) (fastEvalSlot70PN sd ⟨g.e01, g.e05, g.e06, g.e02, g.e03, g.e04, g.e15, g.e16, g.e12, g.e13, g.e14, g.e56, g.e25, g.e35, g.e45, g.e26, g.e36, g.e46, g.e23, g.e24, g.e34⟩)) (fastEvalSlot70PN sd ⟨g.e01, g.e12, g.e13, g.e14, g.e15, g.e16, g.e02, g.e03, g.e04, g.e05, g.e06, g.e23, g.e24, g.e25, g.e26, g.e34, g.e35, g.e36, g.e45, g.e46, g.e56⟩)) (fastEvalSlot70PN sd ⟨g.e01, g.e12, g.e14, g.e13, g.e15, g.e16, g.e02, g.e04, g.e03, g.e05, g.e06, g.e24, g.e23, g.e25, g.e26, g.e34, g.e45, g.e46, g.e35, g.e36, g.e56⟩)) (fastEvalSlot70PN sd ⟨g.e01, g.e12, g.e15, g.e13, g.e14, g.e16, g.e02, g.e05, g.e03, g.e04, g.e06, g.e25, g.e23, g.e24, g.e26, g.e35, g.e45, g.e56, g.e34, g.e36, g.e46⟩)) (fastEvalSlot70PN sd ⟨g.e01, g.e12, g.e16, g.e13, g.e14, g.e15, g.e02, g.e06, g.e03, g.e04, g.e05, g.e26, g.e23, g.e24, g.e25, g.e36, g.e46, g.e56, g.e34, g.e35, g.e45⟩)) (fastEvalSlot70PN sd ⟨g.e01, g.e13, g.e14, g.e12, g.e15, g.e16, g.e03, g.e04, g.e02, g.e05, g.e06, g.e34, g.e23, g.e35, g.e36, g.e24, g.e45, g.e46, g.e25, g.e26, g.e56⟩)
def fastSum70DirectPN_c1 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot70PN sd ⟨g.e01, g.e13, g.e15, g.e12, g.e14, g.e16, g.e03, g.e05, g.e02, g.e04, g.e06, g.e35, g.e23, g.e34, g.e36, g.e25, g.e45, g.e56, g.e24, g.e26, g.e46⟩)) (fastEvalSlot70PN sd ⟨g.e01, g.e13, g.e16, g.e12, g.e14, g.e15, g.e03, g.e06, g.e02, g.e04, g.e05, g.e36, g.e23, g.e34, g.e35, g.e26, g.e46, g.e56, g.e24, g.e25, g.e45⟩)) (fastEvalSlot70PN sd ⟨g.e01, g.e14, g.e15, g.e12, g.e13, g.e16, g.e04, g.e05, g.e02, g.e03, g.e06, g.e45, g.e24, g.e34, g.e46, g.e25, g.e35, g.e56, g.e23, g.e26, g.e36⟩)) (fastEvalSlot70PN sd ⟨g.e01, g.e14, g.e16, g.e12, g.e13, g.e15, g.e04, g.e06, g.e02, g.e03, g.e05, g.e46, g.e24, g.e34, g.e45, g.e26, g.e36, g.e56, g.e23, g.e25, g.e35⟩)) (fastEvalSlot70PN sd ⟨g.e01, g.e15, g.e16, g.e12, g.e13, g.e14, g.e05, g.e06, g.e02, g.e03, g.e04, g.e56, g.e25, g.e35, g.e45, g.e26, g.e36, g.e46, g.e23, g.e24, g.e34⟩)) (fastEvalSlot70PN sd ⟨g.e02, g.e12, g.e23, g.e24, g.e25, g.e26, g.e01, g.e03, g.e04, g.e05, g.e06, g.e13, g.e14, g.e15, g.e16, g.e34, g.e35, g.e36, g.e45, g.e46, g.e56⟩)) (fastEvalSlot70PN sd ⟨g.e02, g.e12, g.e24, g.e23, g.e25, g.e26, g.e01, g.e04, g.e03, g.e05, g.e06, g.e14, g.e13, g.e15, g.e16, g.e34, g.e45, g.e46, g.e35, g.e36, g.e56⟩)) (fastEvalSlot70PN sd ⟨g.e02, g.e12, g.e25, g.e23, g.e24, g.e26, g.e01, g.e05, g.e03, g.e04, g.e06, g.e15, g.e13, g.e14, g.e16, g.e35, g.e45, g.e56, g.e34, g.e36, g.e46⟩)) (fastEvalSlot70PN sd ⟨g.e02, g.e12, g.e26, g.e23, g.e24, g.e25, g.e01, g.e06, g.e03, g.e04, g.e05, g.e16, g.e13, g.e14, g.e15, g.e36, g.e46, g.e56, g.e34, g.e35, g.e45⟩)) (fastEvalSlot70PN sd ⟨g.e02, g.e23, g.e24, g.e12, g.e25, g.e26, g.e03, g.e04, g.e01, g.e05, g.e06, g.e34, g.e13, g.e35, g.e36, g.e14, g.e45, g.e46, g.e15, g.e16, g.e56⟩)) (fastEvalSlot70PN sd ⟨g.e02, g.e23, g.e25, g.e12, g.e24, g.e26, g.e03, g.e05, g.e01, g.e04, g.e06, g.e35, g.e13, g.e34, g.e36, g.e15, g.e45, g.e56, g.e14, g.e16, g.e46⟩)) (fastEvalSlot70PN sd ⟨g.e02, g.e23, g.e26, g.e12, g.e24, g.e25, g.e03, g.e06, g.e01, g.e04, g.e05, g.e36, g.e13, g.e34, g.e35, g.e16, g.e46, g.e56, g.e14, g.e15, g.e45⟩)) (fastEvalSlot70PN sd ⟨g.e02, g.e24, g.e25, g.e12, g.e23, g.e26, g.e04, g.e05, g.e01, g.e03, g.e06, g.e45, g.e14, g.e34, g.e46, g.e15, g.e35, g.e56, g.e13, g.e16, g.e36⟩)) (fastEvalSlot70PN sd ⟨g.e02, g.e24, g.e26, g.e12, g.e23, g.e25, g.e04, g.e06, g.e01, g.e03, g.e05, g.e46, g.e14, g.e34, g.e45, g.e16, g.e36, g.e56, g.e13, g.e15, g.e35⟩)) (fastEvalSlot70PN sd ⟨g.e02, g.e25, g.e26, g.e12, g.e23, g.e24, g.e05, g.e06, g.e01, g.e03, g.e04, g.e56, g.e15, g.e35, g.e45, g.e16, g.e36, g.e46, g.e13, g.e14, g.e34⟩)
def fastSum70DirectPN_c2 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot70PN sd ⟨g.e03, g.e13, g.e23, g.e34, g.e35, g.e36, g.e01, g.e02, g.e04, g.e05, g.e06, g.e12, g.e14, g.e15, g.e16, g.e24, g.e25, g.e26, g.e45, g.e46, g.e56⟩)) (fastEvalSlot70PN sd ⟨g.e03, g.e13, g.e34, g.e23, g.e35, g.e36, g.e01, g.e04, g.e02, g.e05, g.e06, g.e14, g.e12, g.e15, g.e16, g.e24, g.e45, g.e46, g.e25, g.e26, g.e56⟩)) (fastEvalSlot70PN sd ⟨g.e03, g.e13, g.e35, g.e23, g.e34, g.e36, g.e01, g.e05, g.e02, g.e04, g.e06, g.e15, g.e12, g.e14, g.e16, g.e25, g.e45, g.e56, g.e24, g.e26, g.e46⟩)) (fastEvalSlot70PN sd ⟨g.e03, g.e13, g.e36, g.e23, g.e34, g.e35, g.e01, g.e06, g.e02, g.e04, g.e05, g.e16, g.e12, g.e14, g.e15, g.e26, g.e46, g.e56, g.e24, g.e25, g.e45⟩)) (fastEvalSlot70PN sd ⟨g.e03, g.e23, g.e34, g.e13, g.e35, g.e36, g.e02, g.e04, g.e01, g.e05, g.e06, g.e24, g.e12, g.e25, g.e26, g.e14, g.e45, g.e46, g.e15, g.e16, g.e56⟩)) (fastEvalSlot70PN sd ⟨g.e03, g.e23, g.e35, g.e13, g.e34, g.e36, g.e02, g.e05, g.e01, g.e04, g.e06, g.e25, g.e12, g.e24, g.e26, g.e15, g.e45, g.e56, g.e14, g.e16, g.e46⟩)) (fastEvalSlot70PN sd ⟨g.e03, g.e23, g.e36, g.e13, g.e34, g.e35, g.e02, g.e06, g.e01, g.e04, g.e05, g.e26, g.e12, g.e24, g.e25, g.e16, g.e46, g.e56, g.e14, g.e15, g.e45⟩)) (fastEvalSlot70PN sd ⟨g.e03, g.e34, g.e35, g.e13, g.e23, g.e36, g.e04, g.e05, g.e01, g.e02, g.e06, g.e45, g.e14, g.e24, g.e46, g.e15, g.e25, g.e56, g.e12, g.e16, g.e26⟩)) (fastEvalSlot70PN sd ⟨g.e03, g.e34, g.e36, g.e13, g.e23, g.e35, g.e04, g.e06, g.e01, g.e02, g.e05, g.e46, g.e14, g.e24, g.e45, g.e16, g.e26, g.e56, g.e12, g.e15, g.e25⟩)) (fastEvalSlot70PN sd ⟨g.e03, g.e35, g.e36, g.e13, g.e23, g.e34, g.e05, g.e06, g.e01, g.e02, g.e04, g.e56, g.e15, g.e25, g.e45, g.e16, g.e26, g.e46, g.e12, g.e14, g.e24⟩)) (fastEvalSlot70PN sd ⟨g.e04, g.e14, g.e24, g.e34, g.e45, g.e46, g.e01, g.e02, g.e03, g.e05, g.e06, g.e12, g.e13, g.e15, g.e16, g.e23, g.e25, g.e26, g.e35, g.e36, g.e56⟩)) (fastEvalSlot70PN sd ⟨g.e04, g.e14, g.e34, g.e24, g.e45, g.e46, g.e01, g.e03, g.e02, g.e05, g.e06, g.e13, g.e12, g.e15, g.e16, g.e23, g.e35, g.e36, g.e25, g.e26, g.e56⟩)) (fastEvalSlot70PN sd ⟨g.e04, g.e14, g.e45, g.e24, g.e34, g.e46, g.e01, g.e05, g.e02, g.e03, g.e06, g.e15, g.e12, g.e13, g.e16, g.e25, g.e35, g.e56, g.e23, g.e26, g.e36⟩)) (fastEvalSlot70PN sd ⟨g.e04, g.e14, g.e46, g.e24, g.e34, g.e45, g.e01, g.e06, g.e02, g.e03, g.e05, g.e16, g.e12, g.e13, g.e15, g.e26, g.e36, g.e56, g.e23, g.e25, g.e35⟩)) (fastEvalSlot70PN sd ⟨g.e04, g.e24, g.e34, g.e14, g.e45, g.e46, g.e02, g.e03, g.e01, g.e05, g.e06, g.e23, g.e12, g.e25, g.e26, g.e13, g.e35, g.e36, g.e15, g.e16, g.e56⟩)
def fastSum70DirectPN_c3 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot70PN sd ⟨g.e04, g.e24, g.e45, g.e14, g.e34, g.e46, g.e02, g.e05, g.e01, g.e03, g.e06, g.e25, g.e12, g.e23, g.e26, g.e15, g.e35, g.e56, g.e13, g.e16, g.e36⟩)) (fastEvalSlot70PN sd ⟨g.e04, g.e24, g.e46, g.e14, g.e34, g.e45, g.e02, g.e06, g.e01, g.e03, g.e05, g.e26, g.e12, g.e23, g.e25, g.e16, g.e36, g.e56, g.e13, g.e15, g.e35⟩)) (fastEvalSlot70PN sd ⟨g.e04, g.e34, g.e45, g.e14, g.e24, g.e46, g.e03, g.e05, g.e01, g.e02, g.e06, g.e35, g.e13, g.e23, g.e36, g.e15, g.e25, g.e56, g.e12, g.e16, g.e26⟩)) (fastEvalSlot70PN sd ⟨g.e04, g.e34, g.e46, g.e14, g.e24, g.e45, g.e03, g.e06, g.e01, g.e02, g.e05, g.e36, g.e13, g.e23, g.e35, g.e16, g.e26, g.e56, g.e12, g.e15, g.e25⟩)) (fastEvalSlot70PN sd ⟨g.e04, g.e45, g.e46, g.e14, g.e24, g.e34, g.e05, g.e06, g.e01, g.e02, g.e03, g.e56, g.e15, g.e25, g.e35, g.e16, g.e26, g.e36, g.e12, g.e13, g.e23⟩)) (fastEvalSlot70PN sd ⟨g.e05, g.e15, g.e25, g.e35, g.e45, g.e56, g.e01, g.e02, g.e03, g.e04, g.e06, g.e12, g.e13, g.e14, g.e16, g.e23, g.e24, g.e26, g.e34, g.e36, g.e46⟩)) (fastEvalSlot70PN sd ⟨g.e05, g.e15, g.e35, g.e25, g.e45, g.e56, g.e01, g.e03, g.e02, g.e04, g.e06, g.e13, g.e12, g.e14, g.e16, g.e23, g.e34, g.e36, g.e24, g.e26, g.e46⟩)) (fastEvalSlot70PN sd ⟨g.e05, g.e15, g.e45, g.e25, g.e35, g.e56, g.e01, g.e04, g.e02, g.e03, g.e06, g.e14, g.e12, g.e13, g.e16, g.e24, g.e34, g.e46, g.e23, g.e26, g.e36⟩)) (fastEvalSlot70PN sd ⟨g.e05, g.e15, g.e56, g.e25, g.e35, g.e45, g.e01, g.e06, g.e02, g.e03, g.e04, g.e16, g.e12, g.e13, g.e14, g.e26, g.e36, g.e46, g.e23, g.e24, g.e34⟩)) (fastEvalSlot70PN sd ⟨g.e05, g.e25, g.e35, g.e15, g.e45, g.e56, g.e02, g.e03, g.e01, g.e04, g.e06, g.e23, g.e12, g.e24, g.e26, g.e13, g.e34, g.e36, g.e14, g.e16, g.e46⟩)) (fastEvalSlot70PN sd ⟨g.e05, g.e25, g.e45, g.e15, g.e35, g.e56, g.e02, g.e04, g.e01, g.e03, g.e06, g.e24, g.e12, g.e23, g.e26, g.e14, g.e34, g.e46, g.e13, g.e16, g.e36⟩)) (fastEvalSlot70PN sd ⟨g.e05, g.e25, g.e56, g.e15, g.e35, g.e45, g.e02, g.e06, g.e01, g.e03, g.e04, g.e26, g.e12, g.e23, g.e24, g.e16, g.e36, g.e46, g.e13, g.e14, g.e34⟩)) (fastEvalSlot70PN sd ⟨g.e05, g.e35, g.e45, g.e15, g.e25, g.e56, g.e03, g.e04, g.e01, g.e02, g.e06, g.e34, g.e13, g.e23, g.e36, g.e14, g.e24, g.e46, g.e12, g.e16, g.e26⟩)) (fastEvalSlot70PN sd ⟨g.e05, g.e35, g.e56, g.e15, g.e25, g.e45, g.e03, g.e06, g.e01, g.e02, g.e04, g.e36, g.e13, g.e23, g.e34, g.e16, g.e26, g.e46, g.e12, g.e14, g.e24⟩)) (fastEvalSlot70PN sd ⟨g.e05, g.e45, g.e56, g.e15, g.e25, g.e35, g.e04, g.e06, g.e01, g.e02, g.e03, g.e46, g.e14, g.e24, g.e34, g.e16, g.e26, g.e36, g.e12, g.e13, g.e23⟩)
def fastSum70DirectPN_c4 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot70PN sd ⟨g.e06, g.e16, g.e26, g.e36, g.e46, g.e56, g.e01, g.e02, g.e03, g.e04, g.e05, g.e12, g.e13, g.e14, g.e15, g.e23, g.e24, g.e25, g.e34, g.e35, g.e45⟩)) (fastEvalSlot70PN sd ⟨g.e06, g.e16, g.e36, g.e26, g.e46, g.e56, g.e01, g.e03, g.e02, g.e04, g.e05, g.e13, g.e12, g.e14, g.e15, g.e23, g.e34, g.e35, g.e24, g.e25, g.e45⟩)) (fastEvalSlot70PN sd ⟨g.e06, g.e16, g.e46, g.e26, g.e36, g.e56, g.e01, g.e04, g.e02, g.e03, g.e05, g.e14, g.e12, g.e13, g.e15, g.e24, g.e34, g.e45, g.e23, g.e25, g.e35⟩)) (fastEvalSlot70PN sd ⟨g.e06, g.e16, g.e56, g.e26, g.e36, g.e46, g.e01, g.e05, g.e02, g.e03, g.e04, g.e15, g.e12, g.e13, g.e14, g.e25, g.e35, g.e45, g.e23, g.e24, g.e34⟩)) (fastEvalSlot70PN sd ⟨g.e06, g.e26, g.e36, g.e16, g.e46, g.e56, g.e02, g.e03, g.e01, g.e04, g.e05, g.e23, g.e12, g.e24, g.e25, g.e13, g.e34, g.e35, g.e14, g.e15, g.e45⟩)) (fastEvalSlot70PN sd ⟨g.e06, g.e26, g.e46, g.e16, g.e36, g.e56, g.e02, g.e04, g.e01, g.e03, g.e05, g.e24, g.e12, g.e23, g.e25, g.e14, g.e34, g.e45, g.e13, g.e15, g.e35⟩)) (fastEvalSlot70PN sd ⟨g.e06, g.e26, g.e56, g.e16, g.e36, g.e46, g.e02, g.e05, g.e01, g.e03, g.e04, g.e25, g.e12, g.e23, g.e24, g.e15, g.e35, g.e45, g.e13, g.e14, g.e34⟩)) (fastEvalSlot70PN sd ⟨g.e06, g.e36, g.e46, g.e16, g.e26, g.e56, g.e03, g.e04, g.e01, g.e02, g.e05, g.e34, g.e13, g.e23, g.e35, g.e14, g.e24, g.e45, g.e12, g.e15, g.e25⟩)) (fastEvalSlot70PN sd ⟨g.e06, g.e36, g.e56, g.e16, g.e26, g.e46, g.e03, g.e05, g.e01, g.e02, g.e04, g.e35, g.e13, g.e23, g.e34, g.e15, g.e25, g.e45, g.e12, g.e14, g.e24⟩)) (fastEvalSlot70PN sd ⟨g.e06, g.e46, g.e56, g.e16, g.e26, g.e36, g.e04, g.e05, g.e01, g.e02, g.e03, g.e45, g.e14, g.e24, g.e34, g.e15, g.e25, g.e35, g.e12, g.e13, g.e23⟩)
def fastSum70DirectPN (sd : SliceData7) (g : Graph7) : PN := PN.add (PN.add (PN.add (PN.add (fastSum70DirectPN_c0 sd g) (fastSum70DirectPN_c1 sd g)) (fastSum70DirectPN_c2 sd g)) (fastSum70DirectPN_c3 sd g)) (fastSum70DirectPN_c4 sd g)

def fastSum105DirectPN_c0 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot105PN sd ⟨g.e01, g.e02, g.e03, g.e04, g.e05, g.e06, g.e12, g.e13, g.e14, g.e15, g.e16, g.e23, g.e24, g.e25, g.e26, g.e34, g.e35, g.e36, g.e45, g.e46, g.e56⟩)) (fastEvalSlot105PN sd ⟨g.e01, g.e02, g.e03, g.e05, g.e04, g.e06, g.e12, g.e13, g.e15, g.e14, g.e16, g.e23, g.e25, g.e24, g.e26, g.e35, g.e34, g.e36, g.e45, g.e56, g.e46⟩)) (fastEvalSlot105PN sd ⟨g.e01, g.e02, g.e03, g.e06, g.e04, g.e05, g.e12, g.e13, g.e16, g.e14, g.e15, g.e23, g.e26, g.e24, g.e25, g.e36, g.e34, g.e35, g.e46, g.e56, g.e45⟩)) (fastEvalSlot105PN sd ⟨g.e01, g.e03, g.e02, g.e04, g.e05, g.e06, g.e13, g.e12, g.e14, g.e15, g.e16, g.e23, g.e34, g.e35, g.e36, g.e24, g.e25, g.e26, g.e45, g.e46, g.e56⟩)) (fastEvalSlot105PN sd ⟨g.e01, g.e03, g.e02, g.e05, g.e04, g.e06, g.e13, g.e12, g.e15, g.e14, g.e16, g.e23, g.e35, g.e34, g.e36, g.e25, g.e24, g.e26, g.e45, g.e56, g.e46⟩)) (fastEvalSlot105PN sd ⟨g.e01, g.e03, g.e02, g.e06, g.e04, g.e05, g.e13, g.e12, g.e16, g.e14, g.e15, g.e23, g.e36, g.e34, g.e35, g.e26, g.e24, g.e25, g.e46, g.e56, g.e45⟩)) (fastEvalSlot105PN sd ⟨g.e01, g.e04, g.e02, g.e03, g.e05, g.e06, g.e14, g.e12, g.e13, g.e15, g.e16, g.e24, g.e34, g.e45, g.e46, g.e23, g.e25, g.e26, g.e35, g.e36, g.e56⟩)) (fastEvalSlot105PN sd ⟨g.e01, g.e04, g.e02, g.e05, g.e03, g.e06, g.e14, g.e12, g.e15, g.e13, g.e16, g.e24, g.e45, g.e34, g.e46, g.e25, g.e23, g.e26, g.e35, g.e56, g.e36⟩)) (fastEvalSlot105PN sd ⟨g.e01, g.e04, g.e02, g.e06, g.e03, g.e05, g.e14, g.e12, g.e16, g.e13, g.e15, g.e24, g.e46, g.e34, g.e45, g.e26, g.e23, g.e25, g.e36, g.e56, g.e35⟩)) (fastEvalSlot105PN sd ⟨g.e01, g.e05, g.e02, g.e03, g.e04, g.e06, g.e15, g.e12, g.e13, g.e14, g.e16, g.e25, g.e35, g.e45, g.e56, g.e23, g.e24, g.e26, g.e34, g.e36, g.e46⟩)) (fastEvalSlot105PN sd ⟨g.e01, g.e05, g.e02, g.e04, g.e03, g.e06, g.e15, g.e12, g.e14, g.e13, g.e16, g.e25, g.e45, g.e35, g.e56, g.e24, g.e23, g.e26, g.e34, g.e46, g.e36⟩)) (fastEvalSlot105PN sd ⟨g.e01, g.e05, g.e02, g.e06, g.e03, g.e04, g.e15, g.e12, g.e16, g.e13, g.e14, g.e25, g.e56, g.e35, g.e45, g.e26, g.e23, g.e24, g.e36, g.e46, g.e34⟩)) (fastEvalSlot105PN sd ⟨g.e01, g.e06, g.e02, g.e03, g.e04, g.e05, g.e16, g.e12, g.e13, g.e14, g.e15, g.e26, g.e36, g.e46, g.e56, g.e23, g.e24, g.e25, g.e34, g.e35, g.e45⟩)) (fastEvalSlot105PN sd ⟨g.e01, g.e06, g.e02, g.e04, g.e03, g.e05, g.e16, g.e12, g.e14, g.e13, g.e15, g.e26, g.e46, g.e36, g.e56, g.e24, g.e23, g.e25, g.e34, g.e45, g.e35⟩)) (fastEvalSlot105PN sd ⟨g.e01, g.e06, g.e02, g.e05, g.e03, g.e04, g.e16, g.e12, g.e15, g.e13, g.e14, g.e26, g.e56, g.e36, g.e46, g.e25, g.e23, g.e24, g.e35, g.e45, g.e34⟩)
def fastSum105DirectPN_c1 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot105PN sd ⟨g.e02, g.e03, g.e01, g.e04, g.e05, g.e06, g.e23, g.e12, g.e24, g.e25, g.e26, g.e13, g.e34, g.e35, g.e36, g.e14, g.e15, g.e16, g.e45, g.e46, g.e56⟩)) (fastEvalSlot105PN sd ⟨g.e02, g.e03, g.e01, g.e05, g.e04, g.e06, g.e23, g.e12, g.e25, g.e24, g.e26, g.e13, g.e35, g.e34, g.e36, g.e15, g.e14, g.e16, g.e45, g.e56, g.e46⟩)) (fastEvalSlot105PN sd ⟨g.e02, g.e03, g.e01, g.e06, g.e04, g.e05, g.e23, g.e12, g.e26, g.e24, g.e25, g.e13, g.e36, g.e34, g.e35, g.e16, g.e14, g.e15, g.e46, g.e56, g.e45⟩)) (fastEvalSlot105PN sd ⟨g.e02, g.e04, g.e01, g.e03, g.e05, g.e06, g.e24, g.e12, g.e23, g.e25, g.e26, g.e14, g.e34, g.e45, g.e46, g.e13, g.e15, g.e16, g.e35, g.e36, g.e56⟩)) (fastEvalSlot105PN sd ⟨g.e02, g.e04, g.e01, g.e05, g.e03, g.e06, g.e24, g.e12, g.e25, g.e23, g.e26, g.e14, g.e45, g.e34, g.e46, g.e15, g.e13, g.e16, g.e35, g.e56, g.e36⟩)) (fastEvalSlot105PN sd ⟨g.e02, g.e04, g.e01, g.e06, g.e03, g.e05, g.e24, g.e12, g.e26, g.e23, g.e25, g.e14, g.e46, g.e34, g.e45, g.e16, g.e13, g.e15, g.e36, g.e56, g.e35⟩)) (fastEvalSlot105PN sd ⟨g.e02, g.e05, g.e01, g.e03, g.e04, g.e06, g.e25, g.e12, g.e23, g.e24, g.e26, g.e15, g.e35, g.e45, g.e56, g.e13, g.e14, g.e16, g.e34, g.e36, g.e46⟩)) (fastEvalSlot105PN sd ⟨g.e02, g.e05, g.e01, g.e04, g.e03, g.e06, g.e25, g.e12, g.e24, g.e23, g.e26, g.e15, g.e45, g.e35, g.e56, g.e14, g.e13, g.e16, g.e34, g.e46, g.e36⟩)) (fastEvalSlot105PN sd ⟨g.e02, g.e05, g.e01, g.e06, g.e03, g.e04, g.e25, g.e12, g.e26, g.e23, g.e24, g.e15, g.e56, g.e35, g.e45, g.e16, g.e13, g.e14, g.e36, g.e46, g.e34⟩)) (fastEvalSlot105PN sd ⟨g.e02, g.e06, g.e01, g.e03, g.e04, g.e05, g.e26, g.e12, g.e23, g.e24, g.e25, g.e16, g.e36, g.e46, g.e56, g.e13, g.e14, g.e15, g.e34, g.e35, g.e45⟩)) (fastEvalSlot105PN sd ⟨g.e02, g.e06, g.e01, g.e04, g.e03, g.e05, g.e26, g.e12, g.e24, g.e23, g.e25, g.e16, g.e46, g.e36, g.e56, g.e14, g.e13, g.e15, g.e34, g.e45, g.e35⟩)) (fastEvalSlot105PN sd ⟨g.e02, g.e06, g.e01, g.e05, g.e03, g.e04, g.e26, g.e12, g.e25, g.e23, g.e24, g.e16, g.e56, g.e36, g.e46, g.e15, g.e13, g.e14, g.e35, g.e45, g.e34⟩)) (fastEvalSlot105PN sd ⟨g.e03, g.e04, g.e01, g.e02, g.e05, g.e06, g.e34, g.e13, g.e23, g.e35, g.e36, g.e14, g.e24, g.e45, g.e46, g.e12, g.e15, g.e16, g.e25, g.e26, g.e56⟩)) (fastEvalSlot105PN sd ⟨g.e03, g.e04, g.e01, g.e05, g.e02, g.e06, g.e34, g.e13, g.e35, g.e23, g.e36, g.e14, g.e45, g.e24, g.e46, g.e15, g.e12, g.e16, g.e25, g.e56, g.e26⟩)) (fastEvalSlot105PN sd ⟨g.e03, g.e04, g.e01, g.e06, g.e02, g.e05, g.e34, g.e13, g.e36, g.e23, g.e35, g.e14, g.e46, g.e24, g.e45, g.e16, g.e12, g.e15, g.e26, g.e56, g.e25⟩)
def fastSum105DirectPN_c2 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot105PN sd ⟨g.e03, g.e05, g.e01, g.e02, g.e04, g.e06, g.e35, g.e13, g.e23, g.e34, g.e36, g.e15, g.e25, g.e45, g.e56, g.e12, g.e14, g.e16, g.e24, g.e26, g.e46⟩)) (fastEvalSlot105PN sd ⟨g.e03, g.e05, g.e01, g.e04, g.e02, g.e06, g.e35, g.e13, g.e34, g.e23, g.e36, g.e15, g.e45, g.e25, g.e56, g.e14, g.e12, g.e16, g.e24, g.e46, g.e26⟩)) (fastEvalSlot105PN sd ⟨g.e03, g.e05, g.e01, g.e06, g.e02, g.e04, g.e35, g.e13, g.e36, g.e23, g.e34, g.e15, g.e56, g.e25, g.e45, g.e16, g.e12, g.e14, g.e26, g.e46, g.e24⟩)) (fastEvalSlot105PN sd ⟨g.e03, g.e06, g.e01, g.e02, g.e04, g.e05, g.e36, g.e13, g.e23, g.e34, g.e35, g.e16, g.e26, g.e46, g.e56, g.e12, g.e14, g.e15, g.e24, g.e25, g.e45⟩)) (fastEvalSlot105PN sd ⟨g.e03, g.e06, g.e01, g.e04, g.e02, g.e05, g.e36, g.e13, g.e34, g.e23, g.e35, g.e16, g.e46, g.e26, g.e56, g.e14, g.e12, g.e15, g.e24, g.e45, g.e25⟩)) (fastEvalSlot105PN sd ⟨g.e03, g.e06, g.e01, g.e05, g.e02, g.e04, g.e36, g.e13, g.e35, g.e23, g.e34, g.e16, g.e56, g.e26, g.e46, g.e15, g.e12, g.e14, g.e25, g.e45, g.e24⟩)) (fastEvalSlot105PN sd ⟨g.e04, g.e05, g.e01, g.e02, g.e03, g.e06, g.e45, g.e14, g.e24, g.e34, g.e46, g.e15, g.e25, g.e35, g.e56, g.e12, g.e13, g.e16, g.e23, g.e26, g.e36⟩)) (fastEvalSlot105PN sd ⟨g.e04, g.e05, g.e01, g.e03, g.e02, g.e06, g.e45, g.e14, g.e34, g.e24, g.e46, g.e15, g.e35, g.e25, g.e56, g.e13, g.e12, g.e16, g.e23, g.e36, g.e26⟩)) (fastEvalSlot105PN sd ⟨g.e04, g.e05, g.e01, g.e06, g.e02, g.e03, g.e45, g.e14, g.e46, g.e24, g.e34, g.e15, g.e56, g.e25, g.e35, g.e16, g.e12, g.e13, g.e26, g.e36, g.e23⟩)) (fastEvalSlot105PN sd ⟨g.e04, g.e06, g.e01, g.e02, g.e03, g.e05, g.e46, g.e14, g.e24, g.e34, g.e45, g.e16, g.e26, g.e36, g.e56, g.e12, g.e13, g.e15, g.e23, g.e25, g.e35⟩)) (fastEvalSlot105PN sd ⟨g.e04, g.e06, g.e01, g.e03, g.e02, g.e05, g.e46, g.e14, g.e34, g.e24, g.e45, g.e16, g.e36, g.e26, g.e56, g.e13, g.e12, g.e15, g.e23, g.e35, g.e25⟩)) (fastEvalSlot105PN sd ⟨g.e04, g.e06, g.e01, g.e05, g.e02, g.e03, g.e46, g.e14, g.e45, g.e24, g.e34, g.e16, g.e56, g.e26, g.e36, g.e15, g.e12, g.e13, g.e25, g.e35, g.e23⟩)) (fastEvalSlot105PN sd ⟨g.e05, g.e06, g.e01, g.e02, g.e03, g.e04, g.e56, g.e15, g.e25, g.e35, g.e45, g.e16, g.e26, g.e36, g.e46, g.e12, g.e13, g.e14, g.e23, g.e24, g.e34⟩)) (fastEvalSlot105PN sd ⟨g.e05, g.e06, g.e01, g.e03, g.e02, g.e04, g.e56, g.e15, g.e35, g.e25, g.e45, g.e16, g.e36, g.e26, g.e46, g.e13, g.e12, g.e14, g.e23, g.e34, g.e24⟩)) (fastEvalSlot105PN sd ⟨g.e05, g.e06, g.e01, g.e04, g.e02, g.e03, g.e56, g.e15, g.e45, g.e25, g.e35, g.e16, g.e46, g.e26, g.e36, g.e14, g.e12, g.e13, g.e24, g.e34, g.e23⟩)
def fastSum105DirectPN_c3 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot105PN sd ⟨g.e12, g.e13, g.e01, g.e14, g.e15, g.e16, g.e23, g.e02, g.e24, g.e25, g.e26, g.e03, g.e34, g.e35, g.e36, g.e04, g.e05, g.e06, g.e45, g.e46, g.e56⟩)) (fastEvalSlot105PN sd ⟨g.e12, g.e13, g.e01, g.e15, g.e14, g.e16, g.e23, g.e02, g.e25, g.e24, g.e26, g.e03, g.e35, g.e34, g.e36, g.e05, g.e04, g.e06, g.e45, g.e56, g.e46⟩)) (fastEvalSlot105PN sd ⟨g.e12, g.e13, g.e01, g.e16, g.e14, g.e15, g.e23, g.e02, g.e26, g.e24, g.e25, g.e03, g.e36, g.e34, g.e35, g.e06, g.e04, g.e05, g.e46, g.e56, g.e45⟩)) (fastEvalSlot105PN sd ⟨g.e12, g.e14, g.e01, g.e13, g.e15, g.e16, g.e24, g.e02, g.e23, g.e25, g.e26, g.e04, g.e34, g.e45, g.e46, g.e03, g.e05, g.e06, g.e35, g.e36, g.e56⟩)) (fastEvalSlot105PN sd ⟨g.e12, g.e14, g.e01, g.e15, g.e13, g.e16, g.e24, g.e02, g.e25, g.e23, g.e26, g.e04, g.e45, g.e34, g.e46, g.e05, g.e03, g.e06, g.e35, g.e56, g.e36⟩)) (fastEvalSlot105PN sd ⟨g.e12, g.e14, g.e01, g.e16, g.e13, g.e15, g.e24, g.e02, g.e26, g.e23, g.e25, g.e04, g.e46, g.e34, g.e45, g.e06, g.e03, g.e05, g.e36, g.e56, g.e35⟩)) (fastEvalSlot105PN sd ⟨g.e12, g.e15, g.e01, g.e13, g.e14, g.e16, g.e25, g.e02, g.e23, g.e24, g.e26, g.e05, g.e35, g.e45, g.e56, g.e03, g.e04, g.e06, g.e34, g.e36, g.e46⟩)) (fastEvalSlot105PN sd ⟨g.e12, g.e15, g.e01, g.e14, g.e13, g.e16, g.e25, g.e02, g.e24, g.e23, g.e26, g.e05, g.e45, g.e35, g.e56, g.e04, g.e03, g.e06, g.e34, g.e46, g.e36⟩)) (fastEvalSlot105PN sd ⟨g.e12, g.e15, g.e01, g.e16, g.e13, g.e14, g.e25, g.e02, g.e26, g.e23, g.e24, g.e05, g.e56, g.e35, g.e45, g.e06, g.e03, g.e04, g.e36, g.e46, g.e34⟩)) (fastEvalSlot105PN sd ⟨g.e12, g.e16, g.e01, g.e13, g.e14, g.e15, g.e26, g.e02, g.e23, g.e24, g.e25, g.e06, g.e36, g.e46, g.e56, g.e03, g.e04, g.e05, g.e34, g.e35, g.e45⟩)) (fastEvalSlot105PN sd ⟨g.e12, g.e16, g.e01, g.e14, g.e13, g.e15, g.e26, g.e02, g.e24, g.e23, g.e25, g.e06, g.e46, g.e36, g.e56, g.e04, g.e03, g.e05, g.e34, g.e45, g.e35⟩)) (fastEvalSlot105PN sd ⟨g.e12, g.e16, g.e01, g.e15, g.e13, g.e14, g.e26, g.e02, g.e25, g.e23, g.e24, g.e06, g.e56, g.e36, g.e46, g.e05, g.e03, g.e04, g.e35, g.e45, g.e34⟩)) (fastEvalSlot105PN sd ⟨g.e13, g.e14, g.e01, g.e12, g.e15, g.e16, g.e34, g.e03, g.e23, g.e35, g.e36, g.e04, g.e24, g.e45, g.e46, g.e02, g.e05, g.e06, g.e25, g.e26, g.e56⟩)) (fastEvalSlot105PN sd ⟨g.e13, g.e14, g.e01, g.e15, g.e12, g.e16, g.e34, g.e03, g.e35, g.e23, g.e36, g.e04, g.e45, g.e24, g.e46, g.e05, g.e02, g.e06, g.e25, g.e56, g.e26⟩)) (fastEvalSlot105PN sd ⟨g.e13, g.e14, g.e01, g.e16, g.e12, g.e15, g.e34, g.e03, g.e36, g.e23, g.e35, g.e04, g.e46, g.e24, g.e45, g.e06, g.e02, g.e05, g.e26, g.e56, g.e25⟩)
def fastSum105DirectPN_c4 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot105PN sd ⟨g.e13, g.e15, g.e01, g.e12, g.e14, g.e16, g.e35, g.e03, g.e23, g.e34, g.e36, g.e05, g.e25, g.e45, g.e56, g.e02, g.e04, g.e06, g.e24, g.e26, g.e46⟩)) (fastEvalSlot105PN sd ⟨g.e13, g.e15, g.e01, g.e14, g.e12, g.e16, g.e35, g.e03, g.e34, g.e23, g.e36, g.e05, g.e45, g.e25, g.e56, g.e04, g.e02, g.e06, g.e24, g.e46, g.e26⟩)) (fastEvalSlot105PN sd ⟨g.e13, g.e15, g.e01, g.e16, g.e12, g.e14, g.e35, g.e03, g.e36, g.e23, g.e34, g.e05, g.e56, g.e25, g.e45, g.e06, g.e02, g.e04, g.e26, g.e46, g.e24⟩)) (fastEvalSlot105PN sd ⟨g.e13, g.e16, g.e01, g.e12, g.e14, g.e15, g.e36, g.e03, g.e23, g.e34, g.e35, g.e06, g.e26, g.e46, g.e56, g.e02, g.e04, g.e05, g.e24, g.e25, g.e45⟩)) (fastEvalSlot105PN sd ⟨g.e13, g.e16, g.e01, g.e14, g.e12, g.e15, g.e36, g.e03, g.e34, g.e23, g.e35, g.e06, g.e46, g.e26, g.e56, g.e04, g.e02, g.e05, g.e24, g.e45, g.e25⟩)) (fastEvalSlot105PN sd ⟨g.e13, g.e16, g.e01, g.e15, g.e12, g.e14, g.e36, g.e03, g.e35, g.e23, g.e34, g.e06, g.e56, g.e26, g.e46, g.e05, g.e02, g.e04, g.e25, g.e45, g.e24⟩)) (fastEvalSlot105PN sd ⟨g.e14, g.e15, g.e01, g.e12, g.e13, g.e16, g.e45, g.e04, g.e24, g.e34, g.e46, g.e05, g.e25, g.e35, g.e56, g.e02, g.e03, g.e06, g.e23, g.e26, g.e36⟩)) (fastEvalSlot105PN sd ⟨g.e14, g.e15, g.e01, g.e13, g.e12, g.e16, g.e45, g.e04, g.e34, g.e24, g.e46, g.e05, g.e35, g.e25, g.e56, g.e03, g.e02, g.e06, g.e23, g.e36, g.e26⟩)) (fastEvalSlot105PN sd ⟨g.e14, g.e15, g.e01, g.e16, g.e12, g.e13, g.e45, g.e04, g.e46, g.e24, g.e34, g.e05, g.e56, g.e25, g.e35, g.e06, g.e02, g.e03, g.e26, g.e36, g.e23⟩)) (fastEvalSlot105PN sd ⟨g.e14, g.e16, g.e01, g.e12, g.e13, g.e15, g.e46, g.e04, g.e24, g.e34, g.e45, g.e06, g.e26, g.e36, g.e56, g.e02, g.e03, g.e05, g.e23, g.e25, g.e35⟩)) (fastEvalSlot105PN sd ⟨g.e14, g.e16, g.e01, g.e13, g.e12, g.e15, g.e46, g.e04, g.e34, g.e24, g.e45, g.e06, g.e36, g.e26, g.e56, g.e03, g.e02, g.e05, g.e23, g.e35, g.e25⟩)) (fastEvalSlot105PN sd ⟨g.e14, g.e16, g.e01, g.e15, g.e12, g.e13, g.e46, g.e04, g.e45, g.e24, g.e34, g.e06, g.e56, g.e26, g.e36, g.e05, g.e02, g.e03, g.e25, g.e35, g.e23⟩)) (fastEvalSlot105PN sd ⟨g.e15, g.e16, g.e01, g.e12, g.e13, g.e14, g.e56, g.e05, g.e25, g.e35, g.e45, g.e06, g.e26, g.e36, g.e46, g.e02, g.e03, g.e04, g.e23, g.e24, g.e34⟩)) (fastEvalSlot105PN sd ⟨g.e15, g.e16, g.e01, g.e13, g.e12, g.e14, g.e56, g.e05, g.e35, g.e25, g.e45, g.e06, g.e36, g.e26, g.e46, g.e03, g.e02, g.e04, g.e23, g.e34, g.e24⟩)) (fastEvalSlot105PN sd ⟨g.e15, g.e16, g.e01, g.e14, g.e12, g.e13, g.e56, g.e05, g.e45, g.e25, g.e35, g.e06, g.e46, g.e26, g.e36, g.e04, g.e02, g.e03, g.e24, g.e34, g.e23⟩)
def fastSum105DirectPN_c5 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot105PN sd ⟨g.e23, g.e24, g.e02, g.e12, g.e25, g.e26, g.e34, g.e03, g.e13, g.e35, g.e36, g.e04, g.e14, g.e45, g.e46, g.e01, g.e05, g.e06, g.e15, g.e16, g.e56⟩)) (fastEvalSlot105PN sd ⟨g.e23, g.e24, g.e02, g.e25, g.e12, g.e26, g.e34, g.e03, g.e35, g.e13, g.e36, g.e04, g.e45, g.e14, g.e46, g.e05, g.e01, g.e06, g.e15, g.e56, g.e16⟩)) (fastEvalSlot105PN sd ⟨g.e23, g.e24, g.e02, g.e26, g.e12, g.e25, g.e34, g.e03, g.e36, g.e13, g.e35, g.e04, g.e46, g.e14, g.e45, g.e06, g.e01, g.e05, g.e16, g.e56, g.e15⟩)) (fastEvalSlot105PN sd ⟨g.e23, g.e25, g.e02, g.e12, g.e24, g.e26, g.e35, g.e03, g.e13, g.e34, g.e36, g.e05, g.e15, g.e45, g.e56, g.e01, g.e04, g.e06, g.e14, g.e16, g.e46⟩)) (fastEvalSlot105PN sd ⟨g.e23, g.e25, g.e02, g.e24, g.e12, g.e26, g.e35, g.e03, g.e34, g.e13, g.e36, g.e05, g.e45, g.e15, g.e56, g.e04, g.e01, g.e06, g.e14, g.e46, g.e16⟩)) (fastEvalSlot105PN sd ⟨g.e23, g.e25, g.e02, g.e26, g.e12, g.e24, g.e35, g.e03, g.e36, g.e13, g.e34, g.e05, g.e56, g.e15, g.e45, g.e06, g.e01, g.e04, g.e16, g.e46, g.e14⟩)) (fastEvalSlot105PN sd ⟨g.e23, g.e26, g.e02, g.e12, g.e24, g.e25, g.e36, g.e03, g.e13, g.e34, g.e35, g.e06, g.e16, g.e46, g.e56, g.e01, g.e04, g.e05, g.e14, g.e15, g.e45⟩)) (fastEvalSlot105PN sd ⟨g.e23, g.e26, g.e02, g.e24, g.e12, g.e25, g.e36, g.e03, g.e34, g.e13, g.e35, g.e06, g.e46, g.e16, g.e56, g.e04, g.e01, g.e05, g.e14, g.e45, g.e15⟩)) (fastEvalSlot105PN sd ⟨g.e23, g.e26, g.e02, g.e25, g.e12, g.e24, g.e36, g.e03, g.e35, g.e13, g.e34, g.e06, g.e56, g.e16, g.e46, g.e05, g.e01, g.e04, g.e15, g.e45, g.e14⟩)) (fastEvalSlot105PN sd ⟨g.e24, g.e25, g.e02, g.e12, g.e23, g.e26, g.e45, g.e04, g.e14, g.e34, g.e46, g.e05, g.e15, g.e35, g.e56, g.e01, g.e03, g.e06, g.e13, g.e16, g.e36⟩)) (fastEvalSlot105PN sd ⟨g.e24, g.e25, g.e02, g.e23, g.e12, g.e26, g.e45, g.e04, g.e34, g.e14, g.e46, g.e05, g.e35, g.e15, g.e56, g.e03, g.e01, g.e06, g.e13, g.e36, g.e16⟩)) (fastEvalSlot105PN sd ⟨g.e24, g.e25, g.e02, g.e26, g.e12, g.e23, g.e45, g.e04, g.e46, g.e14, g.e34, g.e05, g.e56, g.e15, g.e35, g.e06, g.e01, g.e03, g.e16, g.e36, g.e13⟩)) (fastEvalSlot105PN sd ⟨g.e24, g.e26, g.e02, g.e12, g.e23, g.e25, g.e46, g.e04, g.e14, g.e34, g.e45, g.e06, g.e16, g.e36, g.e56, g.e01, g.e03, g.e05, g.e13, g.e15, g.e35⟩)) (fastEvalSlot105PN sd ⟨g.e24, g.e26, g.e02, g.e23, g.e12, g.e25, g.e46, g.e04, g.e34, g.e14, g.e45, g.e06, g.e36, g.e16, g.e56, g.e03, g.e01, g.e05, g.e13, g.e35, g.e15⟩)) (fastEvalSlot105PN sd ⟨g.e24, g.e26, g.e02, g.e25, g.e12, g.e23, g.e46, g.e04, g.e45, g.e14, g.e34, g.e06, g.e56, g.e16, g.e36, g.e05, g.e01, g.e03, g.e15, g.e35, g.e13⟩)
def fastSum105DirectPN_c6 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot105PN sd ⟨g.e25, g.e26, g.e02, g.e12, g.e23, g.e24, g.e56, g.e05, g.e15, g.e35, g.e45, g.e06, g.e16, g.e36, g.e46, g.e01, g.e03, g.e04, g.e13, g.e14, g.e34⟩)) (fastEvalSlot105PN sd ⟨g.e25, g.e26, g.e02, g.e23, g.e12, g.e24, g.e56, g.e05, g.e35, g.e15, g.e45, g.e06, g.e36, g.e16, g.e46, g.e03, g.e01, g.e04, g.e13, g.e34, g.e14⟩)) (fastEvalSlot105PN sd ⟨g.e25, g.e26, g.e02, g.e24, g.e12, g.e23, g.e56, g.e05, g.e45, g.e15, g.e35, g.e06, g.e46, g.e16, g.e36, g.e04, g.e01, g.e03, g.e14, g.e34, g.e13⟩)) (fastEvalSlot105PN sd ⟨g.e34, g.e35, g.e03, g.e13, g.e23, g.e36, g.e45, g.e04, g.e14, g.e24, g.e46, g.e05, g.e15, g.e25, g.e56, g.e01, g.e02, g.e06, g.e12, g.e16, g.e26⟩)) (fastEvalSlot105PN sd ⟨g.e34, g.e35, g.e03, g.e23, g.e13, g.e36, g.e45, g.e04, g.e24, g.e14, g.e46, g.e05, g.e25, g.e15, g.e56, g.e02, g.e01, g.e06, g.e12, g.e26, g.e16⟩)) (fastEvalSlot105PN sd ⟨g.e34, g.e35, g.e03, g.e36, g.e13, g.e23, g.e45, g.e04, g.e46, g.e14, g.e24, g.e05, g.e56, g.e15, g.e25, g.e06, g.e01, g.e02, g.e16, g.e26, g.e12⟩)) (fastEvalSlot105PN sd ⟨g.e34, g.e36, g.e03, g.e13, g.e23, g.e35, g.e46, g.e04, g.e14, g.e24, g.e45, g.e06, g.e16, g.e26, g.e56, g.e01, g.e02, g.e05, g.e12, g.e15, g.e25⟩)) (fastEvalSlot105PN sd ⟨g.e34, g.e36, g.e03, g.e23, g.e13, g.e35, g.e46, g.e04, g.e24, g.e14, g.e45, g.e06, g.e26, g.e16, g.e56, g.e02, g.e01, g.e05, g.e12, g.e25, g.e15⟩)) (fastEvalSlot105PN sd ⟨g.e34, g.e36, g.e03, g.e35, g.e13, g.e23, g.e46, g.e04, g.e45, g.e14, g.e24, g.e06, g.e56, g.e16, g.e26, g.e05, g.e01, g.e02, g.e15, g.e25, g.e12⟩)) (fastEvalSlot105PN sd ⟨g.e35, g.e36, g.e03, g.e13, g.e23, g.e34, g.e56, g.e05, g.e15, g.e25, g.e45, g.e06, g.e16, g.e26, g.e46, g.e01, g.e02, g.e04, g.e12, g.e14, g.e24⟩)) (fastEvalSlot105PN sd ⟨g.e35, g.e36, g.e03, g.e23, g.e13, g.e34, g.e56, g.e05, g.e25, g.e15, g.e45, g.e06, g.e26, g.e16, g.e46, g.e02, g.e01, g.e04, g.e12, g.e24, g.e14⟩)) (fastEvalSlot105PN sd ⟨g.e35, g.e36, g.e03, g.e34, g.e13, g.e23, g.e56, g.e05, g.e45, g.e15, g.e25, g.e06, g.e46, g.e16, g.e26, g.e04, g.e01, g.e02, g.e14, g.e24, g.e12⟩)) (fastEvalSlot105PN sd ⟨g.e45, g.e46, g.e04, g.e14, g.e24, g.e34, g.e56, g.e05, g.e15, g.e25, g.e35, g.e06, g.e16, g.e26, g.e36, g.e01, g.e02, g.e03, g.e12, g.e13, g.e23⟩)) (fastEvalSlot105PN sd ⟨g.e45, g.e46, g.e04, g.e24, g.e14, g.e34, g.e56, g.e05, g.e25, g.e15, g.e35, g.e06, g.e26, g.e16, g.e36, g.e02, g.e01, g.e03, g.e12, g.e23, g.e13⟩)) (fastEvalSlot105PN sd ⟨g.e45, g.e46, g.e04, g.e34, g.e14, g.e24, g.e56, g.e05, g.e35, g.e15, g.e25, g.e06, g.e36, g.e16, g.e26, g.e03, g.e01, g.e02, g.e13, g.e23, g.e12⟩)
def fastSum105DirectPN (sd : SliceData7) (g : Graph7) : PN := PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (fastSum105DirectPN_c0 sd g) (fastSum105DirectPN_c1 sd g)) (fastSum105DirectPN_c2 sd g)) (fastSum105DirectPN_c3 sd g)) (fastSum105DirectPN_c4 sd g)) (fastSum105DirectPN_c5 sd g)) (fastSum105DirectPN_c6 sd g)

def fastSum210DirectPN_c0 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot210PN sd ⟨g.e01, g.e04, g.e05, g.e02, g.e03, g.e06, g.e14, g.e15, g.e12, g.e13, g.e16, g.e45, g.e24, g.e34, g.e46, g.e25, g.e35, g.e56, g.e23, g.e26, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e01, g.e03, g.e05, g.e02, g.e04, g.e06, g.e13, g.e15, g.e12, g.e14, g.e16, g.e35, g.e23, g.e34, g.e36, g.e25, g.e45, g.e56, g.e24, g.e26, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e01, g.e03, g.e04, g.e02, g.e05, g.e06, g.e13, g.e14, g.e12, g.e15, g.e16, g.e34, g.e23, g.e35, g.e36, g.e24, g.e45, g.e46, g.e25, g.e26, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e01, g.e03, g.e04, g.e02, g.e06, g.e05, g.e13, g.e14, g.e12, g.e16, g.e15, g.e34, g.e23, g.e36, g.e35, g.e24, g.e46, g.e45, g.e26, g.e25, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e01, g.e02, g.e05, g.e03, g.e04, g.e06, g.e12, g.e15, g.e13, g.e14, g.e16, g.e25, g.e23, g.e24, g.e26, g.e35, g.e45, g.e56, g.e34, g.e36, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e01, g.e02, g.e04, g.e03, g.e05, g.e06, g.e12, g.e14, g.e13, g.e15, g.e16, g.e24, g.e23, g.e25, g.e26, g.e34, g.e45, g.e46, g.e35, g.e36, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e01, g.e02, g.e04, g.e03, g.e06, g.e05, g.e12, g.e14, g.e13, g.e16, g.e15, g.e24, g.e23, g.e26, g.e25, g.e34, g.e46, g.e45, g.e36, g.e35, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e01, g.e02, g.e03, g.e04, g.e05, g.e06, g.e12, g.e13, g.e14, g.e15, g.e16, g.e23, g.e24, g.e25, g.e26, g.e34, g.e35, g.e36, g.e45, g.e46, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e01, g.e02, g.e03, g.e04, g.e06, g.e05, g.e12, g.e13, g.e14, g.e16, g.e15, g.e23, g.e24, g.e26, g.e25, g.e34, g.e36, g.e35, g.e46, g.e45, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e01, g.e02, g.e03, g.e05, g.e06, g.e04, g.e12, g.e13, g.e15, g.e16, g.e14, g.e23, g.e25, g.e26, g.e24, g.e35, g.e36, g.e34, g.e56, g.e45, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e02, g.e04, g.e05, g.e01, g.e03, g.e06, g.e24, g.e25, g.e12, g.e23, g.e26, g.e45, g.e14, g.e34, g.e46, g.e15, g.e35, g.e56, g.e13, g.e16, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e02, g.e03, g.e05, g.e01, g.e04, g.e06, g.e23, g.e25, g.e12, g.e24, g.e26, g.e35, g.e13, g.e34, g.e36, g.e15, g.e45, g.e56, g.e14, g.e16, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e02, g.e03, g.e04, g.e01, g.e05, g.e06, g.e23, g.e24, g.e12, g.e25, g.e26, g.e34, g.e13, g.e35, g.e36, g.e14, g.e45, g.e46, g.e15, g.e16, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e02, g.e03, g.e04, g.e01, g.e06, g.e05, g.e23, g.e24, g.e12, g.e26, g.e25, g.e34, g.e13, g.e36, g.e35, g.e14, g.e46, g.e45, g.e16, g.e15, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e02, g.e01, g.e05, g.e03, g.e04, g.e06, g.e12, g.e25, g.e23, g.e24, g.e26, g.e15, g.e13, g.e14, g.e16, g.e35, g.e45, g.e56, g.e34, g.e36, g.e46⟩)
def fastSum210DirectPN_c1 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot210PN sd ⟨g.e02, g.e01, g.e04, g.e03, g.e05, g.e06, g.e12, g.e24, g.e23, g.e25, g.e26, g.e14, g.e13, g.e15, g.e16, g.e34, g.e45, g.e46, g.e35, g.e36, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e02, g.e01, g.e04, g.e03, g.e06, g.e05, g.e12, g.e24, g.e23, g.e26, g.e25, g.e14, g.e13, g.e16, g.e15, g.e34, g.e46, g.e45, g.e36, g.e35, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e02, g.e01, g.e03, g.e04, g.e05, g.e06, g.e12, g.e23, g.e24, g.e25, g.e26, g.e13, g.e14, g.e15, g.e16, g.e34, g.e35, g.e36, g.e45, g.e46, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e02, g.e01, g.e03, g.e04, g.e06, g.e05, g.e12, g.e23, g.e24, g.e26, g.e25, g.e13, g.e14, g.e16, g.e15, g.e34, g.e36, g.e35, g.e46, g.e45, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e02, g.e01, g.e03, g.e05, g.e06, g.e04, g.e12, g.e23, g.e25, g.e26, g.e24, g.e13, g.e15, g.e16, g.e14, g.e35, g.e36, g.e34, g.e56, g.e45, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e03, g.e04, g.e05, g.e01, g.e02, g.e06, g.e34, g.e35, g.e13, g.e23, g.e36, g.e45, g.e14, g.e24, g.e46, g.e15, g.e25, g.e56, g.e12, g.e16, g.e26⟩)) (fastEvalSlot210PN sd ⟨g.e03, g.e02, g.e05, g.e01, g.e04, g.e06, g.e23, g.e35, g.e13, g.e34, g.e36, g.e25, g.e12, g.e24, g.e26, g.e15, g.e45, g.e56, g.e14, g.e16, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e03, g.e02, g.e04, g.e01, g.e05, g.e06, g.e23, g.e34, g.e13, g.e35, g.e36, g.e24, g.e12, g.e25, g.e26, g.e14, g.e45, g.e46, g.e15, g.e16, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e03, g.e02, g.e04, g.e01, g.e06, g.e05, g.e23, g.e34, g.e13, g.e36, g.e35, g.e24, g.e12, g.e26, g.e25, g.e14, g.e46, g.e45, g.e16, g.e15, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e03, g.e01, g.e05, g.e02, g.e04, g.e06, g.e13, g.e35, g.e23, g.e34, g.e36, g.e15, g.e12, g.e14, g.e16, g.e25, g.e45, g.e56, g.e24, g.e26, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e03, g.e01, g.e04, g.e02, g.e05, g.e06, g.e13, g.e34, g.e23, g.e35, g.e36, g.e14, g.e12, g.e15, g.e16, g.e24, g.e45, g.e46, g.e25, g.e26, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e03, g.e01, g.e04, g.e02, g.e06, g.e05, g.e13, g.e34, g.e23, g.e36, g.e35, g.e14, g.e12, g.e16, g.e15, g.e24, g.e46, g.e45, g.e26, g.e25, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e03, g.e01, g.e02, g.e04, g.e05, g.e06, g.e13, g.e23, g.e34, g.e35, g.e36, g.e12, g.e14, g.e15, g.e16, g.e24, g.e25, g.e26, g.e45, g.e46, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e03, g.e01, g.e02, g.e04, g.e06, g.e05, g.e13, g.e23, g.e34, g.e36, g.e35, g.e12, g.e14, g.e16, g.e15, g.e24, g.e26, g.e25, g.e46, g.e45, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e03, g.e01, g.e02, g.e05, g.e06, g.e04, g.e13, g.e23, g.e35, g.e36, g.e34, g.e12, g.e15, g.e16, g.e14, g.e25, g.e26, g.e24, g.e56, g.e45, g.e46⟩)
def fastSum210DirectPN_c2 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot210PN sd ⟨g.e04, g.e03, g.e05, g.e01, g.e02, g.e06, g.e34, g.e45, g.e14, g.e24, g.e46, g.e35, g.e13, g.e23, g.e36, g.e15, g.e25, g.e56, g.e12, g.e16, g.e26⟩)) (fastEvalSlot210PN sd ⟨g.e04, g.e02, g.e05, g.e01, g.e03, g.e06, g.e24, g.e45, g.e14, g.e34, g.e46, g.e25, g.e12, g.e23, g.e26, g.e15, g.e35, g.e56, g.e13, g.e16, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e04, g.e02, g.e03, g.e01, g.e05, g.e06, g.e24, g.e34, g.e14, g.e45, g.e46, g.e23, g.e12, g.e25, g.e26, g.e13, g.e35, g.e36, g.e15, g.e16, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e04, g.e02, g.e03, g.e01, g.e06, g.e05, g.e24, g.e34, g.e14, g.e46, g.e45, g.e23, g.e12, g.e26, g.e25, g.e13, g.e36, g.e35, g.e16, g.e15, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e04, g.e01, g.e05, g.e02, g.e03, g.e06, g.e14, g.e45, g.e24, g.e34, g.e46, g.e15, g.e12, g.e13, g.e16, g.e25, g.e35, g.e56, g.e23, g.e26, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e04, g.e01, g.e03, g.e02, g.e05, g.e06, g.e14, g.e34, g.e24, g.e45, g.e46, g.e13, g.e12, g.e15, g.e16, g.e23, g.e35, g.e36, g.e25, g.e26, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e04, g.e01, g.e03, g.e02, g.e06, g.e05, g.e14, g.e34, g.e24, g.e46, g.e45, g.e13, g.e12, g.e16, g.e15, g.e23, g.e36, g.e35, g.e26, g.e25, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e04, g.e01, g.e02, g.e03, g.e05, g.e06, g.e14, g.e24, g.e34, g.e45, g.e46, g.e12, g.e13, g.e15, g.e16, g.e23, g.e25, g.e26, g.e35, g.e36, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e04, g.e01, g.e02, g.e03, g.e06, g.e05, g.e14, g.e24, g.e34, g.e46, g.e45, g.e12, g.e13, g.e16, g.e15, g.e23, g.e26, g.e25, g.e36, g.e35, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e04, g.e01, g.e02, g.e05, g.e06, g.e03, g.e14, g.e24, g.e45, g.e46, g.e34, g.e12, g.e15, g.e16, g.e13, g.e25, g.e26, g.e23, g.e56, g.e35, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e05, g.e03, g.e04, g.e01, g.e02, g.e06, g.e35, g.e45, g.e15, g.e25, g.e56, g.e34, g.e13, g.e23, g.e36, g.e14, g.e24, g.e46, g.e12, g.e16, g.e26⟩)) (fastEvalSlot210PN sd ⟨g.e05, g.e02, g.e04, g.e01, g.e03, g.e06, g.e25, g.e45, g.e15, g.e35, g.e56, g.e24, g.e12, g.e23, g.e26, g.e14, g.e34, g.e46, g.e13, g.e16, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e05, g.e02, g.e03, g.e01, g.e04, g.e06, g.e25, g.e35, g.e15, g.e45, g.e56, g.e23, g.e12, g.e24, g.e26, g.e13, g.e34, g.e36, g.e14, g.e16, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e05, g.e02, g.e03, g.e01, g.e06, g.e04, g.e25, g.e35, g.e15, g.e56, g.e45, g.e23, g.e12, g.e26, g.e24, g.e13, g.e36, g.e34, g.e16, g.e14, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e05, g.e01, g.e04, g.e02, g.e03, g.e06, g.e15, g.e45, g.e25, g.e35, g.e56, g.e14, g.e12, g.e13, g.e16, g.e24, g.e34, g.e46, g.e23, g.e26, g.e36⟩)
def fastSum210DirectPN_c3 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot210PN sd ⟨g.e05, g.e01, g.e03, g.e02, g.e04, g.e06, g.e15, g.e35, g.e25, g.e45, g.e56, g.e13, g.e12, g.e14, g.e16, g.e23, g.e34, g.e36, g.e24, g.e26, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e05, g.e01, g.e03, g.e02, g.e06, g.e04, g.e15, g.e35, g.e25, g.e56, g.e45, g.e13, g.e12, g.e16, g.e14, g.e23, g.e36, g.e34, g.e26, g.e24, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e05, g.e01, g.e02, g.e03, g.e04, g.e06, g.e15, g.e25, g.e35, g.e45, g.e56, g.e12, g.e13, g.e14, g.e16, g.e23, g.e24, g.e26, g.e34, g.e36, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e05, g.e01, g.e02, g.e03, g.e06, g.e04, g.e15, g.e25, g.e35, g.e56, g.e45, g.e12, g.e13, g.e16, g.e14, g.e23, g.e26, g.e24, g.e36, g.e34, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e05, g.e01, g.e02, g.e04, g.e06, g.e03, g.e15, g.e25, g.e45, g.e56, g.e35, g.e12, g.e14, g.e16, g.e13, g.e24, g.e26, g.e23, g.e46, g.e34, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e06, g.e03, g.e04, g.e01, g.e02, g.e05, g.e36, g.e46, g.e16, g.e26, g.e56, g.e34, g.e13, g.e23, g.e35, g.e14, g.e24, g.e45, g.e12, g.e15, g.e25⟩)) (fastEvalSlot210PN sd ⟨g.e06, g.e02, g.e04, g.e01, g.e03, g.e05, g.e26, g.e46, g.e16, g.e36, g.e56, g.e24, g.e12, g.e23, g.e25, g.e14, g.e34, g.e45, g.e13, g.e15, g.e35⟩)) (fastEvalSlot210PN sd ⟨g.e06, g.e02, g.e03, g.e01, g.e04, g.e05, g.e26, g.e36, g.e16, g.e46, g.e56, g.e23, g.e12, g.e24, g.e25, g.e13, g.e34, g.e35, g.e14, g.e15, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e06, g.e02, g.e03, g.e01, g.e05, g.e04, g.e26, g.e36, g.e16, g.e56, g.e46, g.e23, g.e12, g.e25, g.e24, g.e13, g.e35, g.e34, g.e15, g.e14, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e06, g.e01, g.e04, g.e02, g.e03, g.e05, g.e16, g.e46, g.e26, g.e36, g.e56, g.e14, g.e12, g.e13, g.e15, g.e24, g.e34, g.e45, g.e23, g.e25, g.e35⟩)) (fastEvalSlot210PN sd ⟨g.e06, g.e01, g.e03, g.e02, g.e04, g.e05, g.e16, g.e36, g.e26, g.e46, g.e56, g.e13, g.e12, g.e14, g.e15, g.e23, g.e34, g.e35, g.e24, g.e25, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e06, g.e01, g.e03, g.e02, g.e05, g.e04, g.e16, g.e36, g.e26, g.e56, g.e46, g.e13, g.e12, g.e15, g.e14, g.e23, g.e35, g.e34, g.e25, g.e24, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e06, g.e01, g.e02, g.e03, g.e04, g.e05, g.e16, g.e26, g.e36, g.e46, g.e56, g.e12, g.e13, g.e14, g.e15, g.e23, g.e24, g.e25, g.e34, g.e35, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e06, g.e01, g.e02, g.e03, g.e05, g.e04, g.e16, g.e26, g.e36, g.e56, g.e46, g.e12, g.e13, g.e15, g.e14, g.e23, g.e25, g.e24, g.e35, g.e34, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e06, g.e01, g.e02, g.e04, g.e05, g.e03, g.e16, g.e26, g.e46, g.e56, g.e36, g.e12, g.e14, g.e15, g.e13, g.e24, g.e25, g.e23, g.e45, g.e34, g.e35⟩)
def fastSum210DirectPN_c4 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot210PN sd ⟨g.e12, g.e14, g.e15, g.e01, g.e13, g.e16, g.e24, g.e25, g.e02, g.e23, g.e26, g.e45, g.e04, g.e34, g.e46, g.e05, g.e35, g.e56, g.e03, g.e06, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e12, g.e13, g.e15, g.e01, g.e14, g.e16, g.e23, g.e25, g.e02, g.e24, g.e26, g.e35, g.e03, g.e34, g.e36, g.e05, g.e45, g.e56, g.e04, g.e06, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e12, g.e13, g.e14, g.e01, g.e15, g.e16, g.e23, g.e24, g.e02, g.e25, g.e26, g.e34, g.e03, g.e35, g.e36, g.e04, g.e45, g.e46, g.e05, g.e06, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e12, g.e13, g.e14, g.e01, g.e16, g.e15, g.e23, g.e24, g.e02, g.e26, g.e25, g.e34, g.e03, g.e36, g.e35, g.e04, g.e46, g.e45, g.e06, g.e05, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e12, g.e01, g.e15, g.e13, g.e14, g.e16, g.e02, g.e25, g.e23, g.e24, g.e26, g.e05, g.e03, g.e04, g.e06, g.e35, g.e45, g.e56, g.e34, g.e36, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e12, g.e01, g.e14, g.e13, g.e15, g.e16, g.e02, g.e24, g.e23, g.e25, g.e26, g.e04, g.e03, g.e05, g.e06, g.e34, g.e45, g.e46, g.e35, g.e36, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e12, g.e01, g.e14, g.e13, g.e16, g.e15, g.e02, g.e24, g.e23, g.e26, g.e25, g.e04, g.e03, g.e06, g.e05, g.e34, g.e46, g.e45, g.e36, g.e35, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e12, g.e01, g.e13, g.e14, g.e15, g.e16, g.e02, g.e23, g.e24, g.e25, g.e26, g.e03, g.e04, g.e05, g.e06, g.e34, g.e35, g.e36, g.e45, g.e46, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e12, g.e01, g.e13, g.e14, g.e16, g.e15, g.e02, g.e23, g.e24, g.e26, g.e25, g.e03, g.e04, g.e06, g.e05, g.e34, g.e36, g.e35, g.e46, g.e45, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e12, g.e01, g.e13, g.e15, g.e16, g.e14, g.e02, g.e23, g.e25, g.e26, g.e24, g.e03, g.e05, g.e06, g.e04, g.e35, g.e36, g.e34, g.e56, g.e45, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e13, g.e14, g.e15, g.e01, g.e12, g.e16, g.e34, g.e35, g.e03, g.e23, g.e36, g.e45, g.e04, g.e24, g.e46, g.e05, g.e25, g.e56, g.e02, g.e06, g.e26⟩)) (fastEvalSlot210PN sd ⟨g.e13, g.e12, g.e15, g.e01, g.e14, g.e16, g.e23, g.e35, g.e03, g.e34, g.e36, g.e25, g.e02, g.e24, g.e26, g.e05, g.e45, g.e56, g.e04, g.e06, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e13, g.e12, g.e14, g.e01, g.e15, g.e16, g.e23, g.e34, g.e03, g.e35, g.e36, g.e24, g.e02, g.e25, g.e26, g.e04, g.e45, g.e46, g.e05, g.e06, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e13, g.e12, g.e14, g.e01, g.e16, g.e15, g.e23, g.e34, g.e03, g.e36, g.e35, g.e24, g.e02, g.e26, g.e25, g.e04, g.e46, g.e45, g.e06, g.e05, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e13, g.e01, g.e15, g.e12, g.e14, g.e16, g.e03, g.e35, g.e23, g.e34, g.e36, g.e05, g.e02, g.e04, g.e06, g.e25, g.e45, g.e56, g.e24, g.e26, g.e46⟩)
def fastSum210DirectPN_c5 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot210PN sd ⟨g.e13, g.e01, g.e14, g.e12, g.e15, g.e16, g.e03, g.e34, g.e23, g.e35, g.e36, g.e04, g.e02, g.e05, g.e06, g.e24, g.e45, g.e46, g.e25, g.e26, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e13, g.e01, g.e14, g.e12, g.e16, g.e15, g.e03, g.e34, g.e23, g.e36, g.e35, g.e04, g.e02, g.e06, g.e05, g.e24, g.e46, g.e45, g.e26, g.e25, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e13, g.e01, g.e12, g.e14, g.e15, g.e16, g.e03, g.e23, g.e34, g.e35, g.e36, g.e02, g.e04, g.e05, g.e06, g.e24, g.e25, g.e26, g.e45, g.e46, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e13, g.e01, g.e12, g.e14, g.e16, g.e15, g.e03, g.e23, g.e34, g.e36, g.e35, g.e02, g.e04, g.e06, g.e05, g.e24, g.e26, g.e25, g.e46, g.e45, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e13, g.e01, g.e12, g.e15, g.e16, g.e14, g.e03, g.e23, g.e35, g.e36, g.e34, g.e02, g.e05, g.e06, g.e04, g.e25, g.e26, g.e24, g.e56, g.e45, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e14, g.e13, g.e15, g.e01, g.e12, g.e16, g.e34, g.e45, g.e04, g.e24, g.e46, g.e35, g.e03, g.e23, g.e36, g.e05, g.e25, g.e56, g.e02, g.e06, g.e26⟩)) (fastEvalSlot210PN sd ⟨g.e14, g.e12, g.e15, g.e01, g.e13, g.e16, g.e24, g.e45, g.e04, g.e34, g.e46, g.e25, g.e02, g.e23, g.e26, g.e05, g.e35, g.e56, g.e03, g.e06, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e14, g.e12, g.e13, g.e01, g.e15, g.e16, g.e24, g.e34, g.e04, g.e45, g.e46, g.e23, g.e02, g.e25, g.e26, g.e03, g.e35, g.e36, g.e05, g.e06, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e14, g.e12, g.e13, g.e01, g.e16, g.e15, g.e24, g.e34, g.e04, g.e46, g.e45, g.e23, g.e02, g.e26, g.e25, g.e03, g.e36, g.e35, g.e06, g.e05, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e14, g.e01, g.e15, g.e12, g.e13, g.e16, g.e04, g.e45, g.e24, g.e34, g.e46, g.e05, g.e02, g.e03, g.e06, g.e25, g.e35, g.e56, g.e23, g.e26, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e14, g.e01, g.e13, g.e12, g.e15, g.e16, g.e04, g.e34, g.e24, g.e45, g.e46, g.e03, g.e02, g.e05, g.e06, g.e23, g.e35, g.e36, g.e25, g.e26, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e14, g.e01, g.e13, g.e12, g.e16, g.e15, g.e04, g.e34, g.e24, g.e46, g.e45, g.e03, g.e02, g.e06, g.e05, g.e23, g.e36, g.e35, g.e26, g.e25, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e14, g.e01, g.e12, g.e13, g.e15, g.e16, g.e04, g.e24, g.e34, g.e45, g.e46, g.e02, g.e03, g.e05, g.e06, g.e23, g.e25, g.e26, g.e35, g.e36, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e14, g.e01, g.e12, g.e13, g.e16, g.e15, g.e04, g.e24, g.e34, g.e46, g.e45, g.e02, g.e03, g.e06, g.e05, g.e23, g.e26, g.e25, g.e36, g.e35, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e14, g.e01, g.e12, g.e15, g.e16, g.e13, g.e04, g.e24, g.e45, g.e46, g.e34, g.e02, g.e05, g.e06, g.e03, g.e25, g.e26, g.e23, g.e56, g.e35, g.e36⟩)
def fastSum210DirectPN_c6 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot210PN sd ⟨g.e15, g.e13, g.e14, g.e01, g.e12, g.e16, g.e35, g.e45, g.e05, g.e25, g.e56, g.e34, g.e03, g.e23, g.e36, g.e04, g.e24, g.e46, g.e02, g.e06, g.e26⟩)) (fastEvalSlot210PN sd ⟨g.e15, g.e12, g.e14, g.e01, g.e13, g.e16, g.e25, g.e45, g.e05, g.e35, g.e56, g.e24, g.e02, g.e23, g.e26, g.e04, g.e34, g.e46, g.e03, g.e06, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e15, g.e12, g.e13, g.e01, g.e14, g.e16, g.e25, g.e35, g.e05, g.e45, g.e56, g.e23, g.e02, g.e24, g.e26, g.e03, g.e34, g.e36, g.e04, g.e06, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e15, g.e12, g.e13, g.e01, g.e16, g.e14, g.e25, g.e35, g.e05, g.e56, g.e45, g.e23, g.e02, g.e26, g.e24, g.e03, g.e36, g.e34, g.e06, g.e04, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e15, g.e01, g.e14, g.e12, g.e13, g.e16, g.e05, g.e45, g.e25, g.e35, g.e56, g.e04, g.e02, g.e03, g.e06, g.e24, g.e34, g.e46, g.e23, g.e26, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e15, g.e01, g.e13, g.e12, g.e14, g.e16, g.e05, g.e35, g.e25, g.e45, g.e56, g.e03, g.e02, g.e04, g.e06, g.e23, g.e34, g.e36, g.e24, g.e26, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e15, g.e01, g.e13, g.e12, g.e16, g.e14, g.e05, g.e35, g.e25, g.e56, g.e45, g.e03, g.e02, g.e06, g.e04, g.e23, g.e36, g.e34, g.e26, g.e24, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e15, g.e01, g.e12, g.e13, g.e14, g.e16, g.e05, g.e25, g.e35, g.e45, g.e56, g.e02, g.e03, g.e04, g.e06, g.e23, g.e24, g.e26, g.e34, g.e36, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e15, g.e01, g.e12, g.e13, g.e16, g.e14, g.e05, g.e25, g.e35, g.e56, g.e45, g.e02, g.e03, g.e06, g.e04, g.e23, g.e26, g.e24, g.e36, g.e34, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e15, g.e01, g.e12, g.e14, g.e16, g.e13, g.e05, g.e25, g.e45, g.e56, g.e35, g.e02, g.e04, g.e06, g.e03, g.e24, g.e26, g.e23, g.e46, g.e34, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e16, g.e13, g.e14, g.e01, g.e12, g.e15, g.e36, g.e46, g.e06, g.e26, g.e56, g.e34, g.e03, g.e23, g.e35, g.e04, g.e24, g.e45, g.e02, g.e05, g.e25⟩)) (fastEvalSlot210PN sd ⟨g.e16, g.e12, g.e14, g.e01, g.e13, g.e15, g.e26, g.e46, g.e06, g.e36, g.e56, g.e24, g.e02, g.e23, g.e25, g.e04, g.e34, g.e45, g.e03, g.e05, g.e35⟩)) (fastEvalSlot210PN sd ⟨g.e16, g.e12, g.e13, g.e01, g.e14, g.e15, g.e26, g.e36, g.e06, g.e46, g.e56, g.e23, g.e02, g.e24, g.e25, g.e03, g.e34, g.e35, g.e04, g.e05, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e16, g.e12, g.e13, g.e01, g.e15, g.e14, g.e26, g.e36, g.e06, g.e56, g.e46, g.e23, g.e02, g.e25, g.e24, g.e03, g.e35, g.e34, g.e05, g.e04, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e16, g.e01, g.e14, g.e12, g.e13, g.e15, g.e06, g.e46, g.e26, g.e36, g.e56, g.e04, g.e02, g.e03, g.e05, g.e24, g.e34, g.e45, g.e23, g.e25, g.e35⟩)
def fastSum210DirectPN_c7 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot210PN sd ⟨g.e16, g.e01, g.e13, g.e12, g.e14, g.e15, g.e06, g.e36, g.e26, g.e46, g.e56, g.e03, g.e02, g.e04, g.e05, g.e23, g.e34, g.e35, g.e24, g.e25, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e16, g.e01, g.e13, g.e12, g.e15, g.e14, g.e06, g.e36, g.e26, g.e56, g.e46, g.e03, g.e02, g.e05, g.e04, g.e23, g.e35, g.e34, g.e25, g.e24, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e16, g.e01, g.e12, g.e13, g.e14, g.e15, g.e06, g.e26, g.e36, g.e46, g.e56, g.e02, g.e03, g.e04, g.e05, g.e23, g.e24, g.e25, g.e34, g.e35, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e16, g.e01, g.e12, g.e13, g.e15, g.e14, g.e06, g.e26, g.e36, g.e56, g.e46, g.e02, g.e03, g.e05, g.e04, g.e23, g.e25, g.e24, g.e35, g.e34, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e16, g.e01, g.e12, g.e14, g.e15, g.e13, g.e06, g.e26, g.e46, g.e56, g.e36, g.e02, g.e04, g.e05, g.e03, g.e24, g.e25, g.e23, g.e45, g.e34, g.e35⟩)) (fastEvalSlot210PN sd ⟨g.e23, g.e24, g.e25, g.e02, g.e12, g.e26, g.e34, g.e35, g.e03, g.e13, g.e36, g.e45, g.e04, g.e14, g.e46, g.e05, g.e15, g.e56, g.e01, g.e06, g.e16⟩)) (fastEvalSlot210PN sd ⟨g.e23, g.e12, g.e25, g.e02, g.e24, g.e26, g.e13, g.e35, g.e03, g.e34, g.e36, g.e15, g.e01, g.e14, g.e16, g.e05, g.e45, g.e56, g.e04, g.e06, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e23, g.e12, g.e24, g.e02, g.e25, g.e26, g.e13, g.e34, g.e03, g.e35, g.e36, g.e14, g.e01, g.e15, g.e16, g.e04, g.e45, g.e46, g.e05, g.e06, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e23, g.e12, g.e24, g.e02, g.e26, g.e25, g.e13, g.e34, g.e03, g.e36, g.e35, g.e14, g.e01, g.e16, g.e15, g.e04, g.e46, g.e45, g.e06, g.e05, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e23, g.e02, g.e25, g.e12, g.e24, g.e26, g.e03, g.e35, g.e13, g.e34, g.e36, g.e05, g.e01, g.e04, g.e06, g.e15, g.e45, g.e56, g.e14, g.e16, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e23, g.e02, g.e24, g.e12, g.e25, g.e26, g.e03, g.e34, g.e13, g.e35, g.e36, g.e04, g.e01, g.e05, g.e06, g.e14, g.e45, g.e46, g.e15, g.e16, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e23, g.e02, g.e24, g.e12, g.e26, g.e25, g.e03, g.e34, g.e13, g.e36, g.e35, g.e04, g.e01, g.e06, g.e05, g.e14, g.e46, g.e45, g.e16, g.e15, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e23, g.e02, g.e12, g.e24, g.e25, g.e26, g.e03, g.e13, g.e34, g.e35, g.e36, g.e01, g.e04, g.e05, g.e06, g.e14, g.e15, g.e16, g.e45, g.e46, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e23, g.e02, g.e12, g.e24, g.e26, g.e25, g.e03, g.e13, g.e34, g.e36, g.e35, g.e01, g.e04, g.e06, g.e05, g.e14, g.e16, g.e15, g.e46, g.e45, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e23, g.e02, g.e12, g.e25, g.e26, g.e24, g.e03, g.e13, g.e35, g.e36, g.e34, g.e01, g.e05, g.e06, g.e04, g.e15, g.e16, g.e14, g.e56, g.e45, g.e46⟩)
def fastSum210DirectPN_c8 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot210PN sd ⟨g.e24, g.e23, g.e25, g.e02, g.e12, g.e26, g.e34, g.e45, g.e04, g.e14, g.e46, g.e35, g.e03, g.e13, g.e36, g.e05, g.e15, g.e56, g.e01, g.e06, g.e16⟩)) (fastEvalSlot210PN sd ⟨g.e24, g.e12, g.e25, g.e02, g.e23, g.e26, g.e14, g.e45, g.e04, g.e34, g.e46, g.e15, g.e01, g.e13, g.e16, g.e05, g.e35, g.e56, g.e03, g.e06, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e24, g.e12, g.e23, g.e02, g.e25, g.e26, g.e14, g.e34, g.e04, g.e45, g.e46, g.e13, g.e01, g.e15, g.e16, g.e03, g.e35, g.e36, g.e05, g.e06, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e24, g.e12, g.e23, g.e02, g.e26, g.e25, g.e14, g.e34, g.e04, g.e46, g.e45, g.e13, g.e01, g.e16, g.e15, g.e03, g.e36, g.e35, g.e06, g.e05, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e24, g.e02, g.e25, g.e12, g.e23, g.e26, g.e04, g.e45, g.e14, g.e34, g.e46, g.e05, g.e01, g.e03, g.e06, g.e15, g.e35, g.e56, g.e13, g.e16, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e24, g.e02, g.e23, g.e12, g.e25, g.e26, g.e04, g.e34, g.e14, g.e45, g.e46, g.e03, g.e01, g.e05, g.e06, g.e13, g.e35, g.e36, g.e15, g.e16, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e24, g.e02, g.e23, g.e12, g.e26, g.e25, g.e04, g.e34, g.e14, g.e46, g.e45, g.e03, g.e01, g.e06, g.e05, g.e13, g.e36, g.e35, g.e16, g.e15, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e24, g.e02, g.e12, g.e23, g.e25, g.e26, g.e04, g.e14, g.e34, g.e45, g.e46, g.e01, g.e03, g.e05, g.e06, g.e13, g.e15, g.e16, g.e35, g.e36, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e24, g.e02, g.e12, g.e23, g.e26, g.e25, g.e04, g.e14, g.e34, g.e46, g.e45, g.e01, g.e03, g.e06, g.e05, g.e13, g.e16, g.e15, g.e36, g.e35, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e24, g.e02, g.e12, g.e25, g.e26, g.e23, g.e04, g.e14, g.e45, g.e46, g.e34, g.e01, g.e05, g.e06, g.e03, g.e15, g.e16, g.e13, g.e56, g.e35, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e25, g.e23, g.e24, g.e02, g.e12, g.e26, g.e35, g.e45, g.e05, g.e15, g.e56, g.e34, g.e03, g.e13, g.e36, g.e04, g.e14, g.e46, g.e01, g.e06, g.e16⟩)) (fastEvalSlot210PN sd ⟨g.e25, g.e12, g.e24, g.e02, g.e23, g.e26, g.e15, g.e45, g.e05, g.e35, g.e56, g.e14, g.e01, g.e13, g.e16, g.e04, g.e34, g.e46, g.e03, g.e06, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e25, g.e12, g.e23, g.e02, g.e24, g.e26, g.e15, g.e35, g.e05, g.e45, g.e56, g.e13, g.e01, g.e14, g.e16, g.e03, g.e34, g.e36, g.e04, g.e06, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e25, g.e12, g.e23, g.e02, g.e26, g.e24, g.e15, g.e35, g.e05, g.e56, g.e45, g.e13, g.e01, g.e16, g.e14, g.e03, g.e36, g.e34, g.e06, g.e04, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e25, g.e02, g.e24, g.e12, g.e23, g.e26, g.e05, g.e45, g.e15, g.e35, g.e56, g.e04, g.e01, g.e03, g.e06, g.e14, g.e34, g.e46, g.e13, g.e16, g.e36⟩)
def fastSum210DirectPN_c9 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot210PN sd ⟨g.e25, g.e02, g.e23, g.e12, g.e24, g.e26, g.e05, g.e35, g.e15, g.e45, g.e56, g.e03, g.e01, g.e04, g.e06, g.e13, g.e34, g.e36, g.e14, g.e16, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e25, g.e02, g.e23, g.e12, g.e26, g.e24, g.e05, g.e35, g.e15, g.e56, g.e45, g.e03, g.e01, g.e06, g.e04, g.e13, g.e36, g.e34, g.e16, g.e14, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e25, g.e02, g.e12, g.e23, g.e24, g.e26, g.e05, g.e15, g.e35, g.e45, g.e56, g.e01, g.e03, g.e04, g.e06, g.e13, g.e14, g.e16, g.e34, g.e36, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e25, g.e02, g.e12, g.e23, g.e26, g.e24, g.e05, g.e15, g.e35, g.e56, g.e45, g.e01, g.e03, g.e06, g.e04, g.e13, g.e16, g.e14, g.e36, g.e34, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e25, g.e02, g.e12, g.e24, g.e26, g.e23, g.e05, g.e15, g.e45, g.e56, g.e35, g.e01, g.e04, g.e06, g.e03, g.e14, g.e16, g.e13, g.e46, g.e34, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e26, g.e23, g.e24, g.e02, g.e12, g.e25, g.e36, g.e46, g.e06, g.e16, g.e56, g.e34, g.e03, g.e13, g.e35, g.e04, g.e14, g.e45, g.e01, g.e05, g.e15⟩)) (fastEvalSlot210PN sd ⟨g.e26, g.e12, g.e24, g.e02, g.e23, g.e25, g.e16, g.e46, g.e06, g.e36, g.e56, g.e14, g.e01, g.e13, g.e15, g.e04, g.e34, g.e45, g.e03, g.e05, g.e35⟩)) (fastEvalSlot210PN sd ⟨g.e26, g.e12, g.e23, g.e02, g.e24, g.e25, g.e16, g.e36, g.e06, g.e46, g.e56, g.e13, g.e01, g.e14, g.e15, g.e03, g.e34, g.e35, g.e04, g.e05, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e26, g.e12, g.e23, g.e02, g.e25, g.e24, g.e16, g.e36, g.e06, g.e56, g.e46, g.e13, g.e01, g.e15, g.e14, g.e03, g.e35, g.e34, g.e05, g.e04, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e26, g.e02, g.e24, g.e12, g.e23, g.e25, g.e06, g.e46, g.e16, g.e36, g.e56, g.e04, g.e01, g.e03, g.e05, g.e14, g.e34, g.e45, g.e13, g.e15, g.e35⟩)) (fastEvalSlot210PN sd ⟨g.e26, g.e02, g.e23, g.e12, g.e24, g.e25, g.e06, g.e36, g.e16, g.e46, g.e56, g.e03, g.e01, g.e04, g.e05, g.e13, g.e34, g.e35, g.e14, g.e15, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e26, g.e02, g.e23, g.e12, g.e25, g.e24, g.e06, g.e36, g.e16, g.e56, g.e46, g.e03, g.e01, g.e05, g.e04, g.e13, g.e35, g.e34, g.e15, g.e14, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e26, g.e02, g.e12, g.e23, g.e24, g.e25, g.e06, g.e16, g.e36, g.e46, g.e56, g.e01, g.e03, g.e04, g.e05, g.e13, g.e14, g.e15, g.e34, g.e35, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e26, g.e02, g.e12, g.e23, g.e25, g.e24, g.e06, g.e16, g.e36, g.e56, g.e46, g.e01, g.e03, g.e05, g.e04, g.e13, g.e15, g.e14, g.e35, g.e34, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e26, g.e02, g.e12, g.e24, g.e25, g.e23, g.e06, g.e16, g.e46, g.e56, g.e36, g.e01, g.e04, g.e05, g.e03, g.e14, g.e15, g.e13, g.e45, g.e34, g.e35⟩)
def fastSum210DirectPN_c10 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot210PN sd ⟨g.e34, g.e23, g.e35, g.e03, g.e13, g.e36, g.e24, g.e45, g.e04, g.e14, g.e46, g.e25, g.e02, g.e12, g.e26, g.e05, g.e15, g.e56, g.e01, g.e06, g.e16⟩)) (fastEvalSlot210PN sd ⟨g.e34, g.e13, g.e35, g.e03, g.e23, g.e36, g.e14, g.e45, g.e04, g.e24, g.e46, g.e15, g.e01, g.e12, g.e16, g.e05, g.e25, g.e56, g.e02, g.e06, g.e26⟩)) (fastEvalSlot210PN sd ⟨g.e34, g.e13, g.e23, g.e03, g.e35, g.e36, g.e14, g.e24, g.e04, g.e45, g.e46, g.e12, g.e01, g.e15, g.e16, g.e02, g.e25, g.e26, g.e05, g.e06, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e34, g.e13, g.e23, g.e03, g.e36, g.e35, g.e14, g.e24, g.e04, g.e46, g.e45, g.e12, g.e01, g.e16, g.e15, g.e02, g.e26, g.e25, g.e06, g.e05, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e34, g.e03, g.e35, g.e13, g.e23, g.e36, g.e04, g.e45, g.e14, g.e24, g.e46, g.e05, g.e01, g.e02, g.e06, g.e15, g.e25, g.e56, g.e12, g.e16, g.e26⟩)) (fastEvalSlot210PN sd ⟨g.e34, g.e03, g.e23, g.e13, g.e35, g.e36, g.e04, g.e24, g.e14, g.e45, g.e46, g.e02, g.e01, g.e05, g.e06, g.e12, g.e25, g.e26, g.e15, g.e16, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e34, g.e03, g.e23, g.e13, g.e36, g.e35, g.e04, g.e24, g.e14, g.e46, g.e45, g.e02, g.e01, g.e06, g.e05, g.e12, g.e26, g.e25, g.e16, g.e15, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e34, g.e03, g.e13, g.e23, g.e35, g.e36, g.e04, g.e14, g.e24, g.e45, g.e46, g.e01, g.e02, g.e05, g.e06, g.e12, g.e15, g.e16, g.e25, g.e26, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e34, g.e03, g.e13, g.e23, g.e36, g.e35, g.e04, g.e14, g.e24, g.e46, g.e45, g.e01, g.e02, g.e06, g.e05, g.e12, g.e16, g.e15, g.e26, g.e25, g.e56⟩)) (fastEvalSlot210PN sd ⟨g.e34, g.e03, g.e13, g.e35, g.e36, g.e23, g.e04, g.e14, g.e45, g.e46, g.e24, g.e01, g.e05, g.e06, g.e02, g.e15, g.e16, g.e12, g.e56, g.e25, g.e26⟩)) (fastEvalSlot210PN sd ⟨g.e35, g.e23, g.e34, g.e03, g.e13, g.e36, g.e25, g.e45, g.e05, g.e15, g.e56, g.e24, g.e02, g.e12, g.e26, g.e04, g.e14, g.e46, g.e01, g.e06, g.e16⟩)) (fastEvalSlot210PN sd ⟨g.e35, g.e13, g.e34, g.e03, g.e23, g.e36, g.e15, g.e45, g.e05, g.e25, g.e56, g.e14, g.e01, g.e12, g.e16, g.e04, g.e24, g.e46, g.e02, g.e06, g.e26⟩)) (fastEvalSlot210PN sd ⟨g.e35, g.e13, g.e23, g.e03, g.e34, g.e36, g.e15, g.e25, g.e05, g.e45, g.e56, g.e12, g.e01, g.e14, g.e16, g.e02, g.e24, g.e26, g.e04, g.e06, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e35, g.e13, g.e23, g.e03, g.e36, g.e34, g.e15, g.e25, g.e05, g.e56, g.e45, g.e12, g.e01, g.e16, g.e14, g.e02, g.e26, g.e24, g.e06, g.e04, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e35, g.e03, g.e34, g.e13, g.e23, g.e36, g.e05, g.e45, g.e15, g.e25, g.e56, g.e04, g.e01, g.e02, g.e06, g.e14, g.e24, g.e46, g.e12, g.e16, g.e26⟩)
def fastSum210DirectPN_c11 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot210PN sd ⟨g.e35, g.e03, g.e23, g.e13, g.e34, g.e36, g.e05, g.e25, g.e15, g.e45, g.e56, g.e02, g.e01, g.e04, g.e06, g.e12, g.e24, g.e26, g.e14, g.e16, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e35, g.e03, g.e23, g.e13, g.e36, g.e34, g.e05, g.e25, g.e15, g.e56, g.e45, g.e02, g.e01, g.e06, g.e04, g.e12, g.e26, g.e24, g.e16, g.e14, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e35, g.e03, g.e13, g.e23, g.e34, g.e36, g.e05, g.e15, g.e25, g.e45, g.e56, g.e01, g.e02, g.e04, g.e06, g.e12, g.e14, g.e16, g.e24, g.e26, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e35, g.e03, g.e13, g.e23, g.e36, g.e34, g.e05, g.e15, g.e25, g.e56, g.e45, g.e01, g.e02, g.e06, g.e04, g.e12, g.e16, g.e14, g.e26, g.e24, g.e46⟩)) (fastEvalSlot210PN sd ⟨g.e35, g.e03, g.e13, g.e34, g.e36, g.e23, g.e05, g.e15, g.e45, g.e56, g.e25, g.e01, g.e04, g.e06, g.e02, g.e14, g.e16, g.e12, g.e46, g.e24, g.e26⟩)) (fastEvalSlot210PN sd ⟨g.e36, g.e23, g.e34, g.e03, g.e13, g.e35, g.e26, g.e46, g.e06, g.e16, g.e56, g.e24, g.e02, g.e12, g.e25, g.e04, g.e14, g.e45, g.e01, g.e05, g.e15⟩)) (fastEvalSlot210PN sd ⟨g.e36, g.e13, g.e34, g.e03, g.e23, g.e35, g.e16, g.e46, g.e06, g.e26, g.e56, g.e14, g.e01, g.e12, g.e15, g.e04, g.e24, g.e45, g.e02, g.e05, g.e25⟩)) (fastEvalSlot210PN sd ⟨g.e36, g.e13, g.e23, g.e03, g.e34, g.e35, g.e16, g.e26, g.e06, g.e46, g.e56, g.e12, g.e01, g.e14, g.e15, g.e02, g.e24, g.e25, g.e04, g.e05, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e36, g.e13, g.e23, g.e03, g.e35, g.e34, g.e16, g.e26, g.e06, g.e56, g.e46, g.e12, g.e01, g.e15, g.e14, g.e02, g.e25, g.e24, g.e05, g.e04, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e36, g.e03, g.e34, g.e13, g.e23, g.e35, g.e06, g.e46, g.e16, g.e26, g.e56, g.e04, g.e01, g.e02, g.e05, g.e14, g.e24, g.e45, g.e12, g.e15, g.e25⟩)) (fastEvalSlot210PN sd ⟨g.e36, g.e03, g.e23, g.e13, g.e34, g.e35, g.e06, g.e26, g.e16, g.e46, g.e56, g.e02, g.e01, g.e04, g.e05, g.e12, g.e24, g.e25, g.e14, g.e15, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e36, g.e03, g.e23, g.e13, g.e35, g.e34, g.e06, g.e26, g.e16, g.e56, g.e46, g.e02, g.e01, g.e05, g.e04, g.e12, g.e25, g.e24, g.e15, g.e14, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e36, g.e03, g.e13, g.e23, g.e34, g.e35, g.e06, g.e16, g.e26, g.e46, g.e56, g.e01, g.e02, g.e04, g.e05, g.e12, g.e14, g.e15, g.e24, g.e25, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e36, g.e03, g.e13, g.e23, g.e35, g.e34, g.e06, g.e16, g.e26, g.e56, g.e46, g.e01, g.e02, g.e05, g.e04, g.e12, g.e15, g.e14, g.e25, g.e24, g.e45⟩)) (fastEvalSlot210PN sd ⟨g.e36, g.e03, g.e13, g.e34, g.e35, g.e23, g.e06, g.e16, g.e46, g.e56, g.e26, g.e01, g.e04, g.e05, g.e02, g.e14, g.e15, g.e12, g.e45, g.e24, g.e25⟩)
def fastSum210DirectPN_c12 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot210PN sd ⟨g.e45, g.e24, g.e34, g.e04, g.e14, g.e46, g.e25, g.e35, g.e05, g.e15, g.e56, g.e23, g.e02, g.e12, g.e26, g.e03, g.e13, g.e36, g.e01, g.e06, g.e16⟩)) (fastEvalSlot210PN sd ⟨g.e45, g.e14, g.e34, g.e04, g.e24, g.e46, g.e15, g.e35, g.e05, g.e25, g.e56, g.e13, g.e01, g.e12, g.e16, g.e03, g.e23, g.e36, g.e02, g.e06, g.e26⟩)) (fastEvalSlot210PN sd ⟨g.e45, g.e14, g.e24, g.e04, g.e34, g.e46, g.e15, g.e25, g.e05, g.e35, g.e56, g.e12, g.e01, g.e13, g.e16, g.e02, g.e23, g.e26, g.e03, g.e06, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e45, g.e14, g.e24, g.e04, g.e46, g.e34, g.e15, g.e25, g.e05, g.e56, g.e35, g.e12, g.e01, g.e16, g.e13, g.e02, g.e26, g.e23, g.e06, g.e03, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e45, g.e04, g.e34, g.e14, g.e24, g.e46, g.e05, g.e35, g.e15, g.e25, g.e56, g.e03, g.e01, g.e02, g.e06, g.e13, g.e23, g.e36, g.e12, g.e16, g.e26⟩)) (fastEvalSlot210PN sd ⟨g.e45, g.e04, g.e24, g.e14, g.e34, g.e46, g.e05, g.e25, g.e15, g.e35, g.e56, g.e02, g.e01, g.e03, g.e06, g.e12, g.e23, g.e26, g.e13, g.e16, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e45, g.e04, g.e24, g.e14, g.e46, g.e34, g.e05, g.e25, g.e15, g.e56, g.e35, g.e02, g.e01, g.e06, g.e03, g.e12, g.e26, g.e23, g.e16, g.e13, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e45, g.e04, g.e14, g.e24, g.e34, g.e46, g.e05, g.e15, g.e25, g.e35, g.e56, g.e01, g.e02, g.e03, g.e06, g.e12, g.e13, g.e16, g.e23, g.e26, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e45, g.e04, g.e14, g.e24, g.e46, g.e34, g.e05, g.e15, g.e25, g.e56, g.e35, g.e01, g.e02, g.e06, g.e03, g.e12, g.e16, g.e13, g.e26, g.e23, g.e36⟩)) (fastEvalSlot210PN sd ⟨g.e45, g.e04, g.e14, g.e34, g.e46, g.e24, g.e05, g.e15, g.e35, g.e56, g.e25, g.e01, g.e03, g.e06, g.e02, g.e13, g.e16, g.e12, g.e36, g.e23, g.e26⟩)) (fastEvalSlot210PN sd ⟨g.e46, g.e24, g.e34, g.e04, g.e14, g.e45, g.e26, g.e36, g.e06, g.e16, g.e56, g.e23, g.e02, g.e12, g.e25, g.e03, g.e13, g.e35, g.e01, g.e05, g.e15⟩)) (fastEvalSlot210PN sd ⟨g.e46, g.e14, g.e34, g.e04, g.e24, g.e45, g.e16, g.e36, g.e06, g.e26, g.e56, g.e13, g.e01, g.e12, g.e15, g.e03, g.e23, g.e35, g.e02, g.e05, g.e25⟩)) (fastEvalSlot210PN sd ⟨g.e46, g.e14, g.e24, g.e04, g.e34, g.e45, g.e16, g.e26, g.e06, g.e36, g.e56, g.e12, g.e01, g.e13, g.e15, g.e02, g.e23, g.e25, g.e03, g.e05, g.e35⟩)) (fastEvalSlot210PN sd ⟨g.e46, g.e14, g.e24, g.e04, g.e45, g.e34, g.e16, g.e26, g.e06, g.e56, g.e36, g.e12, g.e01, g.e15, g.e13, g.e02, g.e25, g.e23, g.e05, g.e03, g.e35⟩)) (fastEvalSlot210PN sd ⟨g.e46, g.e04, g.e34, g.e14, g.e24, g.e45, g.e06, g.e36, g.e16, g.e26, g.e56, g.e03, g.e01, g.e02, g.e05, g.e13, g.e23, g.e35, g.e12, g.e15, g.e25⟩)
def fastSum210DirectPN_c13 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot210PN sd ⟨g.e46, g.e04, g.e24, g.e14, g.e34, g.e45, g.e06, g.e26, g.e16, g.e36, g.e56, g.e02, g.e01, g.e03, g.e05, g.e12, g.e23, g.e25, g.e13, g.e15, g.e35⟩)) (fastEvalSlot210PN sd ⟨g.e46, g.e04, g.e24, g.e14, g.e45, g.e34, g.e06, g.e26, g.e16, g.e56, g.e36, g.e02, g.e01, g.e05, g.e03, g.e12, g.e25, g.e23, g.e15, g.e13, g.e35⟩)) (fastEvalSlot210PN sd ⟨g.e46, g.e04, g.e14, g.e24, g.e34, g.e45, g.e06, g.e16, g.e26, g.e36, g.e56, g.e01, g.e02, g.e03, g.e05, g.e12, g.e13, g.e15, g.e23, g.e25, g.e35⟩)) (fastEvalSlot210PN sd ⟨g.e46, g.e04, g.e14, g.e24, g.e45, g.e34, g.e06, g.e16, g.e26, g.e56, g.e36, g.e01, g.e02, g.e05, g.e03, g.e12, g.e15, g.e13, g.e25, g.e23, g.e35⟩)) (fastEvalSlot210PN sd ⟨g.e46, g.e04, g.e14, g.e34, g.e45, g.e24, g.e06, g.e16, g.e36, g.e56, g.e26, g.e01, g.e03, g.e05, g.e02, g.e13, g.e15, g.e12, g.e35, g.e23, g.e25⟩)) (fastEvalSlot210PN sd ⟨g.e56, g.e25, g.e35, g.e05, g.e15, g.e45, g.e26, g.e36, g.e06, g.e16, g.e46, g.e23, g.e02, g.e12, g.e24, g.e03, g.e13, g.e34, g.e01, g.e04, g.e14⟩)) (fastEvalSlot210PN sd ⟨g.e56, g.e15, g.e35, g.e05, g.e25, g.e45, g.e16, g.e36, g.e06, g.e26, g.e46, g.e13, g.e01, g.e12, g.e14, g.e03, g.e23, g.e34, g.e02, g.e04, g.e24⟩)) (fastEvalSlot210PN sd ⟨g.e56, g.e15, g.e25, g.e05, g.e35, g.e45, g.e16, g.e26, g.e06, g.e36, g.e46, g.e12, g.e01, g.e13, g.e14, g.e02, g.e23, g.e24, g.e03, g.e04, g.e34⟩)) (fastEvalSlot210PN sd ⟨g.e56, g.e15, g.e25, g.e05, g.e45, g.e35, g.e16, g.e26, g.e06, g.e46, g.e36, g.e12, g.e01, g.e14, g.e13, g.e02, g.e24, g.e23, g.e04, g.e03, g.e34⟩)) (fastEvalSlot210PN sd ⟨g.e56, g.e05, g.e35, g.e15, g.e25, g.e45, g.e06, g.e36, g.e16, g.e26, g.e46, g.e03, g.e01, g.e02, g.e04, g.e13, g.e23, g.e34, g.e12, g.e14, g.e24⟩)) (fastEvalSlot210PN sd ⟨g.e56, g.e05, g.e25, g.e15, g.e35, g.e45, g.e06, g.e26, g.e16, g.e36, g.e46, g.e02, g.e01, g.e03, g.e04, g.e12, g.e23, g.e24, g.e13, g.e14, g.e34⟩)) (fastEvalSlot210PN sd ⟨g.e56, g.e05, g.e25, g.e15, g.e45, g.e35, g.e06, g.e26, g.e16, g.e46, g.e36, g.e02, g.e01, g.e04, g.e03, g.e12, g.e24, g.e23, g.e14, g.e13, g.e34⟩)) (fastEvalSlot210PN sd ⟨g.e56, g.e05, g.e15, g.e25, g.e35, g.e45, g.e06, g.e16, g.e26, g.e36, g.e46, g.e01, g.e02, g.e03, g.e04, g.e12, g.e13, g.e14, g.e23, g.e24, g.e34⟩)) (fastEvalSlot210PN sd ⟨g.e56, g.e05, g.e15, g.e25, g.e45, g.e35, g.e06, g.e16, g.e26, g.e46, g.e36, g.e01, g.e02, g.e04, g.e03, g.e12, g.e14, g.e13, g.e24, g.e23, g.e34⟩)) (fastEvalSlot210PN sd ⟨g.e56, g.e05, g.e15, g.e35, g.e45, g.e25, g.e06, g.e16, g.e36, g.e46, g.e26, g.e01, g.e03, g.e04, g.e02, g.e13, g.e14, g.e12, g.e34, g.e23, g.e24⟩)
def fastSum210DirectPN (sd : SliceData7) (g : Graph7) : PN := PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (fastSum210DirectPN_c0 sd g) (fastSum210DirectPN_c1 sd g)) (fastSum210DirectPN_c2 sd g)) (fastSum210DirectPN_c3 sd g)) (fastSum210DirectPN_c4 sd g)) (fastSum210DirectPN_c5 sd g)) (fastSum210DirectPN_c6 sd g)) (fastSum210DirectPN_c7 sd g)) (fastSum210DirectPN_c8 sd g)) (fastSum210DirectPN_c9 sd g)) (fastSum210DirectPN_c10 sd g)) (fastSum210DirectPN_c11 sd g)) (fastSum210DirectPN_c12 sd g)) (fastSum210DirectPN_c13 sd g)

def fastSum21DirectPN_c0 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot21PN sd ⟨g.e23, g.e24, g.e25, g.e26, g.e02, g.e12, g.e34, g.e35, g.e36, g.e03, g.e13, g.e45, g.e46, g.e04, g.e14, g.e56, g.e05, g.e15, g.e06, g.e16, g.e01⟩)) (fastEvalSlot21PN sd ⟨g.e13, g.e14, g.e15, g.e16, g.e01, g.e12, g.e34, g.e35, g.e36, g.e03, g.e23, g.e45, g.e46, g.e04, g.e24, g.e56, g.e05, g.e25, g.e06, g.e26, g.e02⟩)) (fastEvalSlot21PN sd ⟨g.e12, g.e14, g.e15, g.e16, g.e01, g.e13, g.e24, g.e25, g.e26, g.e02, g.e23, g.e45, g.e46, g.e04, g.e34, g.e56, g.e05, g.e35, g.e06, g.e36, g.e03⟩)) (fastEvalSlot21PN sd ⟨g.e12, g.e13, g.e15, g.e16, g.e01, g.e14, g.e23, g.e25, g.e26, g.e02, g.e24, g.e35, g.e36, g.e03, g.e34, g.e56, g.e05, g.e45, g.e06, g.e46, g.e04⟩)) (fastEvalSlot21PN sd ⟨g.e12, g.e13, g.e14, g.e16, g.e01, g.e15, g.e23, g.e24, g.e26, g.e02, g.e25, g.e34, g.e36, g.e03, g.e35, g.e46, g.e04, g.e45, g.e06, g.e56, g.e05⟩)) (fastEvalSlot21PN sd ⟨g.e12, g.e13, g.e14, g.e15, g.e01, g.e16, g.e23, g.e24, g.e25, g.e02, g.e26, g.e34, g.e35, g.e03, g.e36, g.e45, g.e04, g.e46, g.e05, g.e56, g.e06⟩)) (fastEvalSlot21PN sd ⟨g.e03, g.e04, g.e05, g.e06, g.e01, g.e02, g.e34, g.e35, g.e36, g.e13, g.e23, g.e45, g.e46, g.e14, g.e24, g.e56, g.e15, g.e25, g.e16, g.e26, g.e12⟩)) (fastEvalSlot21PN sd ⟨g.e02, g.e04, g.e05, g.e06, g.e01, g.e03, g.e24, g.e25, g.e26, g.e12, g.e23, g.e45, g.e46, g.e14, g.e34, g.e56, g.e15, g.e35, g.e16, g.e36, g.e13⟩)) (fastEvalSlot21PN sd ⟨g.e02, g.e03, g.e05, g.e06, g.e01, g.e04, g.e23, g.e25, g.e26, g.e12, g.e24, g.e35, g.e36, g.e13, g.e34, g.e56, g.e15, g.e45, g.e16, g.e46, g.e14⟩)) (fastEvalSlot21PN sd ⟨g.e02, g.e03, g.e04, g.e06, g.e01, g.e05, g.e23, g.e24, g.e26, g.e12, g.e25, g.e34, g.e36, g.e13, g.e35, g.e46, g.e14, g.e45, g.e16, g.e56, g.e15⟩)) (fastEvalSlot21PN sd ⟨g.e02, g.e03, g.e04, g.e05, g.e01, g.e06, g.e23, g.e24, g.e25, g.e12, g.e26, g.e34, g.e35, g.e13, g.e36, g.e45, g.e14, g.e46, g.e15, g.e56, g.e16⟩)) (fastEvalSlot21PN sd ⟨g.e01, g.e04, g.e05, g.e06, g.e02, g.e03, g.e14, g.e15, g.e16, g.e12, g.e13, g.e45, g.e46, g.e24, g.e34, g.e56, g.e25, g.e35, g.e26, g.e36, g.e23⟩)) (fastEvalSlot21PN sd ⟨g.e01, g.e03, g.e05, g.e06, g.e02, g.e04, g.e13, g.e15, g.e16, g.e12, g.e14, g.e35, g.e36, g.e23, g.e34, g.e56, g.e25, g.e45, g.e26, g.e46, g.e24⟩)) (fastEvalSlot21PN sd ⟨g.e01, g.e03, g.e04, g.e06, g.e02, g.e05, g.e13, g.e14, g.e16, g.e12, g.e15, g.e34, g.e36, g.e23, g.e35, g.e46, g.e24, g.e45, g.e26, g.e56, g.e25⟩)) (fastEvalSlot21PN sd ⟨g.e01, g.e03, g.e04, g.e05, g.e02, g.e06, g.e13, g.e14, g.e15, g.e12, g.e16, g.e34, g.e35, g.e23, g.e36, g.e45, g.e24, g.e46, g.e25, g.e56, g.e26⟩)
def fastSum21DirectPN_c1 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (fastEvalSlot21PN sd ⟨g.e01, g.e02, g.e05, g.e06, g.e03, g.e04, g.e12, g.e15, g.e16, g.e13, g.e14, g.e25, g.e26, g.e23, g.e24, g.e56, g.e35, g.e45, g.e36, g.e46, g.e34⟩)) (fastEvalSlot21PN sd ⟨g.e01, g.e02, g.e04, g.e06, g.e03, g.e05, g.e12, g.e14, g.e16, g.e13, g.e15, g.e24, g.e26, g.e23, g.e25, g.e46, g.e34, g.e45, g.e36, g.e56, g.e35⟩)) (fastEvalSlot21PN sd ⟨g.e01, g.e02, g.e04, g.e05, g.e03, g.e06, g.e12, g.e14, g.e15, g.e13, g.e16, g.e24, g.e25, g.e23, g.e26, g.e45, g.e34, g.e46, g.e35, g.e56, g.e36⟩)) (fastEvalSlot21PN sd ⟨g.e01, g.e02, g.e03, g.e06, g.e04, g.e05, g.e12, g.e13, g.e16, g.e14, g.e15, g.e23, g.e26, g.e24, g.e25, g.e36, g.e34, g.e35, g.e46, g.e56, g.e45⟩)) (fastEvalSlot21PN sd ⟨g.e01, g.e02, g.e03, g.e05, g.e04, g.e06, g.e12, g.e13, g.e15, g.e14, g.e16, g.e23, g.e25, g.e24, g.e26, g.e35, g.e34, g.e36, g.e45, g.e56, g.e46⟩)) (fastEvalSlot21PN sd ⟨g.e01, g.e02, g.e03, g.e04, g.e05, g.e06, g.e12, g.e13, g.e14, g.e15, g.e16, g.e23, g.e24, g.e25, g.e26, g.e34, g.e35, g.e36, g.e45, g.e46, g.e56⟩)
def fastSum21DirectPN (sd : SliceData7) (g : Graph7) : PN := PN.add (fastSum21DirectPN_c0 sd g) (fastSum21DirectPN_c1 sd g)



def fastEvalSlack7PN (sd : SliceData7) (g : Graph7) : PN :=
  match boxPN (fastSum70DirectPN sd g), boxPN (fastSum105DirectPN sd g),
        boxPN (fastSum210DirectPN sd g), boxPN (fastSum21DirectPN sd g) with
  | .mk s70, .mk s105, .mk s210, .mk s21 =>
    PN.add (PN.add s70 s105) (PN.add s210 s21)
  | _, _, _, _ => PN.zero

def fastCheckSlack7 (sd : SliceData7) (lo len : Nat) : Bool :=
  (List.range len).all fun i =>
    match boxPN (fastEvalSlack7PN sd (canonG7BV.get (lo + i))) with
    | .mk s => Nat.blt s.neg s.pos
    | .nil => false

/-! ### 5. Complete Pure-`Init` Soundness Proofs (`fast... = true → check... = true`) -/

theorem nat_lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := by
  dsimp only [Nat.blt] at h
  have := Nat.ble_eq.mp h
  omega

theorem cond_eq_ite {α : Type} (b : Bool) (x y : α) :
    (bif b then x else y) = (if b = true then x else y) := by
  cases b <;> rfl

theorem strictNat_eq {α : Type} (n : Nat) (k : Nat → α) : strictNat n k = k n := by
  cases n <;> rfl

theorem strictBool_eq {α : Type} (b : Bool) (k : Bool → α) : strictBool b k = k b := by
  cases b <;> rfl

theorem strictPN_eq {α : Type} (a : PN) (k : PN → α) : strictPN a k = k a := by
  rcases a with ⟨_ | ap, _ | bn⟩ <;> rfl

theorem strictListPN_eq {α : Type} (l : List PN) (k : List PN → α) : strictListPN l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => dsimp only [strictListPN]; rw [strictPN_eq, ih]

theorem boxNat_val (n : Nat) : boxNat n = .mk n := by cases n <;> rfl
theorem boxPN_val (a : PN) : boxPN a = .mk a := by rcases a with ⟨_ | ap, _ | bn⟩ <;> rfl

theorem fastMulPN_eq (a b : PN) : fastMulPN a b = a.mul b := by
  rcases a with ⟨_ | ap, _ | an⟩ <;> rcases b with ⟨_ | bp, _ | bn⟩ <;>
    simp [fastMulPN, PN.mul, PN.zero]

theorem sMulPN_val (a b : PN) : sMulPN a b = .mk (a.mul b) := by
  dsimp only [sMulPN]; rw [boxPN_val, fastMulPN_eq]

theorem fastEqbPN_eq (a b : PN) : fastEqbPN a b = a.eqb b := by
  simp only [fastEqbPN, strictPN_eq]

theorem sEqbPN_eq (a b : PN) : sEqbPN a b = a.eqb b := by
  dsimp only [sEqbPN]; rw [boxPN_val, boxPN_val]

theorem sLebPN_eq (a b : PN) : sLebPN a b = a.leb b := by
  dsimp only [sLebPN]; rw [boxPN_val, boxPN_val]

theorem fastPnSumList_eq (l : List PN) : fastPnSumList l = pnSumList l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [fastPnSumList, pnSumList, strictPN_eq, ih]

theorem boxPnSum_val (l : List PN) : boxPnSum l = .mk (pnSumList l) := by
  induction l with
  | nil => rfl
  | cons x xs ih => dsimp only [boxPnSum, pnSumList]; rw [boxPN_val, ih]; dsimp only []; rw [boxPN_val]

theorem boxPermGraph7_val (p : Perm7) (g : Graph7) : boxPermGraph7 p g = .mk (permGraph7P p g) := by
  cases p; rfl

theorem withBVec_eq {vT α : Type} (bv : BVec vT) (k : BVec vT → α) : withBVec bv k = k bv := by
  cases bv <;> rfl

theorem withList_eq {vT α : Type} (l : List vT) (k : List vT → α) : withList l k = k l := by
  dsimp only [withList]; cases withList.forceLen l <;> rfl

theorem forceLeafPN_eq (a : PN) : forceLeafPN a = .leaf a := by
  rcases a with ⟨_ | ap, _ | bn⟩ <;> rfl

theorem forceLeafNat_eq (n : Nat) : forceLeafNat n = .leaf n := by
  cases n <;> rfl

theorem forceLeafBVec_eq {vT : Type} (row : BVec vT) : forceLeafBVec row = .leaf row := by
  cases row <;> rfl

theorem forceNode_eq {vT : Type} (mid : Nat) (l r : BVec vT) : forceNode mid l r = .node mid l r := by
  cases l <;> cases r <;> rfl

theorem pn_zero_add (a : PN) : PN.add PN.zero a = a := by
  rcases a with ⟨ap, an⟩; simp [PN.add, PN.zero]

theorem pn_add_zero (a : PN) : PN.add a PN.zero = a := by
  rcases a with ⟨ap, an⟩; simp [PN.add, PN.zero]

theorem pn_add_comm (a b : PN) : PN.add a b = PN.add b a := by
  rcases a with ⟨ap, an⟩; rcases b with ⟨bp, bn⟩; simp [PN.add, Nat.add_comm]

theorem bvec_get_eq_of_range {α : Type} [DecidableEq α] (bv : BVec α) (f : Nat → α) (N : Nat)
    (hall : (List.range N).all (fun i => decide (bv.get i = f i)) = true)
    {i : Nat} (hi : i < N) : bv.get i = f i := by
  have h := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
  exact of_decide_eq_true h

theorem canonR3InfoBV_get {i : Nat} (hi : i < 8) : canonR3InfoBV.get i = canonR3InfoP i :=
  bvec_get_eq_of_range canonR3InfoBV canonR3InfoP 8 (by decide) hi

theorem canonR5InfoBV_get {i : Nat} (hi : i < 1024) : canonR5InfoBV.get i = canonR5InfoP i :=
  bvec_get_eq_of_range canonR5InfoBV canonR5InfoP 1024 (by decide) hi

theorem perm3BV_get {i : Nat} (hi : i < 6) : perm3BV.get i = perm3P i :=
  bvec_get_eq_of_range perm3BV perm3P 6 (by decide) hi

theorem perm5BV_get {i : Nat} (hi : i < 120) : perm5BV.get i = perm5P i :=
  bvec_get_eq_of_range perm5BV perm5P 120 (by decide) hi

theorem permH24BV_get {i : Nat} (hi : i < 24) : permH24BV.get i = permH24P i :=
  bvec_get_eq_of_range permH24BV permH24P 24 (by decide) hi

theorem fR1MaskBV_get {i : Nat} (hi : i < 64) : fR1MaskBV.get i = fR1FromMask i :=
  bvec_get_eq_of_range fR1MaskBV fR1FromMask 64 (by decide) hi

theorem r3PairLoBV_get {i : Nat} (hi : i < 72) : r3PairLoBV.get i = r3PairLo i :=
  bvec_get_eq_of_range r3PairLoBV r3PairLo 72 (by decide) hi

theorem r3PairHiBV_get {i : Nat} (hi : i < 72) : r3PairHiBV.get i = r3PairHi i :=
  bvec_get_eq_of_range r3PairHiBV r3PairHi 72 (by decide) hi

theorem edSwBV_get {i : Nat} (hi : i < 10) : edSwBV.get i = edSwN i :=
  bvec_get_eq_of_range edSwBV edSwN 10 (by decide) hi

theorem neSwBV_get {i : Nat} (hi : i < 20) : neSwBV.get i = neSwN i :=
  bvec_get_eq_of_range neSwBV neSwN 20 (by decide) hi

theorem neTripABV_get {i : Nat} (hi : i < 20) : neTripABV.get i = neTripA i :=
  bvec_get_eq_of_range neTripABV neTripA 20 (by decide) hi

theorem neTripBBV_get {i : Nat} (hi : i < 20) : neTripBBV.get i = neTripB i :=
  bvec_get_eq_of_range neTripBBV neTripB 20 (by decide) hi

theorem neTripCBV_get {i : Nat} (hi : i < 20) : neTripCBV.get i = neTripC i :=
  bvec_get_eq_of_range neTripCBV neTripC 20 (by decide) hi

theorem trip4Of64BV_get {i : Nat} (hi : i < 64) : trip4Of64BV.get i = trip4Of64 i :=
  bvec_get_eq_of_range trip4Of64BV trip4Of64 64 (by decide) hi

theorem pair4Of16BV_get {i : Nat} (hi : i < 16) : pair4Of16BV.get i = pair4Of16 i :=
  bvec_get_eq_of_range pair4Of16BV pair4Of16 16 (by decide) hi

theorem canonG7BV_get {i : Nat} (hi : i < 107) : canonG7BV.get i = canonG7P i :=
  bvec_get_eq_of_range canonG7BV canonG7P 107 (by decide) hi

def pureBVecFuel {vT : Type} (f : Nat → vT) : Nat → Nat → Nat → BVec vT
  | 0, lo, _ => .leaf (f lo)
  | fuel + 1, lo, hi =>
    bif Nat.ble hi lo then .leaf (f lo)
    else
      let mid := (lo + hi) / 2
      .node mid (pureBVecFuel f fuel lo mid) (pureBVecFuel f fuel (mid + 1) hi)

theorem strictBVecFuel_eq_pure {vT : Type} (mkLeaf : vT → BVec vT)
    (hleaf : ∀ v, mkLeaf v = .leaf v) (f : Nat → vT) :
    ∀ (fuel lo hi : Nat), strictBVecFuel mkLeaf f fuel lo hi = pureBVecFuel f fuel lo hi
  | 0, lo, hi => by dsimp only [strictBVecFuel, pureBVecFuel]; exact hleaf _
  | fuel + 1, lo, hi => by
    dsimp only [strictBVecFuel, pureBVecFuel]
    cases Nat.ble hi lo
    · dsimp only [cond]
      rw [forceNode_eq, strictBVecFuel_eq_pure mkLeaf hleaf f fuel,
          strictBVecFuel_eq_pure mkLeaf hleaf f fuel]
    · dsimp only [cond]; exact hleaf _

theorem pureBVecFuel_get {vT : Type} (f : Nat → vT) :
    ∀ (fuel lo hi i : Nat), lo ≤ i → i ≤ hi → hi - lo < 2 ^ fuel →
      (pureBVecFuel f fuel lo hi).get i = f i
  | 0, lo, hi, i, hlo, hhi, hspan => by
    have : i = lo := by simp [Nat.pow_zero] at hspan; omega
    subst this; rfl
  | fuel + 1, lo, hi, i, hlo, hhi, hspan => by
    dsimp only [pureBVecFuel]
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
    cases hble : Nat.ble hi lo
    · have hlt : lo < hi := by
        by_cases h : hi ≤ lo
        · have hb := Nat.ble_eq.mpr h; rw [hb] at hble; contradiction
        · omega
      dsimp only [cond, BVec.get]
      cases hmid : Nat.ble i ((lo + hi) / 2)
      · dsimp only [cond]
        have him : (lo + hi) / 2 < i := by
          by_cases h : i ≤ (lo + hi) / 2
          · have hb := Nat.ble_eq.mpr h; rw [hb] at hmid; contradiction
          · omega
        exact pureBVecFuel_get f fuel ((lo + hi) / 2 + 1) hi i (by omega) hhi (by omega)
      · dsimp only [cond]
        have him : i ≤ (lo + hi) / 2 := Nat.ble_eq.mp hmid
        exact pureBVecFuel_get f fuel lo ((lo + hi) / 2) i hlo him (by omega)
    · dsimp only [cond, BVec.get]
      have hle : hi ≤ lo := Nat.ble_eq.mp hble
      have : i = lo := by omega
      subst this; rfl

theorem bmat_get_eq_bvec {α : Type} :
    ∀ (m : BVec (BVec α)) (j i : Nat), BMat.get m j i = (m.get j).get i
  | .leaf _, _, _ => rfl
  | .node mid l r, j, i => by
    dsimp only [BMat.get, BVec.get]
    cases Nat.ble j mid <;> dsimp only [cond] <;> exact bmat_get_eq_bvec _ j i

theorem symAtBMat_strictTri (colFuel hi : Nat) (f : Nat → Nat → PN) (rowFuel : Nat)
    (hspanR : hi < 2 ^ rowFuel) (hspanC : hi < 2 ^ colFuel)
    (hsym : ∀ u v, u ≤ hi → v ≤ hi → f u v = f v u)
    {u v : Nat} (hu : u ≤ hi) (hv : v ≤ hi) :
    symAtBMat (strictTriBMatFuel colFuel hi f rowFuel) u v = f u v := by
  dsimp only [symAtBMat, strictTriBMatFuel]
  rw [strictBVecFuel_eq_pure forceLeafBVec forceLeafBVec_eq]
  cases hle : Nat.ble u v
  · dsimp only [cond]
    have hvu : v ≤ u := by
      by_cases h : u ≤ v
      · have hb := Nat.ble_eq.mpr h; rw [hb] at hle; contradiction
      · omega
    rw [bmat_get_eq_bvec, pureBVecFuel_get _ rowFuel 0 hi v (Nat.zero_le _) hv (by omega),
        strictBVecFuel_eq_pure forceLeafPN forceLeafPN_eq,
        pureBVecFuel_get _ colFuel 0 hi u (Nat.zero_le _) hu (by omega),
        Nat.ble_eq.mpr hvu]
    dsimp only [cond]
    exact hsym v u hv hu
  · dsimp only [cond]
    rw [bmat_get_eq_bvec, pureBVecFuel_get _ rowFuel 0 hi u (Nat.zero_le _) hu (by omega),
        strictBVecFuel_eq_pure forceLeafPN forceLeafPN_eq,
        pureBVecFuel_get _ colFuel 0 hi v (Nat.zero_le _) hv (by omega),
        hle]

theorem strictListBVecNat_map {β : Type} (fuel hi : Nat) (hspan : hi < 2 ^ fuel)
    (fns : List (Nat → Nat)) (g : (Nat → Nat) → β)
    (hcong : ∀ f1 f2 : Nat → Nat, (∀ k, k ≤ hi → f1 k = f2 k) → g f1 = g f2) :
    (strictListBVecNat fuel hi fns).map (fun act => g act.get) = fns.map g := by
  induction fns with
  | nil => rfl
  | cons f fs ih =>
    dsimp only [strictListBVecNat]
    cases hbv : strictBVecFuel forceLeafNat f fuel 0 hi with
    | leaf v =>
      dsimp only [List.map]
      rw [ih]; congr 1
      refine hcong _ f fun k hk => ?_
      rw [← hbv, strictBVecFuel_eq_pure forceLeafNat forceLeafNat_eq]
      exact pureBVecFuel_get f fuel 0 hi k (Nat.zero_le _) hk (by omega)
    | node m l r =>
      dsimp only [List.map]
      rw [ih]; congr 1
      refine hcong _ f fun k hk => ?_
      rw [← hbv, strictBVecFuel_eq_pure forceLeafNat forceLeafNat_eq]
      exact pureBVecFuel_get f fuel 0 hi k (Nat.zero_le _) hk (by omega)

-- Soundness 1: `WR3RawB` & `WR5RawB`
theorem fastDotWithVis_eq (sq : List (Nat → PN)) (i j : Nat) :
    fastDotWithVis sq (sq.map fun v => v i) j = matFromSqPN sq j i := by
  dsimp only [matFromSqPN]
  induction sq with
  | nil => rfl
  | cons v vs ih =>
    dsimp only [List.map, fastDotWithVis, pnSumList]
    rcases hvi : v i with ⟨_ | ap, _ | an⟩
    · simp only [ih, PN.mul, Nat.mul_zero, Nat.add_zero]
      exact (pn_zero_add _).symm
    · simp only [strictPN_eq, fastMulPN_eq, ih]
    · simp only [strictPN_eq, fastMulPN_eq, ih]
    · simp only [strictPN_eq, fastMulPN_eq, ih]

theorem checkWR3RawB_of_allRange (sd : SliceData7) (b : Nat)
    (h : allRange (fastWR3RawRow sd b) 0 72 = true) :
    checkWR3RawB sd b = true := by
  have hall := list_range_all_of_allRange (fastWR3RawRow sd b) 72 h
  dsimp only [checkWR3RawB]
  rw [List.all_eq_true] at hall ⊢
  intro i hi
  have hrow := hall i hi
  dsimp only [fastWR3RawRow] at hrow
  rw [strictListPN_eq] at hrow
  rw [List.all_eq_true] at hrow ⊢
  intro j hj
  have hcell := hrow j hj
  rw [fastEqbPN_eq, fastDotWithVis_eq] at hcell
  exact hcell

theorem checkWR5RawB_of_fast (sd : SliceData7) (b : Nat)
    (h : fastCheckWR5RawB sd b = true) :
    checkWR5RawB sd b = true := by
  dsimp only [fastCheckWR5RawB, checkWR5RawB] at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro i hi
  have hrow := h i hi
  rw [strictListPN_eq] at hrow
  rw [List.all_eq_true] at hrow ⊢
  intro j hj
  have hcell := hrow j hj
  rw [fastEqbPN_eq, fastDotWithVis_eq] at hcell
  exact hcell

-- Soundness 2: `WR3SymB` & `WR5SymB`
theorem autR3Idx_lt6 (b : Nat) (hb : b < 3) {x : Nat} (hx : x ∈ autR3IdxList b) : x < 6 := by
  have hall : (List.range 3).all (fun b => (autR3IdxList b).all (fun x => Nat.blt x 6)) = true := by decide
  have h1 := List.all_eq_true.mp hall b (List.mem_range.mpr hb)
  have h2 := List.all_eq_true.mp h1 x hx
  exact nat_lt_of_blt h2

theorem autR5Idx_lt120 (b : Nat) (hb : b < 14) {x : Nat} (hx : x ∈ autR5IdxList b) : x < 120 := by
  have hall : (List.range 14).all (fun b => (autR5IdxList b).all (fun x => Nat.blt x 120)) = true := by decide
  have h1 := List.all_eq_true.mp hall b (List.mem_range.mpr hb)
  have h2 := List.all_eq_true.mp h1 x hx
  exact nat_lt_of_blt h2

theorem map_perm3BV_eq (b : Nat) (hb : b < 3) :
    (autR3IdxList b).map perm3BV.get = (autR3IdxList b).map perm3P := by
  refine List.map_congr_left fun x hx => perm3BV_get (autR3Idx_lt6 b hb hx)

theorem map_perm5BV_eq (b : Nat) (hb : b < 14) :
    (autR5IdxList b).map perm5BV.get = (autR5IdxList b).map perm5P := by
  refine List.map_congr_left fun x hx => perm5BV_get (autR5Idx_lt120 b hb hx)

theorem fastPermR3Pair_eq (q : Perm3) {idx : Nat} (h : idx ≤ 71) :
    fastPermR3Pair q idx = permR3PairP q idx := by
  dsimp only [fastPermR3Pair, permR3PairP]
  rw [r3PairLoBV_get (by omega), r3PairHiBV_get (by omega)]

theorem checkWR3SymB_of_fast (sd : SliceData7) (b : Nat) (hb : b < 3)
    (h : fastCheckWR3SymB sd b = true) :
    checkWR3SymB sd b = true := by
  dsimp only [fastCheckWR3SymB, checkWR3SymB] at h ⊢
  rw [withList_eq, map_perm3BV_eq b hb] at h
  rw [List.all_eq_true] at h ⊢
  intro i hi; rw [List.mem_range] at hi
  have hrow := h i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at hrow ⊢
  intro j hj; rw [List.mem_range] at hj
  have hcell := hrow j (List.mem_range.mpr hj)
  simp only [strictNat_eq, fastEqbPN_eq, fastPnSumList_eq] at hcell
  have hmap := strictListBVecNat_map 7 71 (by decide)
    (((autR3IdxList b).map perm3P).map fun q idx => fastPermR3Pair q idx)
    (fun act => symAt (sd.wR3Raw b) (act j) (act i))
    (fun f1 f2 h12 => by rw [h12 j (by omega), h12 i (by omega)])
  rw [hmap, List.map_map] at hcell
  have hmap2 : List.map ((fun act => symAt (sd.wR3Raw b) (act j) (act i)) ∘ fun q idx => fastPermR3Pair q idx)
      ((autR3IdxList b).map perm3P) =
    List.map (fun q => symAt (sd.wR3Raw b) (permR3PairP q j) (permR3PairP q i))
      ((autR3IdxList b).map perm3P) := by
    refine List.map_congr_left fun q _ => ?_
    dsimp only [Function.comp]
    rw [fastPermR3Pair_eq q (by omega), fastPermR3Pair_eq q (by omega)]
  rw [hmap2] at hcell
  exact hcell

theorem checkWR5SymB_of_fast (sd : SliceData7) (b : Nat) (hb : b < 14)
    (h : fastCheckWR5SymB sd b = true) :
    checkWR5SymB sd b = true := by
  dsimp only [fastCheckWR5SymB, checkWR5SymB] at h ⊢
  rw [withList_eq, map_perm5BV_eq b hb] at h
  rw [List.all_eq_true] at h ⊢
  intro i hi; rw [List.mem_range] at hi
  have hrow := h i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at hrow ⊢
  intro j hj; rw [List.mem_range] at hj
  have hcell := hrow j (List.mem_range.mpr hj)
  simp only [strictNat_eq, fastEqbPN_eq, fastPnSumList_eq] at hcell
  have hmap := strictListBVecNat_map 5 31 (by decide)
    (((autR5IdxList b).map perm5P).map fun q m => permMask5P q m)
    (fun act => symAt (sd.wR5Raw b) (act j) (act i))
    (fun f1 f2 h12 => by rw [h12 j (by omega), h12 i (by omega)])
  rw [hmap, List.map_map] at hcell
  exact hcell

-- Soundness 3: `Tab105B` & `Tab21B`
theorem permR3PairP_le71 (q : Perm3) (idx : Nat) : permR3PairP q idx ≤ 71 := by
  dsimp only [permR3PairP]
  have hm3 : ∀ m, permMask3P q m < 8 := fun m => by
    dsimp only [permMask3P, mask3N]
    cases bit3 m q.q0 <;> cases bit3 m q.q1 <;> cases bit3 m q.q2 <;> decide
  have hord : (List.range 8).all (fun a => (List.range 8).all (fun b =>
      Nat.ble (r3PairOrdN a b false) 71 && Nat.ble (r3PairOrdN a b true) 71)) = true := by decide
  have h1 := List.all_eq_true.mp hord _ (List.mem_range.mpr (hm3 (r3PairLo idx)))
  have h2 := List.all_eq_true.mp h1 _ (List.mem_range.mpr (hm3 (r3PairHi idx)))
  rw [Bool.and_eq_true] at h2
  cases Nat.ble 36 idx
  · exact Nat.ble_eq.mp h2.1
  · exact Nat.ble_eq.mp h2.2

theorem permMask5P_le31 (q : Perm5) (m : Nat) : permMask5P q m ≤ 31 := by
  dsimp only [permMask5P, mask5N]
  have h0 : (if bit5 m q.q0 = true then 1 else 0) ≤ 1 := by cases bit5 m q.q0 <;> decide
  have h1 : (if bit5 m q.q1 = true then 2 else 0) ≤ 2 := by cases bit5 m q.q1 <;> decide
  have h2 : (if bit5 m q.q2 = true then 4 else 0) ≤ 4 := by cases bit5 m q.q2 <;> decide
  have h3 : (if bit5 m q.q3 = true then 8 else 0) ≤ 8 := by cases bit5 m q.q3 <;> decide
  have h4 : (if bit5 m q.q4 = true then 16 else 0) ≤ 16 := by cases bit5 m q.q4 <;> decide
  omega

theorem fastValS3CutPN_eq (c : S3Cut) {u v : Nat} (hu : u ≤ 71) (hv : v ≤ 71) :
    fastValS3CutPN c u v = valS3CutPN c u v := by
  dsimp only [fastValS3CutPN, valS3CutPN]
  rw [r3PairLoBV_get (by omega), r3PairHiBV_get (by omega),
      r3PairLoBV_get (by omega), r3PairHiBV_get (by omega)]
  rcases c with ⟨b, cm, _ | _ | kd, an, ad, wt⟩ <;> simp only [cond_eq_ite]

theorem checkTab105B_of_fast (sd : SliceData7) (b : Nat) (hb : b < 3)
    (h : fastCheckTab105B sd b = true) :
    checkTab105B sd b = true := by
  dsimp only [fastCheckTab105B, checkTab105B] at h ⊢
  rw [withList_eq, withBVec_eq, map_perm3BV_eq b hb] at h
  rw [List.all_eq_true] at h ⊢
  intro i hi; rw [List.mem_range] at hi
  have hrow := h i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at hrow ⊢
  intro j hj; rw [List.mem_range] at hj
  have hcell := hrow j (List.mem_range.mpr hj)
  simp only [strictNat_eq, strictPN_eq, fastEqbPN_eq, fastPnSumList_eq] at hcell
  let cutsB := sd.s3Cuts.filter fun c => Nat.beq c.b b
  let rawPair (u v : Nat) : PN :=
    pnSumList (cutsB.map fun c => (PN.add (fastValS3CutPN c u v) (fastValS3CutPN c v u)).mulNat (4 * c.wt))
  have hraw_sym : ∀ u v, u ≤ 71 → v ≤ 71 → rawPair u v = rawPair v u := by
    intro u v _ _; dsimp only [rawPair]; congr 1
    refine List.map_congr_left fun c _ => ?_
    rw [pn_add_comm]
  have hmap := strictListBVecNat_map 7 71 (by decide)
    (((autR3IdxList b).map perm3P).map fun q idx => fastPermR3Pair q idx)
    (fun act => symAtBMat (strictTriBMatFuel 7 71 rawPair 7) (act j) (act i))
    (fun f1 f2 h12 => by rw [h12 j (by omega), h12 i (by omega)])
  rw [hmap, List.map_map] at hcell
  have hmap2 : List.map
      ((fun act => symAtBMat (strictTriBMatFuel 7 71 rawPair 7) (act j) (act i)) ∘ fun q idx => fastPermR3Pair q idx)
      ((autR3IdxList b).map perm3P) =
    List.map (fun q =>
      let jq := permR3PairP q j
      let iq := permR3PairP q i
      pnSumList (cutsB.map fun c => (PN.add (valS3CutPN c jq iq) (valS3CutPN c iq jq)).mulNat (4 * c.wt)))
      ((autR3IdxList b).map perm3P) := by
    refine List.map_congr_left fun q _ => ?_
    dsimp only [Function.comp]
    rw [fastPermR3Pair_eq q (by omega), fastPermR3Pair_eq q (by omega)]
    have hjq := permR3PairP_le71 q j
    have hiq := permR3PairP_le71 q i
    rw [symAtBMat_strictTri 7 71 rawPair 7 (by decide) (by decide) hraw_sym hjq hiq]
    dsimp only [rawPair]; congr 1
    refine List.map_congr_left fun c _ => ?_
    rw [fastValS3CutPN_eq c hjq hiq, fastValS3CutPN_eq c hiq hjq]
  rw [hmap2] at hcell
  exact hcell

theorem valR5CutPN_symm (c : R5Cut) (p1 u v : Nat) (e56 : Bool) :
    valR5CutPN c p1 u v e56 = valR5CutPN c p1 v u e56 := by
  dsimp only [valR5CutPN]
  cases bit c.cellMask u <;> cases bit c.cellMask v <;> cases e56 <;> simp [beqB]

theorem checkTab21B_of_fast_split (sd : SliceData7) (b : Nat) (hb : b < 14)
    (hF : fastCheckTab21Half sd b false = true) (hT : fastCheckTab21Half sd b true = true) :
    checkTab21B sd b = true := by
  have hlen : ((autR5IdxList b).map perm5P).length = (autR5IdxList b).length := List.length_map _
  dsimp only [checkTab21B]
  rw [List.all_eq_true]
  intro e56 he56
  have hh : fastCheckTab21Half sd b e56 = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he56
    rcases he56 with rfl | rfl <;> assumption
  dsimp only [fastCheckTab21Half] at hh
  rw [withList_eq, map_perm5BV_eq b hb] at hh
  simp only [strictPN_eq, withBVec_eq, fastPnSumList_eq, cond_eq_ite] at hh
  rw [hlen]
  rw [List.all_eq_true] at hh ⊢
  intro i hi; rw [List.mem_range] at hi
  have hrow := hh i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at hrow ⊢
  intro j hj; rw [List.mem_range] at hj
  have hcell := hrow j (List.mem_range.mpr hj)
  simp only [strictNat_eq, fastEqbPN_eq] at hcell
  let cutsB := sd.r5Cuts.filter fun c => Nat.beq c.b b
  let degsB := sd.deg6Cuts.filter fun d => Nat.beq d.b b
  let degVal : PN := ⟨500 * if e56 = true then 1 else 0, 181⟩
  let rawPair (u v : Nat) : PN :=
    let dWt : Nat := (degsB.map fun d =>
      d.wt * ((if Nat.beq u d.m0 = true then 1 else 0) + (if Nat.beq v d.m0 = true then 1 else 0))).foldl (· + ·) 0
    let rSum := pnSumList (cutsB.map fun c => (valR5CutPN c sd.p1_400 u v e56).mulNat (2 * c.wt))
    PN.add (degVal.mulNat dWt) rSum
  have hraw_sym : ∀ u v, u ≤ 31 → v ≤ 31 → rawPair u v = rawPair v u := by
    intro u v _ _; dsimp only [rawPair]; congr 1
    · congr 1; congr 1; refine List.map_congr_left fun d _ => ?_; rw [Nat.add_comm]
    · congr 1; refine List.map_congr_left fun c _ => ?_; rw [valR5CutPN_symm]
  have hmap := strictListBVecNat_map 5 31 (by decide)
    (((autR5IdxList b).map perm5P).map fun q m => permMask5P q m)
    (fun act => symAtBMat (strictTriBMatFuel 5 31 rawPair 5) (act j) (act i))
    (fun f1 f2 h12 => by rw [h12 j (by omega), h12 i (by omega)])
  rw [hmap, List.map_map] at hcell
  have hmap2 : List.map
      ((fun act => symAtBMat (strictTriBMatFuel 5 31 rawPair 5) (act j) (act i)) ∘ fun q m => permMask5P q m)
      ((autR5IdxList b).map perm5P) =
    List.map (fun q => rawPair (permMask5P q j) (permMask5P q i))
      ((autR5IdxList b).map perm5P) := by
    refine List.map_congr_left fun q _ => ?_
    dsimp only [Function.comp]
    exact symAtBMat_strictTri 5 31 rawPair 5 (by decide) (by decide) hraw_sym
      (permMask5P_le31 q j) (permMask5P_le31 q i)
  rw [hmap2] at hcell
  exact hcell

theorem checkTab21B_of_fast (sd : SliceData7) (b : Nat) (hb : b < 14)
    (h : fastCheckTab21B sd b = true) :
    checkTab21B sd b = true := by
  dsimp only [fastCheckTab21B] at h
  rw [Bool.and_eq_true] at h
  exact checkTab21B_of_fast_split sd b hb h.1 h.2

-- Soundness 4: `Tab210`
theorem part01N_lt4 (a b : Bool) : part01N a b < 4 := by
  cases a <;> cases b <;> decide

theorem pnSumList_zero_of_all {α : Type} (l : List α) (g : α → PN)
    (h : ∀ x ∈ l, g x = PN.zero) : pnSumList (l.map g) = PN.zero := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.map, pnSumList]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), pn_zero_add]

theorem pnSumList_range20_single (F : Nat → PN) {k : Nat} (hk : k < 20) :
    pnSumList ((List.range 20).map fun m => if (!Nat.beq m k) = true then PN.zero else F m) = F k := by
  have hr20 : List.range 20 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] := rfl
  rw [hr20]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ =>
    simp only [List.map, Nat.beq, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      pnSumList, pn_zero_add, pn_add_zero]
  | _ + 20, hk => omega

theorem ne3_dispatch_table :
    (List.range 4).all (fun p2 => (List.range 4).all (fun p3 => (List.range 4).all (fun p6 =>
      let k := trip4Of64BV.get (p2 * 16 + p3 * 4 + p6)
      if !(Nat.ble p2 p3 && Nat.ble p3 p6) then
        (List.range 20).all (fun m => !neMonOrdBool m p2 p3 p6)
      else
        Nat.blt k 20 &&
        (List.range 20).all (fun m => decide (neMonOrdBool m p2 p3 p6 = Nat.beq m k))))) = true := by
  decide

theorem ne3_dispatch_eq (F : Nat → PN) (p2 p3 p6 : Nat)
    (h2 : p2 < 4) (h3 : p3 < 4) (h6 : p6 < 4) :
    (bif !(Nat.ble p2 p3 && Nat.ble p3 p6) then PN.zero
     else F (trip4Of64BV.get (p2 * 16 + p3 * 4 + p6))) =
    pnSumList ((List.range 20).map fun m =>
      if (!neMonOrdBool m p2 p3 p6) = true then PN.zero else F m) := by
  have ht1 := List.all_eq_true.mp ne3_dispatch_table p2 (List.mem_range.mpr h2)
  have ht2 := List.all_eq_true.mp ht1 p3 (List.mem_range.mpr h3)
  have ht3 := List.all_eq_true.mp ht2 p6 (List.mem_range.mpr h6)
  dsimp only [] at ht3
  cases hord : !(Nat.ble p2 p3 && Nat.ble p3 p6)
  · rw [hord] at ht3
    dsimp only [cond]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ht3
    have hk : trip4Of64BV.get (p2 * 16 + p3 * 4 + p6) < 20 := nat_lt_of_blt ht3.1
    have hmap : ((List.range 20).map fun m =>
        if (!neMonOrdBool m p2 p3 p6) = true then PN.zero else F m) =
      ((List.range 20).map fun m =>
        if (!Nat.beq m (trip4Of64BV.get (p2 * 16 + p3 * 4 + p6))) = true then PN.zero else F m) := by
      refine List.map_congr_left fun m hm => ?_
      have hm_eq := of_decide_eq_true (List.all_eq_true.mp ht3.2 m hm)
      rw [hm_eq]
    rw [hmap, pnSumList_range20_single F hk]
  · rw [hord] at ht3
    dsimp only [cond]
    simp only [↓reduceIte] at ht3
    symm
    refine pnSumList_zero_of_all (List.range 20) _ fun m hm => ?_
    have hm_z := List.all_eq_true.mp ht3 m hm
    simp only [hm_z, ↓reduceIte]

theorem noCpsRawEd3_eq (ec : Ed3Cert) (g : Graph7) :
    noCpsRawEd3 ec g = rawEd3OrdPN ec g := by
  dsimp only [noCpsRawEd3, rawEd3OrdPN]
  cases g.e01
  · rfl
  · rw [boxPnSum_val]
    dsimp only [SBox.getPN]
    simp only [Bool.not_true, Bool.false_eq_true, cond_eq_ite, ↓reduceIte]
    congr 1

theorem noCpsRawNe3_eq (nc : Ne3Cert) (g : Graph7) :
    noCpsRawNe3 nc g = rawNe3OrdPN nc g := by
  dsimp only [noCpsRawNe3, rawNe3OrdPN]
  cases g.e01
  · simp only [Bool.false_eq_true, ↓reduceIte, boxNat_val]
    let p2 := part01N g.e02 g.e12
    let p3 := part01N g.e03 g.e13
    let p6 := part01N g.e06 g.e16
    let p4 := part01N g.e04 g.e14
    let p5 := part01N g.e05 g.e15
    have hdisp := ne3_dispatch_eq (fun m => noCpsRawNe3At nc g.e45 m p4 p5)
      p2 p3 p6 (part01N_lt4 _ _) (part01N_lt4 _ _) (part01N_lt4 _ _)
    have hbody : ((List.range 20).map fun m =>
        if (!neMonOrdBool m p2 p3 p6) = true then PN.zero
        else noCpsRawNe3At nc g.e45 m p4 p5) =
      ((List.range 20).map fun m =>
        if (!neMonOrdBool m p2 p3 p6) = true then PN.zero
        else
          let t0 := nc.p0 m
          let t1 := if (g.e45 && Nat.beq p4 0 && Nat.beq p5 1) = true then (nc.pAB m).mulNat 40 else PN.zero
          let t2 := if (g.e45 && Nat.beq p4 0 && Nat.beq p5 3) = true then (nc.pAW m).mulNat 40 else PN.zero
          let t3 := if (g.e45 && Nat.beq p4 1 && Nat.beq p5 3) = true then (nc.pAW (neSwN m)).mulNat 40 else PN.zero
          let t4 := if (g.e45 && Nat.beq p4 2 && Nat.beq p5 3) = true then (nc.pIW m).mulNat 40 else PN.zero
          let t5 := if (g.e45 && Nat.beq p4 3 && Nat.beq p5 3) = true then (nc.pWW m).mulNat 20 else PN.zero
          PN.sub t0 (PN.add (PN.add t1 t2) (PN.add t3 (PN.add t4 t5)))) := by
      refine List.map_congr_left fun m hm => ?_
      rw [List.mem_range] at hm
      dsimp only [noCpsRawNe3At]
      rw [neSwBV_get hm]
      simp only [cond_eq_ite]
    cases hord : !(Nat.ble p2 p3 && Nat.ble p3 p6)
    · rw [hord] at hdisp; dsimp only [cond] at hdisp ⊢
      rw [hdisp, hbody]
    · rw [hord] at hdisp; dsimp only [cond] at hdisp ⊢
      rw [← hbody, ← hdisp]
  · rfl

theorem fastRepGraph210_eq (e01 : Bool) {s236 : Nat} (hs : s236 < 20) (s45 : Nat) :
    fastRepGraph210 e01 s236 s45 = repGraph210 e01 s236 s45 := by
  dsimp only [fastRepGraph210, repGraph210]
  rw [neTripABV_get hs, neTripBBV_get hs, neTripCBV_get hs]
  simp only [cond_eq_ite]

theorem tab210_sum_ed3_eq (sd : SliceData7) (g : Graph7) :
    (List.map (fun h =>
      match boxPermGraph7 (permH24BV.get h) g with
      | .mk gh => (boxPnSum (sd.ed3Certs.map fun ec => (noCpsRawEd3 ec gh).mulNat ec.wt)).getPN
      | .nil => PN.zero)
      (List.range 24)) =
    (List.map (fun h =>
      let gh := permGraph7P (permH24P h) g
      pnSumList (sd.ed3Certs.map fun ec => (rawEd3OrdPN ec gh).mulNat ec.wt))
      (List.range 24)) := by
  refine List.map_congr_left fun h hh => ?_
  rw [List.mem_range] at hh
  rw [permH24BV_get hh]
  generalize permH24P h = p
  rw [boxPermGraph7_val]
  generalize permGraph7P p g = gh
  dsimp only []
  rw [boxPnSum_val]
  dsimp only [SBox.getPN]
  congr 1; refine List.map_congr_left fun ec _ => ?_
  rw [noCpsRawEd3_eq]

theorem tab210_sum_ne3_eq (sd : SliceData7) (g : Graph7) :
    (List.map (fun h =>
      match boxPermGraph7 (permH24BV.get h) g with
      | .mk gh => (boxPnSum (sd.ne3Certs.map fun nc => (noCpsRawNe3 nc gh).mulNat nc.wt)).getPN
      | .nil => PN.zero)
      (List.range 24)) =
    (List.map (fun h =>
      let gh := permGraph7P (permH24P h) g
      pnSumList (sd.ne3Certs.map fun nc => (rawNe3OrdPN nc gh).mulNat nc.wt))
      (List.range 24)) := by
  refine List.map_congr_left fun h hh => ?_
  rw [List.mem_range] at hh
  rw [permH24BV_get hh]
  generalize permH24P h = p
  rw [boxPermGraph7_val]
  generalize permGraph7P p g = gh
  dsimp only []
  rw [boxPnSum_val]
  dsimp only [SBox.getPN]
  congr 1; refine List.map_congr_left fun nc _ => ?_
  rw [noCpsRawNe3_eq]

theorem checkTab210_of_allRange (sd : SliceData7)
    (h : allRange (fastTab210Row sd) 0 20 = true) :
    checkTab210 sd = true := by
  have hall := list_range_all_of_allRange (fastTab210Row sd) 20 h
  dsimp only [checkTab210]
  rw [List.all_eq_true] at hall ⊢
  intro s236 hs236
  have hrow := hall s236 hs236
  rw [List.mem_range] at hs236
  dsimp only [fastTab210Row] at hrow
  rw [List.all_eq_true] at hrow ⊢
  intro s45 hs45
  have hcell := hrow s45 hs45
  dsimp only [noCpsTab210Cell] at hcell
  rw [fastRepGraph210_eq true hs236 s45, fastRepGraph210_eq false hs236 s45] at hcell
  generalize repGraph210 true s236 s45 = gT at hcell ⊢
  generalize repGraph210 false s236 s45 = gF at hcell ⊢
  rw [sEqbPN_eq, sEqbPN_eq, tab210_sum_ed3_eq sd gT, tab210_sum_ne3_eq sd gF,
      boxPnSum_val, boxPnSum_val] at hcell
  dsimp only [SBox.getPN] at hcell
  exact hcell

-- Soundness 5: `Ed3Cert` & `Ne3Cert`
theorem noCpsAddScaled_eq (wt : Nat) :
    ∀ (a b : List PN), noCpsAddScaled wt a b = listAddScaledPN wt a b
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as_, b :: bs => by
    dsimp only [noCpsAddScaled, listAddScaledPN]
    rw [boxPN_val, noCpsAddScaled_eq wt as_ bs]

theorem noCpsZipLe_eq : ∀ (a b : List PN), noCpsZipLe a b = listZipLePN a b
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as_, b :: bs => by
    dsimp only [noCpsZipLe, listZipLePN]
    rw [sLebPN_eq, noCpsZipLe_eq as_ bs]

theorem noCpsBlossomEd_eq (p : Nat → PN) (swXY : Bool) (x0 y0 x1 y1 x2 y2 den : Nat) :
    noCpsBlossomEd p swXY x0 y0 x1 y1 x2 y2 den = blossom6EdTriList p swXY x0 y0 x1 y1 x2 y2 den := by
  have hev : ∀ xa ya za, noCpsEvalEdHom p xa ya za = .mk (evalEdHomPN p xa ya za) := by
    intro xa ya za; dsimp only [noCpsEvalEdHom, evalEdHomPN]
    simp only [boxPN_val, sMulPN_val, boxPnSum_val, fastMulPN_eq]
  cases swXY <;> simp only [noCpsBlossomEd, blossom6EdTriList, cond, Bool.false_eq_true, ↓reduceIte, hev]

theorem noCpsQuadTri_eq (a0 a1 a2 b0 b1 b2 : PN) :
    noCpsQuadTri a0 a1 a2 b0 b1 b2 = blossom6QuadTriList a0 a1 a2 b0 b1 b2 := by
  dsimp only [noCpsQuadTri, blossom6QuadTriList]
  simp only [sMulPN_val, fastMulPN_eq]

theorem fastCheckEd3Cell_eq (ec : Ed3Cert) (s t : Nat) (upper : Bool) :
    fastCheckEd3Cell ec s t upper = checkEd3TriCell ec s t upper := by
  dsimp only [fastCheckEd3Cell, checkEd3TriCell]
  simp only [cond_eq_ite]
  let den := 500 * ec.mSub
  let halfY := 10000 * den
  let yDenPN := PN.ofNat (20000 * den)
  let x0 := 181 * s; let y0 := 181 * t
  let x1 := 181 * (s + 1); let y1 := if upper = true then 181 * (t + 1) else 181 * t
  let x2 := if upper = true then 181 * s else 181 * (s + 1); let y2 := 181 * (t + 1)
  let evalCorner (w : Ed3Wit) (xk yk : Nat) : Bool × PN × PN × PN :=
    let wk := den - xk - yk
    let al := PN.add (PN.ofNat halfY) (PN.add (w.uA.mulNat (2 * wk)) (w.v.mulNat (2 * yk)))
    let be := PN.add (PN.ofNat halfY) (PN.sub (w.uB.mulNat (2 * wk)) (w.v.mulNat (2 * xk)))
    let ga := PN.sub (PN.ofNat halfY) (PN.add (w.uA.mulNat (2 * xk)) (w.uB.mulNat (2 * yk)))
    let ok := PN.zero.leb al && al.leb yDenPN && PN.zero.leb be && be.leb yDenPN && PN.zero.leb ga && ga.leb yDenPN
    (ok, al, be, ga)
  have hloop : ∀ (ws : List Ed3Wit) (wSum : Nat) (qAB qAW qBW qWW : List PN),
      noCpsEdLoopW den halfY yDenPN x0 y0 x1 y1 x2 y2 ws wSum qAB qAW qBW qWW =
      checkEd3TriCell.loopW x0 y0 x1 y1 x2 y2 evalCorner ws wSum qAB qAW qBW qWW := by
    intro ws; induction ws with
    | nil => intros; rfl
    | cons w ws ih =>
      intro wSum qAB qAW qBW qWW
      dsimp only [noCpsEdLoopW, checkEd3TriCell.loopW, noCpsEdCorner, evalCorner]
      simp only [boxPN_val, boxNat_val, cond_eq_ite, noCpsAddScaled_eq, noCpsQuadTri_eq, ih]; rfl
  rw [hloop]
  rcases checkEd3TriCell.loopW x0 y0 x1 y1 x2 y2 evalCorner
      (ec.cellWits (s * s + 2 * t + if upper = true then 1 else 0)) 0
      (List.replicate 10 PN.zero) (List.replicate 10 PN.zero)
      (List.replicate 10 PN.zero) (List.replicate 10 PN.zero) with
    ⟨_ | _, wSum, qAB, qAW, qBW, qWW⟩
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, noCpsBlossomEd_eq, noCpsZipLe_eq]
    have hall_eq : (fun v : PN => sLebPN v (PN.ofNat (6 * (500 * ec.mSub) * (500 * ec.mSub) * (500 * ec.mSub) * wSum))) =
        (fun v : PN => v.leb (PN.ofNat (6 * (500 * ec.mSub) * (500 * ec.mSub) * (500 * ec.mSub) * wSum))) := by
      funext v; exact sLebPN_eq _ _
    rw [hall_eq]
theorem checkEd3Cert_of_allRange (ec : Ed3Cert)
    (hmeta : fastEd3Meta ec = true)
    (hgrid : allRange (fastEd3Row ec) 0 ec.mSub = true) :
    checkEd3Cert ec = true := by
  dsimp only [checkEd3Cert]
  dsimp only [fastEd3Meta] at hmeta
  have hm_eq : ((List.range 10).all fun m =>
      sEqbPN (ec.p0 m) (ec.p0 (edSwBV.get m)) &&
      sEqbPN (ec.pAB m) (ec.pAB (edSwBV.get m)) &&
      sEqbPN (ec.pWW m) (ec.pWW (edSwBV.get m))) =
    ((List.range 10).all fun m =>
      (ec.p0 m).eqb (ec.p0 (edSwN m)) &&
      (ec.pAB m).eqb (ec.pAB (edSwN m)) &&
      (ec.pWW m).eqb (ec.pWW (edSwN m))) := by
    have hr10 : List.range 10 = [0,1,2,3,4,5,6,7,8,9] := rfl
    rw [hr10]; simp only [List.all, sEqbPN_eq]; rfl
  rw [hm_eq] at hmeta
  rw [Bool.and_eq_true]
  refine ⟨hmeta, ?_⟩
  have hall := list_range_all_of_allRange (fastEd3Row ec) ec.mSub hgrid
  rw [List.all_eq_true] at hall ⊢
  intro s hs
  have hrow := hall s hs
  dsimp only [fastEd3Row] at hrow
  rw [List.all_eq_true] at hrow ⊢
  intro t ht
  have hcell := hrow t ht
  simp only [fastCheckEd3Cell_eq, cond_eq_ite] at hcell
  exact hcell

theorem noCpsBlossomNe_eq (p : Nat → PN) (swAB : Bool) (c0 c1 c2 c3 : PN × PN × PN × PN) :
    noCpsBlossomNe p swAB c0 c1 c2 c3 = blossom6NeTetList p swAB c0 c1 c2 c3 := by
  have hev : ∀ a b i w, noCpsEvalNeHom p a b i w = .mk (evalNeHomPN p a b i w) := by
    intro a b i w; dsimp only [noCpsEvalNeHom, evalNeHomPN]
    simp only [boxPN_val, sMulPN_val, boxPnSum_val, fastMulPN_eq]
  cases swAB <;> simp only [noCpsBlossomNe, blossom6NeTetList, cond, Bool.false_eq_true, ↓reduceIte, hev]

theorem noCpsQuadTet_eq (a0 a1 a2 a3 b0 b1 b2 b3 : PN) :
    noCpsQuadTet a0 a1 a2 a3 b0 b1 b2 b3 = blossom6QuadTetList a0 a1 a2 a3 b0 b1 b2 b3 := by
  dsimp only [noCpsQuadTet, blossom6QuadTetList]
  simp only [sMulPN_val, fastMulPN_eq]

theorem boxKfCorner_val (den x y z : Nat) : boxKfCorner den x y z = .mk (kfCornerPN den x y z) := by
  dsimp only [boxKfCorner, kfCornerPN]
  simp only [boxNat_val]

theorem fastCheckNe3Cell_eq (nc : Ne3Cert) (x y z : Nat) {qi : Nat} (hqi : qi < 6) :
    fastCheckNe3Cell nc x y z qi = checkNe3TetCell nc x y z qi := by
  dsimp only [fastCheckNe3Cell, checkNe3TetCell]
  rw [perm3BV_get hqi]
  rcases hq : perm3P qi with ⟨q0, q1, q2⟩
  dsimp only []
  simp only [cond_eq_ite]
  split
  · rfl
  · simp only [boxKfCorner_val]
    let den := 500 * nc.kSub
    let halfY := 10000 * den
    let yDenPN := PN.ofNat (20000 * den)
    let x1 := x + kfStepX q0; let y1 := y + kfStepY q0; let z1 := z + kfStepZ q0
    let x2 := x1 + kfStepX q1; let y2 := y1 + kfStepY q1; let z2 := z1 + kfStepZ q1
    let x3 := x2 + kfStepX q2; let y3 := y2 + kfStepY q2; let z3 := z2 + kfStepZ q2
    let c0 := kfCornerPN den x y z
    let c1 := kfCornerPN den x1 y1 z1
    let c2 := kfCornerPN den x2 y2 z2
    let c3 := kfCornerPN den x3 y3 z3
    let evalCorner (w : Ne3Wit) (c : PN × PN × PN × PN) : Bool × PN × PN × PN × PN :=
      let av := c.1.pos; let bv := c.2.1.pos; let iv := c.2.2.1.pos; let wv := c.2.2.2.pos
      let yA := PN.add (PN.ofNat halfY) (PN.add (w.lAW.mulNat (2 * wv)) (PN.add (w.lAB.mulNat (2 * bv)) (w.lAI.mulNat (2 * iv))))
      let yB := PN.add (PN.ofNat halfY) (PN.add (PN.sub (w.lBW.mulNat (2 * wv)) (w.lAB.mulNat (2 * av))) (w.lBI.mulNat (2 * iv)))
      let yI := PN.add (PN.ofNat halfY) (PN.sub (w.lIW.mulNat (2 * wv)) (PN.add (w.lAI.mulNat (2 * av)) (w.lBI.mulNat (2 * bv))))
      let yW := PN.sub (PN.ofNat halfY) (PN.add (w.lAW.mulNat (2 * av)) (PN.add (w.lBW.mulNat (2 * bv)) (w.lIW.mulNat (2 * iv))))
      let ok := PN.zero.leb yA && yA.leb yDenPN && PN.zero.leb yB && yB.leb yDenPN &&
                PN.zero.leb yI && yI.leb yDenPN && PN.zero.leb yW && yW.leb yDenPN
      (ok, yA, yB, yI, yW)
    have hloop : ∀ (ws : List Ne3Wit) (wSum : Nat) (qAB qAW qBW qIW qWW : List PN),
        noCpsNeLoopW halfY yDenPN c0 c1 c2 c3 ws wSum qAB qAW qBW qIW qWW =
        checkNe3TetCell.loopW c0 c1 c2 c3 evalCorner ws wSum qAB qAW qBW qIW qWW := by
      intro ws; induction ws with
      | nil => intros; rfl
      | cons w ws ih =>
        intro wSum qAB qAW qBW qIW qWW
        dsimp only [noCpsNeLoopW, checkNe3TetCell.loopW, noCpsNeCorner, evalCorner]
        simp only [boxPN_val, boxNat_val, cond_eq_ite, noCpsAddScaled_eq, noCpsQuadTet_eq, ih]; rfl
    rw [hloop]
    rcases checkNe3TetCell.loopW c0 c1 c2 c3 evalCorner
        (nc.cellWits (((x * nc.kSub + y) * nc.kSub + z) * 6 + qi)) 0
        (List.replicate 20 PN.zero) (List.replicate 20 PN.zero)
        (List.replicate 20 PN.zero) (List.replicate 20 PN.zero) (List.replicate 20 PN.zero) with
      ⟨_ | _, wSum, qAB, qAW, qBW, qIW, qWW⟩
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, noCpsBlossomNe_eq, noCpsZipLe_eq]
      have hall_eq : (fun v : PN => sLebPN v (PN.ofNat (6 * (500 * nc.kSub) * (500 * nc.kSub) * (500 * nc.kSub) * wSum))) =
          (fun v : PN => v.leb (PN.ofNat (6 * (500 * nc.kSub) * (500 * nc.kSub) * (500 * nc.kSub) * wSum))) := by
        funext v; exact sLebPN_eq _ _
      rw [hall_eq]

theorem fastNe3XRow_of_allRange (nc : Ne3Cert) (x : Nat)
    (h : allRange (fastNe3XY nc x) 0 (x + 1) = true) :
    fastNe3XRow nc x = true :=
  list_range_all_of_allRange (fastNe3XY nc x) (x + 1) h

theorem checkNe3Cert_of_allRange (nc : Ne3Cert)
    (hmeta : fastNe3Meta nc = true)
    (hgrid : allRange (fastNe3XRow nc) 0 nc.kSub = true) :
    checkNe3Cert nc = true := by
  dsimp only [checkNe3Cert]
  dsimp only [fastNe3Meta] at hmeta
  have hm_eq : ((List.range 20).all fun m =>
      sEqbPN (nc.p0 m) (nc.p0 (neSwBV.get m)) &&
      sEqbPN (nc.pAB m) (nc.pAB (neSwBV.get m)) &&
      sEqbPN (nc.pIW m) (nc.pIW (neSwBV.get m)) &&
      sEqbPN (nc.pWW m) (nc.pWW (neSwBV.get m))) =
    ((List.range 20).all fun m =>
      (nc.p0 m).eqb (nc.p0 (neSwN m)) &&
      (nc.pAB m).eqb (nc.pAB (neSwN m)) &&
      (nc.pIW m).eqb (nc.pIW (neSwN m)) &&
      (nc.pWW m).eqb (nc.pWW (neSwN m))) := by
    have hr20 : List.range 20 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] := rfl
    rw [hr20]; simp only [List.all, sEqbPN_eq]; rfl
  rw [hm_eq] at hmeta
  rw [Bool.and_eq_true]
  refine ⟨hmeta, ?_⟩
  have hall := list_range_all_of_allRange (fastNe3XRow nc) nc.kSub hgrid
  rw [List.all_eq_true] at hall ⊢
  intro x hx
  have hxrow := hall x hx
  dsimp only [fastNe3XRow] at hxrow
  rw [List.all_eq_true] at hxrow ⊢
  intro y hy
  have hyrow := hxrow y hy
  dsimp only [fastNe3XY] at hyrow
  rw [List.all_eq_true] at hyrow ⊢
  intro z hz
  have hzrow := hyrow z hz
  rw [List.all_eq_true] at hzrow ⊢
  intro qi hqi
  have hcell := hzrow qi hqi
  rw [List.mem_range] at hqi
  rw [fastCheckNe3Cell_eq nc x y z hqi] at hcell
  exact hcell

-- Soundness 6: `Slack7`!
theorem pack6N_lt64 (b0 b1 b2 b3 b4 b5 : Bool) : pack6N b0 b1 b2 b3 b4 b5 < 64 := by
  dsimp only [pack6N]
  have h0 : (if b0 = true then 1 else 0) ≤ 1 := by cases b0 <;> decide
  have h1 : (if b1 = true then 2 else 0) ≤ 2 := by cases b1 <;> decide
  have h2 : (if b2 = true then 4 else 0) ≤ 4 := by cases b2 <;> decide
  have h3 : (if b3 = true then 8 else 0) ≤ 8 := by cases b3 <;> decide
  have h4 : (if b4 = true then 16 else 0) ≤ 16 := by cases b4 <;> decide
  have h5 : (if b5 = true then 32 else 0) ≤ 32 := by cases b5 <;> decide
  omega

theorem packR3N_lt8 (r : Root3) : packR3N r < 8 := by
  dsimp only [packR3N, mask3N]
  cases r.r01 <;> cases r.r02 <;> cases r.r12 <;> decide

theorem packR5N_lt1024 (r : Root5) : packR5N r < 1024 := by
  dsimp only [packR5N, pack10N]
  have h0 : (if r.r01 = true then 1 else 0) ≤ 1 := by cases r.r01 <;> decide
  have h1 : (if r.r02 = true then 2 else 0) ≤ 2 := by cases r.r02 <;> decide
  have h2 : (if r.r03 = true then 4 else 0) ≤ 4 := by cases r.r03 <;> decide
  have h3 : (if r.r04 = true then 8 else 0) ≤ 8 := by cases r.r04 <;> decide
  have h4 : (if r.r12 = true then 16 else 0) ≤ 16 := by cases r.r12 <;> decide
  have h5 : (if r.r13 = true then 32 else 0) ≤ 32 := by cases r.r13 <;> decide
  have h6 : (if r.r14 = true then 64 else 0) ≤ 64 := by cases r.r14 <;> decide
  have h7 : (if r.r23 = true then 128 else 0) ≤ 128 := by cases r.r23 <;> decide
  have h8 : (if r.r24 = true then 256 else 0) ≤ 256 := by cases r.r24 <;> decide
  have h9 : (if r.r34 = true then 512 else 0) ≤ 512 := by cases r.r34 <;> decide
  omega

theorem fastEvalSlot70PN_eq : fastEvalSlot70PN = evalSlot70PN := by
  funext sd g
  dsimp only [fastEvalSlot70PN, evalSlot70PN, fR1N]
  simp only [strictNat_eq, fR1MaskBV_get (pack6N_lt64 _ _ _ _ _ _)]

theorem fastEvalSlot105PN_eq : fastEvalSlot105PN = evalSlot105PN := by
  funext sd g
  dsimp only [fastEvalSlot105PN, evalSlot105PN]
  have hm := packR3N_lt8 (root3Of g)
  rw [canonR3InfoBV_get hm]
  have hqi : (canonR3InfoP (packR3N (root3Of g))).2 < 6 := by
    have hall : (List.range 8).all (fun i => Nat.blt (canonR3InfoP i).2 6) = true := by decide
    exact nat_lt_of_blt (List.all_eq_true.mp hall _ (List.mem_range.mpr hm))
  rcases hinfo : canonR3InfoP (packR3N (root3Of g)) with ⟨b, qi⟩
  rw [hinfo] at hqi
  dsimp only [] at hqi ⊢
  rw [perm3BV_get hqi]
  rcases perm3P qi with ⟨q0, q1, q2⟩
  simp only [strictNat_eq]

theorem fastEvalSlot210PN_eq : fastEvalSlot210PN = evalSlot210PN := by
  funext sd g
  dsimp only [fastEvalSlot210PN, evalSlot210PN, st236Of, st45Of]
  have h64 : part01N g.e02 g.e12 * 16 + part01N g.e03 g.e13 * 4 + part01N g.e06 g.e16 < 64 := by
    have := part01N_lt4 g.e02 g.e12; have := part01N_lt4 g.e03 g.e13; have := part01N_lt4 g.e06 g.e16
    omega
  have h16 : part01N g.e04 g.e14 * 4 + part01N g.e05 g.e15 < 16 := by
    have := part01N_lt4 g.e04 g.e14; have := part01N_lt4 g.e05 g.e15
    omega
  simp only [strictNat_eq, trip4Of64BV_get h64, pair4Of16BV_get h16, cond_eq_ite]

theorem fastEvalSlot21PN_eq : fastEvalSlot21PN = evalSlot21PN := by
  funext sd g
  dsimp only [fastEvalSlot21PN, evalSlot21PN]
  have hm := packR5N_lt1024 (root5Of g)
  rw [canonR5InfoBV_get hm]
  have hqi : (canonR5InfoP (packR5N (root5Of g))).2 < 120 := by
    have hall : (List.range 1024).all (fun i => Nat.blt (canonR5InfoP i).2 120) = true := by decide
    exact nat_lt_of_blt (List.all_eq_true.mp hall _ (List.mem_range.mpr hm))
  rcases hinfo : canonR5InfoP (packR5N (root5Of g)) with ⟨b, qi⟩
  rw [hinfo] at hqi
  dsimp only [] at hqi ⊢
  rw [perm5BV_get hqi]
  rcases perm5P qi with ⟨q0, q1, q2, q3, q4⟩
  simp only [strictNat_eq, cond_eq_ite]

theorem fastEvalSlack7PN_eq (sd : SliceData7) (g : Graph7) :
    fastEvalSlack7PN sd g = evalSlack7PN sd g := by
  have h70 : fastSum70DirectPN sd g = sum70DirectPN sd g := by
    dsimp only [fastSum70DirectPN, sum70DirectPN,
      fastSum70DirectPN_c0, fastSum70DirectPN_c1, fastSum70DirectPN_c2, fastSum70DirectPN_c3, fastSum70DirectPN_c4,
      sum70DirectPN_c0, sum70DirectPN_c1, sum70DirectPN_c2, sum70DirectPN_c3, sum70DirectPN_c4]
    rw [fastEvalSlot70PN_eq]
  have h105 : fastSum105DirectPN sd g = sum105DirectPN sd g := by
    dsimp only [fastSum105DirectPN, sum105DirectPN,
      fastSum105DirectPN_c0, fastSum105DirectPN_c1, fastSum105DirectPN_c2, fastSum105DirectPN_c3,
      fastSum105DirectPN_c4, fastSum105DirectPN_c5, fastSum105DirectPN_c6,
      sum105DirectPN_c0, sum105DirectPN_c1, sum105DirectPN_c2, sum105DirectPN_c3,
      sum105DirectPN_c4, sum105DirectPN_c5, sum105DirectPN_c6]
    rw [fastEvalSlot105PN_eq]
  have h210 : fastSum210DirectPN sd g = sum210DirectPN sd g := by
    dsimp only [fastSum210DirectPN, sum210DirectPN,
      fastSum210DirectPN_c0, fastSum210DirectPN_c1, fastSum210DirectPN_c2, fastSum210DirectPN_c3,
      fastSum210DirectPN_c4, fastSum210DirectPN_c5, fastSum210DirectPN_c6, fastSum210DirectPN_c7,
      fastSum210DirectPN_c8, fastSum210DirectPN_c9, fastSum210DirectPN_c10, fastSum210DirectPN_c11,
      fastSum210DirectPN_c12, fastSum210DirectPN_c13,
      sum210DirectPN_c0, sum210DirectPN_c1, sum210DirectPN_c2, sum210DirectPN_c3,
      sum210DirectPN_c4, sum210DirectPN_c5, sum210DirectPN_c6, sum210DirectPN_c7,
      sum210DirectPN_c8, sum210DirectPN_c9, sum210DirectPN_c10, sum210DirectPN_c11,
      sum210DirectPN_c12, sum210DirectPN_c13]
    rw [fastEvalSlot210PN_eq]
  have h21 : fastSum21DirectPN sd g = sum21DirectPN sd g := by
    dsimp only [fastSum21DirectPN, sum21DirectPN,
      fastSum21DirectPN_c0, fastSum21DirectPN_c1, sum21DirectPN_c0, sum21DirectPN_c1]
    rw [fastEvalSlot21PN_eq]
  dsimp only [fastEvalSlack7PN, evalSlack7PN]
  simp only [boxPN_val, h70, h105, h210, h21]

theorem checkSlack7_of_fast (sd : SliceData7) (lo len : Nat) (hhi : lo + len ≤ 107)
    (h : fastCheckSlack7 sd lo len = true) :
    checkSlack7 sd lo len = true := by
  dsimp only [fastCheckSlack7, checkSlack7] at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro i hi
  have hcell := h i hi
  rw [List.mem_range] at hi
  rw [canonG7BV_get (by omega), fastEvalSlack7PN_eq, boxPN_val] at hcell
  exact hcell

theorem checkSlack7_append (sd : SliceData7) (lo a b : Nat)
    (h1 : checkSlack7 sd lo a = true) (h2 : checkSlack7 sd (lo + a) b = true) :
    checkSlack7 sd lo (a + b) = true := by
  dsimp only [checkSlack7] at h1 h2 ⊢
  rw [List.all_eq_true] at h1 h2 ⊢
  intro i hi; rw [List.mem_range] at hi
  by_cases hlt : i < a
  · exact h1 i (List.mem_range.mpr hlt)
  · have h2i := h2 (i - a) (List.mem_range.mpr (by omega))
    rw [show lo + a + (i - a) = lo + i by omega] at h2i
    exact h2i

end Erdos128Flag7
