module

public import Erdos128Const40.Flag7DefsInit

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

namespace Erdos128Flag7

/-! ### Signed-`Nat` (`PN`) Exact Arithmetic -/

structure PN where
  pos : Nat
  neg : Nat
  deriving DecidableEq

@[inline] def PN.zero : PN := ⟨0, 0⟩
@[inline] def PN.ofNat (n : Nat) : PN := ⟨n, 0⟩
@[inline] def PN.ofNegNat (n : Nat) : PN := ⟨0, n⟩
@[inline] def PN.add (a b : PN) : PN := ⟨a.pos + b.pos, a.neg + b.neg⟩
@[inline] def PN.sub (a b : PN) : PN := ⟨a.pos + b.neg, a.neg + b.pos⟩
@[inline] def PN.negate (a : PN) : PN := ⟨a.neg, a.pos⟩
@[inline] def PN.mulNat (k : Nat) (a : PN) : PN := ⟨k * a.pos, k * a.neg⟩
@[inline] def PN.mul (a b : PN) : PN := ⟨a.pos * b.pos + a.neg * b.neg, a.pos * b.neg + a.neg * b.pos⟩
@[inline] def PN.eqb (a b : PN) : Bool := Nat.beq (a.pos + b.neg) (b.pos + a.neg)
@[inline] def PN.leb (a b : PN) : Bool := Nat.ble (a.pos + b.neg) (b.pos + a.neg)

def pnSumList : List PN → PN
  | [] => PN.zero
  | x :: xs => PN.add x (pnSumList xs)

def matFromSqPN (sq : List (Nat → PN)) (i j : Nat) : PN :=
  pnSumList (sq.map fun v => (v i).mul (v j))

@[inline] def symAt (f : Nat → Nat → PN) (i j : Nat) : PN :=
  if Nat.ble i j then f i j else f j i

/-! ### Certificate Data Structures (`S3Cut`, `Deg6Cut`, `R5Cut`, `Ed3Cert`, `Ne3Cert`, `SliceData7`) -/

structure S3Cut where
  b : Nat
  cellMask : Nat
  kind : Nat
  an : Nat
  ad : Nat
  wt : Nat

structure Deg6Cut where
  b : Nat
  m0 : Nat
  wt : Nat

structure R5Cut where
  b : Nat
  cellMask : Nat
  kind : Nat
  an : Nat
  ad : Nat
  wt : Nat

structure Ed3Wit where
  uA : PN
  uB : PN
  v : PN
  wt : Nat

structure Ed3Cert where
  mSub : Nat
  p0 : Nat → PN
  pAB : Nat → PN
  pAW : Nat → PN
  pWW : Nat → PN
  cellWits : Nat → List Ed3Wit
  wt : Nat

structure Ne3Wit where
  lAW : PN
  lBW : PN
  lIW : PN
  lAB : PN
  lAI : PN
  lBI : PN
  wt : Nat

structure Ne3Cert where
  kSub : Nat
  p0 : Nat → PN
  pAB : Nat → PN
  pAW : Nat → PN
  pIW : Nat → PN
  pWW : Nat → PN
  cellWits : Nat → List Ne3Wit
  wt : Nat

structure SliceData7 where
  p0_400 : Nat
  p1_400 : Nat
  sqR1 : List (Nat → PN)
  wR1 : Nat → Nat → PN
  sqR3 : Nat → List (Nat → PN)
  wR3Raw : Nat → Nat → Nat → PN
  wR3Sym : Nat → Nat → Nat → PN
  sqR5 : Nat → List (Nat → PN)
  wR5Raw : Nat → Nat → Nat → PN
  wR5Sym : Nat → Nat → Nat → PN
  lam_le : Nat → Nat
  lam_ge : Nat → Nat
  s3Cuts : List S3Cut
  deg6Cuts : List Deg6Cut
  r5Cuts : List R5Cut
  ed3Certs : List Ed3Cert
  ne3Certs : List Ne3Cert
  tab105 : Nat → Nat → Nat → PN
  tab210 : Bool → Nat → Nat → PN
  tab21 : Nat → Nat → Nat → Bool → PN

def edSwN (i : Nat) : Nat := (if Nat.ble i 4 then (if Nat.ble i 2 then (if Nat.ble i 1 then (if Nat.ble i 0 then 0 else 2) else 1) else (if Nat.ble i 3 then 5 else 4)) else (if Nat.ble i 7 then (if Nat.ble i 6 then (if Nat.ble i 5 then 3 else 9) else 8) else (if Nat.ble i 8 then 7 else 6)))

def neSwN (i : Nat) : Nat := (if Nat.ble i 9 then (if Nat.ble i 4 then (if Nat.ble i 2 then (if Nat.ble i 1 then (if Nat.ble i 0 then 10 else 4) else 11) else (if Nat.ble i 3 then 12 else 1)) else (if Nat.ble i 7 then (if Nat.ble i 6 then (if Nat.ble i 5 then 5 else 6) else 13) else (if Nat.ble i 8 then 14 else 15))) else (if Nat.ble i 14 then (if Nat.ble i 12 then (if Nat.ble i 11 then (if Nat.ble i 10 then 0 else 2) else 3) else (if Nat.ble i 13 then 7 else 8)) else (if Nat.ble i 17 then (if Nat.ble i 16 then (if Nat.ble i 15 then 9 else 16) else 17) else (if Nat.ble i 18 then 18 else 19))))

def trip4Of64 (i : Nat) : Nat := (if Nat.ble i 31 then (if Nat.ble i 15 then (if Nat.ble i 7 then (if Nat.ble i 3 then (if Nat.ble i 1 then (if Nat.ble i 0 then 0 else 1) else (if Nat.ble i 2 then 2 else 3)) else (if Nat.ble i 5 then (if Nat.ble i 4 then 1 else 4) else (if Nat.ble i 6 then 5 else 6))) else (if Nat.ble i 11 then (if Nat.ble i 9 then (if Nat.ble i 8 then 2 else 5) else (if Nat.ble i 10 then 7 else 8)) else (if Nat.ble i 13 then (if Nat.ble i 12 then 3 else 6) else (if Nat.ble i 14 then 8 else 9)))) else (if Nat.ble i 23 then (if Nat.ble i 19 then (if Nat.ble i 17 then (if Nat.ble i 16 then 1 else 4) else (if Nat.ble i 18 then 5 else 6)) else (if Nat.ble i 21 then (if Nat.ble i 20 then 4 else 10) else (if Nat.ble i 22 then 11 else 12))) else (if Nat.ble i 27 then (if Nat.ble i 25 then (if Nat.ble i 24 then 5 else 11) else (if Nat.ble i 26 then 13 else 14)) else (if Nat.ble i 29 then (if Nat.ble i 28 then 6 else 12) else (if Nat.ble i 30 then 14 else 15))))) else (if Nat.ble i 47 then (if Nat.ble i 39 then (if Nat.ble i 35 then (if Nat.ble i 33 then (if Nat.ble i 32 then 2 else 5) else (if Nat.ble i 34 then 7 else 8)) else (if Nat.ble i 37 then (if Nat.ble i 36 then 5 else 11) else (if Nat.ble i 38 then 13 else 14))) else (if Nat.ble i 43 then (if Nat.ble i 41 then (if Nat.ble i 40 then 7 else 13) else (if Nat.ble i 42 then 16 else 17)) else (if Nat.ble i 45 then (if Nat.ble i 44 then 8 else 14) else (if Nat.ble i 46 then 17 else 18)))) else (if Nat.ble i 55 then (if Nat.ble i 51 then (if Nat.ble i 49 then (if Nat.ble i 48 then 3 else 6) else (if Nat.ble i 50 then 8 else 9)) else (if Nat.ble i 53 then (if Nat.ble i 52 then 6 else 12) else (if Nat.ble i 54 then 14 else 15))) else (if Nat.ble i 59 then (if Nat.ble i 57 then (if Nat.ble i 56 then 8 else 14) else (if Nat.ble i 58 then 17 else 18)) else (if Nat.ble i 61 then (if Nat.ble i 60 then 9 else 15) else (if Nat.ble i 62 then 18 else 19))))))

def pair4Of16 (i : Nat) : Nat := (if Nat.ble i 7 then (if Nat.ble i 3 then (if Nat.ble i 1 then (if Nat.ble i 0 then 0 else 1) else (if Nat.ble i 2 then 2 else 3)) else (if Nat.ble i 5 then (if Nat.ble i 4 then 1 else 4) else (if Nat.ble i 6 then 5 else 6))) else (if Nat.ble i 11 then (if Nat.ble i 9 then (if Nat.ble i 8 then 2 else 5) else (if Nat.ble i 10 then 7 else 8)) else (if Nat.ble i 13 then (if Nat.ble i 12 then 3 else 6) else (if Nat.ble i 14 then 8 else 9))))

def neTripA (i : Nat) : Nat := (if Nat.ble i 9 then 0 else (if Nat.ble i 14 then 1 else (if Nat.ble i 17 then (if Nat.ble i 16 then (if Nat.ble i 15 then 1 else 2) else 2) else (if Nat.ble i 18 then 2 else 3))))

def neTripB (i : Nat) : Nat := (if Nat.ble i 9 then (if Nat.ble i 4 then (if Nat.ble i 2 then 0 else (if Nat.ble i 3 then 0 else 1)) else (if Nat.ble i 7 then (if Nat.ble i 6 then 1 else 2) else (if Nat.ble i 8 then 2 else 3))) else (if Nat.ble i 14 then (if Nat.ble i 12 then 1 else 2) else (if Nat.ble i 17 then (if Nat.ble i 16 then (if Nat.ble i 15 then 3 else 2) else 2) else 3)))

def neTripC (i : Nat) : Nat := (if Nat.ble i 9 then (if Nat.ble i 4 then (if Nat.ble i 2 then (if Nat.ble i 1 then (if Nat.ble i 0 then 0 else 1) else 2) else (if Nat.ble i 3 then 3 else 1)) else (if Nat.ble i 7 then (if Nat.ble i 6 then (if Nat.ble i 5 then 2 else 3) else 2) else 3)) else (if Nat.ble i 14 then (if Nat.ble i 12 then (if Nat.ble i 11 then (if Nat.ble i 10 then 1 else 2) else 3) else (if Nat.ble i 13 then 2 else 3)) else (if Nat.ble i 17 then (if Nat.ble i 16 then (if Nat.ble i 15 then 3 else 2) else 3) else 3)))

def pair4Lo (i : Nat) : Nat := (if Nat.ble i 4 then (if Nat.ble i 2 then 0 else (if Nat.ble i 3 then 0 else 1)) else (if Nat.ble i 7 then (if Nat.ble i 6 then 1 else 2) else (if Nat.ble i 8 then 2 else 3)))

def pair4Hi (i : Nat) : Nat := (if Nat.ble i 4 then (if Nat.ble i 2 then (if Nat.ble i 1 then (if Nat.ble i 0 then 0 else 1) else 2) else (if Nat.ble i 3 then 3 else 1)) else (if Nat.ble i 7 then (if Nat.ble i 6 then (if Nat.ble i 5 then 2 else 3) else 2) else 3))

def witSort236H (i : Nat) : Nat := (if Nat.ble i 31 then (if Nat.ble i 15 then (if Nat.ble i 7 then (if Nat.ble i 3 then 0 else (if Nat.ble i 5 then (if Nat.ble i 4 then 1 else 0) else 0)) else (if Nat.ble i 11 then (if Nat.ble i 9 then 1 else 0) else (if Nat.ble i 13 then 1 else (if Nat.ble i 14 then 1 else 0)))) else (if Nat.ble i 23 then (if Nat.ble i 19 then (if Nat.ble i 17 then (if Nat.ble i 16 then 3 else 2) else 2) else (if Nat.ble i 21 then (if Nat.ble i 20 then 4 else 0) else 0)) else (if Nat.ble i 27 then (if Nat.ble i 25 then (if Nat.ble i 24 then 4 else 1) else 0) else (if Nat.ble i 29 then (if Nat.ble i 28 then 4 else 1) else (if Nat.ble i 30 then 1 else 0))))) else (if Nat.ble i 47 then (if Nat.ble i 39 then (if Nat.ble i 35 then (if Nat.ble i 33 then 3 else 2) else (if Nat.ble i 37 then (if Nat.ble i 36 then 5 else 3) else 2)) else (if Nat.ble i 43 then (if Nat.ble i 41 then 4 else 0) else (if Nat.ble i 45 then 4 else (if Nat.ble i 46 then 1 else 0)))) else (if Nat.ble i 55 then (if Nat.ble i 51 then (if Nat.ble i 49 then 3 else (if Nat.ble i 50 then 3 else 2)) else (if Nat.ble i 53 then (if Nat.ble i 52 then 5 else 3) else (if Nat.ble i 54 then 3 else 2))) else (if Nat.ble i 59 then (if Nat.ble i 57 then 5 else (if Nat.ble i 58 then 3 else 2)) else (if Nat.ble i 61 then 4 else (if Nat.ble i 62 then 4 else 0))))))

def mulH24N (a b : Nat) : Nat := (if Nat.ble a 11 then (if Nat.ble a 5 then (if Nat.ble a 2 then (if Nat.ble a 1 then (if Nat.ble a 0 then (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 0 else 1) else 2) else (if Nat.ble b 4 then (if Nat.ble b 3 then 3 else 4) else 5)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 6 else 7) else 8) else (if Nat.ble b 10 then (if Nat.ble b 9 then 9 else 10) else 11))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 12 else 13) else 14) else (if Nat.ble b 16 then (if Nat.ble b 15 then 15 else 16) else 17)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 18 else 19) else 20) else (if Nat.ble b 22 then (if Nat.ble b 21 then 21 else 22) else 23)))) else (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 1 else 0) else 4) else (if Nat.ble b 4 then (if Nat.ble b 3 then 5 else 2) else 3)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 7 else 6) else 10) else (if Nat.ble b 10 then (if Nat.ble b 9 then 11 else 8) else 9))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 13 else 12) else 16) else (if Nat.ble b 16 then (if Nat.ble b 15 then 17 else 14) else 15)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 19 else 18) else 22) else (if Nat.ble b 22 then (if Nat.ble b 21 then 23 else 20) else 21))))) else (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 2 else 3) else 0) else (if Nat.ble b 4 then (if Nat.ble b 3 then 1 else 5) else 4)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 8 else 9) else 6) else (if Nat.ble b 10 then (if Nat.ble b 9 then 7 else 11) else 10))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 14 else 15) else 12) else (if Nat.ble b 16 then (if Nat.ble b 15 then 13 else 17) else 16)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 20 else 21) else 18) else (if Nat.ble b 22 then (if Nat.ble b 21 then 19 else 23) else 22))))) else (if Nat.ble a 4 then (if Nat.ble a 3 then (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 3 else 2) else 5) else (if Nat.ble b 4 then (if Nat.ble b 3 then 4 else 0) else 1)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 9 else 8) else 11) else (if Nat.ble b 10 then (if Nat.ble b 9 then 10 else 6) else 7))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 15 else 14) else 17) else (if Nat.ble b 16 then (if Nat.ble b 15 then 16 else 12) else 13)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 21 else 20) else 23) else (if Nat.ble b 22 then (if Nat.ble b 21 then 22 else 18) else 19)))) else (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 4 else 5) else 1) else (if Nat.ble b 4 then (if Nat.ble b 3 then 0 else 3) else 2)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 10 else 11) else 7) else (if Nat.ble b 10 then (if Nat.ble b 9 then 6 else 9) else 8))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 16 else 17) else 13) else (if Nat.ble b 16 then (if Nat.ble b 15 then 12 else 15) else 14)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 22 else 23) else 19) else (if Nat.ble b 22 then (if Nat.ble b 21 then 18 else 21) else 20))))) else (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 5 else 4) else 3) else (if Nat.ble b 4 then (if Nat.ble b 3 then 2 else 1) else 0)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 11 else 10) else 9) else (if Nat.ble b 10 then (if Nat.ble b 9 then 8 else 7) else 6))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 17 else 16) else 15) else (if Nat.ble b 16 then (if Nat.ble b 15 then 14 else 13) else 12)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 23 else 22) else 21) else (if Nat.ble b 22 then (if Nat.ble b 21 then 20 else 19) else 18)))))) else (if Nat.ble a 8 then (if Nat.ble a 7 then (if Nat.ble a 6 then (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 6 else 7) else 8) else (if Nat.ble b 4 then (if Nat.ble b 3 then 9 else 10) else 11)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 0 else 1) else 2) else (if Nat.ble b 10 then (if Nat.ble b 9 then 3 else 4) else 5))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 18 else 19) else 20) else (if Nat.ble b 16 then (if Nat.ble b 15 then 21 else 22) else 23)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 12 else 13) else 14) else (if Nat.ble b 22 then (if Nat.ble b 21 then 15 else 16) else 17)))) else (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 7 else 6) else 10) else (if Nat.ble b 4 then (if Nat.ble b 3 then 11 else 8) else 9)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 1 else 0) else 4) else (if Nat.ble b 10 then (if Nat.ble b 9 then 5 else 2) else 3))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 19 else 18) else 22) else (if Nat.ble b 16 then (if Nat.ble b 15 then 23 else 20) else 21)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 13 else 12) else 16) else (if Nat.ble b 22 then (if Nat.ble b 21 then 17 else 14) else 15))))) else (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 8 else 9) else 6) else (if Nat.ble b 4 then (if Nat.ble b 3 then 7 else 11) else 10)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 2 else 3) else 0) else (if Nat.ble b 10 then (if Nat.ble b 9 then 1 else 5) else 4))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 20 else 21) else 18) else (if Nat.ble b 16 then (if Nat.ble b 15 then 19 else 23) else 22)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 14 else 15) else 12) else (if Nat.ble b 22 then (if Nat.ble b 21 then 13 else 17) else 16))))) else (if Nat.ble a 10 then (if Nat.ble a 9 then (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 9 else 8) else 11) else (if Nat.ble b 4 then (if Nat.ble b 3 then 10 else 6) else 7)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 3 else 2) else 5) else (if Nat.ble b 10 then (if Nat.ble b 9 then 4 else 0) else 1))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 21 else 20) else 23) else (if Nat.ble b 16 then (if Nat.ble b 15 then 22 else 18) else 19)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 15 else 14) else 17) else (if Nat.ble b 22 then (if Nat.ble b 21 then 16 else 12) else 13)))) else (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 10 else 11) else 7) else (if Nat.ble b 4 then (if Nat.ble b 3 then 6 else 9) else 8)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 4 else 5) else 1) else (if Nat.ble b 10 then (if Nat.ble b 9 then 0 else 3) else 2))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 22 else 23) else 19) else (if Nat.ble b 16 then (if Nat.ble b 15 then 18 else 21) else 20)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 16 else 17) else 13) else (if Nat.ble b 22 then (if Nat.ble b 21 then 12 else 15) else 14))))) else (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 11 else 10) else 9) else (if Nat.ble b 4 then (if Nat.ble b 3 then 8 else 7) else 6)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 5 else 4) else 3) else (if Nat.ble b 10 then (if Nat.ble b 9 then 2 else 1) else 0))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 23 else 22) else 21) else (if Nat.ble b 16 then (if Nat.ble b 15 then 20 else 19) else 18)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 17 else 16) else 15) else (if Nat.ble b 22 then (if Nat.ble b 21 then 14 else 13) else 12))))))) else (if Nat.ble a 17 then (if Nat.ble a 14 then (if Nat.ble a 13 then (if Nat.ble a 12 then (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 12 else 13) else 14) else (if Nat.ble b 4 then (if Nat.ble b 3 then 15 else 16) else 17)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 18 else 19) else 20) else (if Nat.ble b 10 then (if Nat.ble b 9 then 21 else 22) else 23))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 0 else 1) else 2) else (if Nat.ble b 16 then (if Nat.ble b 15 then 3 else 4) else 5)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 6 else 7) else 8) else (if Nat.ble b 22 then (if Nat.ble b 21 then 9 else 10) else 11)))) else (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 13 else 12) else 16) else (if Nat.ble b 4 then (if Nat.ble b 3 then 17 else 14) else 15)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 19 else 18) else 22) else (if Nat.ble b 10 then (if Nat.ble b 9 then 23 else 20) else 21))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 1 else 0) else 4) else (if Nat.ble b 16 then (if Nat.ble b 15 then 5 else 2) else 3)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 7 else 6) else 10) else (if Nat.ble b 22 then (if Nat.ble b 21 then 11 else 8) else 9))))) else (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 14 else 15) else 12) else (if Nat.ble b 4 then (if Nat.ble b 3 then 13 else 17) else 16)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 20 else 21) else 18) else (if Nat.ble b 10 then (if Nat.ble b 9 then 19 else 23) else 22))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 2 else 3) else 0) else (if Nat.ble b 16 then (if Nat.ble b 15 then 1 else 5) else 4)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 8 else 9) else 6) else (if Nat.ble b 22 then (if Nat.ble b 21 then 7 else 11) else 10))))) else (if Nat.ble a 16 then (if Nat.ble a 15 then (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 15 else 14) else 17) else (if Nat.ble b 4 then (if Nat.ble b 3 then 16 else 12) else 13)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 21 else 20) else 23) else (if Nat.ble b 10 then (if Nat.ble b 9 then 22 else 18) else 19))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 3 else 2) else 5) else (if Nat.ble b 16 then (if Nat.ble b 15 then 4 else 0) else 1)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 9 else 8) else 11) else (if Nat.ble b 22 then (if Nat.ble b 21 then 10 else 6) else 7)))) else (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 16 else 17) else 13) else (if Nat.ble b 4 then (if Nat.ble b 3 then 12 else 15) else 14)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 22 else 23) else 19) else (if Nat.ble b 10 then (if Nat.ble b 9 then 18 else 21) else 20))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 4 else 5) else 1) else (if Nat.ble b 16 then (if Nat.ble b 15 then 0 else 3) else 2)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 10 else 11) else 7) else (if Nat.ble b 22 then (if Nat.ble b 21 then 6 else 9) else 8))))) else (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 17 else 16) else 15) else (if Nat.ble b 4 then (if Nat.ble b 3 then 14 else 13) else 12)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 23 else 22) else 21) else (if Nat.ble b 10 then (if Nat.ble b 9 then 20 else 19) else 18))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 5 else 4) else 3) else (if Nat.ble b 16 then (if Nat.ble b 15 then 2 else 1) else 0)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 11 else 10) else 9) else (if Nat.ble b 22 then (if Nat.ble b 21 then 8 else 7) else 6)))))) else (if Nat.ble a 20 then (if Nat.ble a 19 then (if Nat.ble a 18 then (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 18 else 19) else 20) else (if Nat.ble b 4 then (if Nat.ble b 3 then 21 else 22) else 23)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 12 else 13) else 14) else (if Nat.ble b 10 then (if Nat.ble b 9 then 15 else 16) else 17))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 6 else 7) else 8) else (if Nat.ble b 16 then (if Nat.ble b 15 then 9 else 10) else 11)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 0 else 1) else 2) else (if Nat.ble b 22 then (if Nat.ble b 21 then 3 else 4) else 5)))) else (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 19 else 18) else 22) else (if Nat.ble b 4 then (if Nat.ble b 3 then 23 else 20) else 21)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 13 else 12) else 16) else (if Nat.ble b 10 then (if Nat.ble b 9 then 17 else 14) else 15))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 7 else 6) else 10) else (if Nat.ble b 16 then (if Nat.ble b 15 then 11 else 8) else 9)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 1 else 0) else 4) else (if Nat.ble b 22 then (if Nat.ble b 21 then 5 else 2) else 3))))) else (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 20 else 21) else 18) else (if Nat.ble b 4 then (if Nat.ble b 3 then 19 else 23) else 22)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 14 else 15) else 12) else (if Nat.ble b 10 then (if Nat.ble b 9 then 13 else 17) else 16))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 8 else 9) else 6) else (if Nat.ble b 16 then (if Nat.ble b 15 then 7 else 11) else 10)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 2 else 3) else 0) else (if Nat.ble b 22 then (if Nat.ble b 21 then 1 else 5) else 4))))) else (if Nat.ble a 22 then (if Nat.ble a 21 then (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 21 else 20) else 23) else (if Nat.ble b 4 then (if Nat.ble b 3 then 22 else 18) else 19)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 15 else 14) else 17) else (if Nat.ble b 10 then (if Nat.ble b 9 then 16 else 12) else 13))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 9 else 8) else 11) else (if Nat.ble b 16 then (if Nat.ble b 15 then 10 else 6) else 7)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 3 else 2) else 5) else (if Nat.ble b 22 then (if Nat.ble b 21 then 4 else 0) else 1)))) else (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 22 else 23) else 19) else (if Nat.ble b 4 then (if Nat.ble b 3 then 18 else 21) else 20)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 16 else 17) else 13) else (if Nat.ble b 10 then (if Nat.ble b 9 then 12 else 15) else 14))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 10 else 11) else 7) else (if Nat.ble b 16 then (if Nat.ble b 15 then 6 else 9) else 8)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 4 else 5) else 1) else (if Nat.ble b 22 then (if Nat.ble b 21 then 0 else 3) else 2))))) else (if Nat.ble b 11 then (if Nat.ble b 5 then (if Nat.ble b 2 then (if Nat.ble b 1 then (if Nat.ble b 0 then 23 else 22) else 21) else (if Nat.ble b 4 then (if Nat.ble b 3 then 20 else 19) else 18)) else (if Nat.ble b 8 then (if Nat.ble b 7 then (if Nat.ble b 6 then 17 else 16) else 15) else (if Nat.ble b 10 then (if Nat.ble b 9 then 14 else 13) else 12))) else (if Nat.ble b 17 then (if Nat.ble b 14 then (if Nat.ble b 13 then (if Nat.ble b 12 then 11 else 10) else 9) else (if Nat.ble b 16 then (if Nat.ble b 15 then 8 else 7) else 6)) else (if Nat.ble b 20 then (if Nat.ble b 19 then (if Nat.ble b 18 then 5 else 4) else 3) else (if Nat.ble b 22 then (if Nat.ble b 21 then 2 else 1) else 0))))))))

@[inline] def part01N (e0u e1u : Bool) : Nat :=
  if e0u then (if e1u then 2 else 0) else (if e1u then 1 else 3)

@[inline] def partBit0 (p : Nat) : Bool := Nat.beq p 0 || Nat.beq p 2
@[inline] def partBit1 (p : Nat) : Bool := Nat.beq p 1 || Nat.beq p 2

@[inline] def st236Of (g : Graph7) : Nat :=
  trip4Of64 (part01N g.e02 g.e12 * 16 + part01N g.e03 g.e13 * 4 + part01N g.e06 g.e16)

@[inline] def st45Of (g : Graph7) : Nat :=
  if g.e45 then 1 + pair4Of16 (part01N g.e04 g.e14 * 4 + part01N g.e05 g.e15) else 0

def repGraph210 (e01 : Bool) (s236 s45 : Nat) : Graph7 :=
  let a := neTripA s236; let b := neTripB s236; let c := neTripC s236
  let hasE45 := Nat.ble 1 s45
  let p4 := if hasE45 then pair4Lo (s45 - 1) else 3
  let p5 := if hasE45 then pair4Hi (s45 - 1) else 3
  ⟨e01,
   partBit0 a, partBit0 b, partBit0 p4, partBit0 p5, partBit0 c,
   partBit1 a, partBit1 b, partBit1 p4, partBit1 p5, partBit1 c,
   false, false, false, false,
   false, false, false,
   hasE45, false, false⟩

theorem t_fR1_S3 : (List.range 64).all (fun m =>
    let b0 := bit m 0; let b1 := bit m 1; let b2 := bit m 2
    let b3 := bit m 3; let b4 := bit m 4; let b5 := bit m 5
    let v := fR1FromMask m
    Nat.beq (fR1N b0 b2 b1 b4 b3 b5) v &&
    Nat.beq (fR1N b1 b0 b2 b3 b5 b4) v &&
    Nat.beq (fR1N b1 b2 b0 b5 b3 b4) v &&
    Nat.beq (fR1N b2 b0 b1 b4 b5 b3) v &&
    Nat.beq (fR1N b2 b1 b0 b5 b4 b3) v) = true := by decide

theorem t_H24_closed : (List.range 24).all (fun a => (List.range 24).all (fun b =>
    let c := mulH24N a b
    Nat.blt c 24 && perm7Eqb ((permH24P a).comp (permH24P b)) (permH24P c))) = true := by decide

theorem t_H24_left_bij : (List.range 24).all (fun a =>
    listNodupNat ((List.range 24).map (fun b => mulH24N a b))) = true := by decide

theorem t_H24_right_bij : (List.range 24).all (fun b =>
    listNodupNat ((List.range 24).map (fun a => mulH24N a b))) = true := by decide

theorem t_rep210_norm : (List.range 64).all (fun m236 =>
    let p2 := (m236 / 16) % 4; let p3 := (m236 / 4) % 4; let p6 := m236 % 4
    let s236 := trip4Of64 m236
    let h1 := witSort236H m236
    Nat.blt s236 20 && Nat.blt h1 24 &&
    (List.range 16).all (fun m45 =>
      let p4 := (m45 / 4) % 4; let p5 := m45 % 4
      let s45 := 1 + pair4Of16 m45
      let h2 := if Nat.ble p4 p5 then 0 else 6
      let h := mulH24N h1 h2
      Nat.blt s45 11 && Nat.blt h 24 &&
      ([false, true].all fun e01 =>
        ([false, true].all fun e45 =>
          let g : Graph7 := ⟨e01, partBit0 p2, partBit0 p3, partBit0 p4, partBit0 p5, partBit0 p6,
            partBit1 p2, partBit1 p3, partBit1 p4, partBit1 p5, partBit1 p6,
            false,false,false,false,false,false,false, e45,false,false⟩
          let gh := permGraph7P (permH24P h) g
          let gr := repGraph210 e01 s236 (if e45 then s45 else 0)
          beqB gh.e01 gr.e01 &&
          beqB gh.e02 gr.e02 && beqB gh.e12 gr.e12 &&
          beqB gh.e03 gr.e03 && beqB gh.e13 gr.e13 &&
          beqB gh.e06 gr.e06 && beqB gh.e16 gr.e16 &&
          beqB gh.e45 gr.e45 &&
          (!e45 || (beqB gh.e04 gr.e04 && beqB gh.e14 gr.e14 && beqB gh.e05 gr.e05 && beqB gh.e15 gr.e15)))))) = true := by decide

/-! ### PSD Matrix Factorization Checkers -/

def checkWR1 (sd : SliceData7) : Bool :=
  (List.range 12).all fun i => (List.range (i + 1)).all fun j =>
    (sd.wR1 j i).eqb (matFromSqPN sd.sqR1 j i)

def checkWR3RawB (sd : SliceData7) (b : Nat) : Bool :=
  (List.range 72).all fun i => (List.range (i + 1)).all fun j =>
    (sd.wR3Raw b j i).eqb (matFromSqPN (sd.sqR3 b) j i)

def checkWR3SymB (sd : SliceData7) (b : Nat) : Bool :=
  let auts := (autR3IdxList b).map perm3P
  (List.range 72).all fun i => (List.range (i + 1)).all fun j =>
    let rhs := pnSumList (auts.map fun q =>
      symAt (sd.wR3Raw b) (permR3PairP q j) (permR3PairP q i))
    (sd.wR3Sym b j i).eqb rhs

def checkWR5RawB (sd : SliceData7) (b : Nat) : Bool :=
  (List.range 32).all fun i => (List.range (i + 1)).all fun j =>
    (sd.wR5Raw b j i).eqb (matFromSqPN (sd.sqR5 b) j i)

def checkWR5SymB (sd : SliceData7) (b : Nat) : Bool :=
  let auts := (autR5IdxList b).map perm5P
  (List.range 32).all fun i => (List.range (i + 1)).all fun j =>
    let rhs := pnSumList (auts.map fun q =>
      symAt (sd.wR5Raw b) (permMask5P q j) (permMask5P q i))
    (sd.wR5Sym b j i).eqb rhs

def checkCutsMeta (sd : SliceData7) : Bool :=
  (sd.s3Cuts.all fun c => Nat.blt c.b 3 && Nat.blt c.kind 3 && Nat.blt 0 c.an && Nat.blt 0 c.ad) &&
  (sd.deg6Cuts.all fun d => Nat.blt d.b 14 && Nat.blt d.m0 32) &&
  (sd.r5Cuts.all fun c => Nat.blt c.b 14 && Nat.ble 1 c.kind && Nat.ble c.kind 4 && Nat.blt 0 c.an && Nat.blt 0 c.ad)

/-! ### Exact Cleared-Integer Evaluators for `S3Cut`, `R5Cut`, `Ed3Cert`, `Ne3Cert` -/

def valS3CutPN (c : S3Cut) (i34 i56 : Nat) : PN :=
  let in3 := bit c.cellMask (r3PairLo i34)
  let in4 := bit c.cellMask (r3PairHi i34)
  let in5 := bit c.cellMask (r3PairLo i56)
  let in6 := bit c.cellMask (r3PairHi i56)
  let e56 := Nat.ble 36 i56
  let in3N := if in3 then 1 else 0
  let in4N := if in4 then 1 else 0
  let uSum := in3N + in4N
  let u2 := in3N * in4N
  let omu2 := (1 - in3N) * (1 - in4N)
  let eq34 := beqB in3 in4
  let e56N := if e56 then 1 else 0
  let euN := if e56 && in5 && in6 then 1 else 0
  let euwN := if e56 && !beqB in5 in6 then 1 else 0
  let ewN := if e56 && !in5 && !in6 then 1 else 0
  let ha2 := c.ad + 2 * c.an
  let qu4PN : PN := ⟨ha2 * ha2 + 4 * c.ad * c.ad * u2, 2 * c.ad * ha2 * uSum⟩
  match c.kind with
  | 0 =>
    let t1 : PN := ⟨c.an * (c.ad + c.an), (10 * c.an * c.ad + 5 * c.an * c.an) * e56N⟩
    let tS2Base : PN := ⟨c.ad * (c.an + c.ad), 5 * c.ad * c.ad * e56N⟩
    let tS2 : PN := if eq34 then tS2Base else tS2Base.negate
    PN.add (PN.add t1 tS2) ⟨10 * c.an * c.ad * euwN, 0⟩
  | 1 =>
    let tBase : PN := ⟨8 * c.an * c.ad * u2, 40 * c.an * c.ad * euN⟩
    let tQu : PN := (qu4PN.mulNat (5 * euwN)).negate
    let tEw : PN := if eq34 then ⟨0, 40 * c.an * c.ad * ewN⟩ else ⟨40 * c.an * c.ad * ewN, 0⟩
    PN.add (PN.add tBase tQu) tEw
  | _ =>
    let tBase : PN := ⟨8 * c.an * c.ad * omu2, 160 * c.an * c.ad * omu2 * euN⟩
    let tQu : PN := (qu4PN.mulNat (5 * euwN)).negate
    let tRest : PN := if eq34 then ⟨0, 40 * c.an * c.ad * (euwN + ewN)⟩ else ⟨40 * c.an * c.ad * (euwN + ewN), 0⟩
    PN.add (PN.add tBase tQu) tRest

def valR5CutPN (c : R5Cut) (p1_400 m5 m6 : Nat) (e56 : Bool) : PN :=
  let in5 := bit c.cellMask m5
  let in6 := bit c.cellMask m6
  let in5N := if in5 then 1 else 0
  let in6N := if in6 then 1 else 0
  let uSum := in5N + in6N
  let u2 := in5N * in6N
  let eq56 := beqB in5 in6
  let euN := if e56 && in5 && in6 then 1 else 0
  let ha2 := c.ad + 2 * c.an
  let qu4PN : PN := ⟨ha2 * ha2 + 4 * c.ad * c.ad * u2, 2 * c.ad * ha2 * uSum⟩
  match c.kind with
  | 1 => PN.sub ⟨200 * c.an * c.ad, 4000 * c.an * c.ad * euN⟩ (qu4PN.mulNat 181)
  | 2 => PN.sub ⟨800 * c.an * c.ad * u2, 4000 * c.an * c.ad * euN⟩ (qu4PN.mulNat 181)
  | 3 => PN.sub ⟨80 * c.an * c.ad * (2 * uSum), 80 * c.an * c.ad + 1600 * c.an * c.ad * euN⟩ (qu4PN.mulNat (p1_400 - 30))
  | _ =>
    let k1PN : PN := ⟨40 * c.an * (c.ad + c.an), p1_400 * c.an * c.an⟩
    let ks2Base : PN := ⟨40 * c.ad * (c.an + c.ad), p1_400 * c.ad * c.ad⟩
    let ks2PN : PN := if eq56 then ks2Base else ks2Base.negate
    let cutPN : PN := if e56 && eq56 then ⟨0, 400 * c.an * c.ad⟩ else PN.zero
    PN.add (PN.add k1PN ks2PN) cutPN

def edMonOrdBool (m : Nat) (g : Graph7) : Bool :=
  match m with
  | 0 => true
  | 1 => g.e12
  | 2 => g.e02
  | 3 => g.e12 && g.e13
  | 4 => g.e02 && g.e13
  | 5 => g.e02 && g.e03
  | 6 => g.e12 && g.e13 && g.e16
  | 7 => g.e02 && g.e13 && g.e16
  | 8 => g.e02 && g.e03 && g.e16
  | _ => g.e02 && g.e03 && g.e06

def rawEd3OrdPN (ec : Ed3Cert) (g : Graph7) : PN :=
  if !g.e01 then PN.zero else
    let w4 := !g.e04 && !g.e14
    let w5 := !g.e05 && !g.e15
    let isAB := g.e45 && g.e04 && g.e15
    let isAW := g.e45 && g.e04 && w5
    let isBW := g.e45 && g.e14 && w5
    let isWW := g.e45 && w4 && w5
    pnSumList ((List.range 10).map fun m =>
      if !edMonOrdBool m g then PN.zero else
        let t0 := ec.p0 m
        let t1 := if isAB then (ec.pAB m).mulNat 40 else PN.zero
        let t2 := if isAW then (ec.pAW m).mulNat 40 else PN.zero
        let t3 := if isBW then (ec.pAW (edSwN m)).mulNat 40 else PN.zero
        let t4 := if isWW then (ec.pWW m).mulNat 20 else PN.zero
        PN.sub t0 (PN.add (PN.add t1 t2) (PN.add t3 t4)))

def neMonOrdBool (m : Nat) (p2 p3 p6 : Nat) : Bool :=
  Nat.beq p2 (neTripA m) && Nat.beq p3 (neTripB m) && Nat.beq p6 (neTripC m)

def rawNe3OrdPN (nc : Ne3Cert) (g : Graph7) : PN :=
  if g.e01 then PN.zero else
    let p2 := part01N g.e02 g.e12
    let p3 := part01N g.e03 g.e13
    let p6 := part01N g.e06 g.e16
    let p4 := part01N g.e04 g.e14
    let p5 := part01N g.e05 g.e15
    let isAB := g.e45 && Nat.beq p4 0 && Nat.beq p5 1
    let isAW := g.e45 && Nat.beq p4 0 && Nat.beq p5 3
    let isBW := g.e45 && Nat.beq p4 1 && Nat.beq p5 3
    let isIW := g.e45 && Nat.beq p4 2 && Nat.beq p5 3
    let isWW := g.e45 && Nat.beq p4 3 && Nat.beq p5 3
    pnSumList ((List.range 20).map fun m =>
      if !neMonOrdBool m p2 p3 p6 then PN.zero else
        let t0 := nc.p0 m
        let t1 := if isAB then (nc.pAB m).mulNat 40 else PN.zero
        let t2 := if isAW then (nc.pAW m).mulNat 40 else PN.zero
        let t3 := if isBW then (nc.pAW (neSwN m)).mulNat 40 else PN.zero
        let t4 := if isIW then (nc.pIW m).mulNat 40 else PN.zero
        let t5 := if isWW then (nc.pWW m).mulNat 20 else PN.zero
        PN.sub t0 (PN.add (PN.add t1 t2) (PN.add t3 (PN.add t4 t5))))

/-! ### Homogeneous Cubic Polar-Blossom Simplicial Bernstein Checkers (`Ed3Cert` & `Ne3Cert`) -/

def evalEdHomPN (p : Nat → PN) (x y z : PN) : PN :=
  let x2 := x.mul x; let xy := x.mul y; let y2 := y.mul y; let z2 := z.mul z
  let z3 := z2.mul z
  let yz2 := y.mul z2; let xz2 := x.mul z2
  let y2z := y2.mul z; let xyz := xy.mul z; let x2z := x2.mul z
  let y3 := y2.mul y; let xy2 := x.mul y2; let x2y := x2.mul y; let x3 := x2.mul x
  pnSumList [
    (p 0).mul z3,
    (p 1).mul yz2, (p 2).mul xz2,
    (p 3).mul y2z, (p 4).mul xyz, (p 5).mul x2z,
    (p 6).mul y3,  (p 7).mul xy2, (p 8).mul x2y, (p 9).mul x3
  ]

def blossom6EdTriList (p : Nat → PN) (swXY : Bool)
    (x0 y0 x1 y1 x2 y2 den : Nat) : List PN :=
  let ev (xa ya za : PN) : PN := if swXY then evalEdHomPN p ya xa za else evalEdHomPN p xa ya za
  let v0x := PN.ofNat x0; let v0y := PN.ofNat y0; let vz := PN.ofNat den
  let v1x := PN.ofNat x1; let v1y := PN.ofNat y1
  let v2x := PN.ofNat x2; let v2y := PN.ofNat y2
  let vz2 := PN.ofNat (2 * den); let vz3 := PN.ofNat (3 * den)
  let p0 := ev v0x v0y vz
  let p1 := ev v1x v1y vz
  let p2 := ev v2x v2y vz
  let p01p := ev (PN.add v0x v1x) (PN.add v0y v1y) vz2
  let p01m := ev (PN.sub v0x v1x) (PN.sub v0y v1y) PN.zero
  let p02p := ev (PN.add v0x v2x) (PN.add v0y v2y) vz2
  let p02m := ev (PN.sub v0x v2x) (PN.sub v0y v2y) PN.zero
  let p12p := ev (PN.add v1x v2x) (PN.add v1y v2y) vz2
  let p12m := ev (PN.sub v1x v2x) (PN.sub v1y v2y) PN.zero
  let p012 := ev (PN.add (PN.add v0x v1x) v2x) (PN.add (PN.add v0y v1y) v2y) vz3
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

def blossom6QuadTriList (a0 a1 a2 b0 b1 b2 : PN) : List PN :=
  let d0 := a0.mul b0; let d1 := a1.mul b1; let d2 := a2.mul b2
  let sst (as_ at_ bs bt : PN) (ds : PN) : PN :=
    (PN.add ds (PN.add (as_.mul bt) (at_.mul bs))).mulNat 2
  let s012 := PN.sub
    ((PN.add (PN.add a0 a1) a2).mul (PN.add (PN.add b0 b1) b2))
    (PN.add (PN.add d0 d1) d2)
  [
    d0.mulNat 6,
    sst a0 a1 b0 b1 d0,
    sst a0 a2 b0 b2 d0,
    sst a1 a0 b1 b0 d1,
    s012,
    sst a2 a0 b2 b0 d2,
    d1.mulNat 6,
    sst a1 a2 b1 b2 d1,
    sst a2 a1 b2 b1 d2,
    d2.mulNat 6
  ]

def listZipLePN : List PN → List PN → Bool
  | [], [] => true
  | a :: as_, b :: bs => a.leb b && listZipLePN as_ bs
  | _, _ => false

def listAddScaledPN (wt : Nat) : List PN → List PN → List PN
  | [], _ => []
  | _, [] => []
  | a :: as_, b :: bs => PN.add a (b.mulNat wt) :: listAddScaledPN wt as_ bs

def checkEd3TriCell (ec : Ed3Cert) (s t : Nat) (upper : Bool) : Bool :=
  let den := 500 * ec.mSub
  let ratio := 800000 / ec.mSub
  let den3x6 := 6 * den * den * den
  let halfY := 10000 * den
  let yDenPN := PN.ofNat (20000 * den)
  let x0 := 181 * s; let y0 := 181 * t
  let x1 := 181 * (s + 1); let y1 := if upper then 181 * (t + 1) else 181 * t
  let x2 := if upper then 181 * s else 181 * (s + 1); let y2 := 181 * (t + 1)
  let wits := ec.cellWits (s * s + 2 * t + (if upper then 1 else 0))
  let zeros10 := List.replicate 10 PN.zero
  let evalCorner (w : Ed3Wit) (xk yk : Nat) : Bool × PN × PN × PN :=
    let wk := den - xk - yk
    let al := PN.add (PN.ofNat halfY) (PN.add (w.uA.mulNat (2 * wk)) (w.v.mulNat (2 * yk)))
    let be := PN.add (PN.ofNat halfY) (PN.sub (w.uB.mulNat (2 * wk)) (w.v.mulNat (2 * xk)))
    let ga := PN.sub (PN.ofNat halfY) (PN.add (w.uA.mulNat (2 * xk)) (w.uB.mulNat (2 * yk)))
    let ok := PN.zero.leb al && al.leb yDenPN && PN.zero.leb be && be.leb yDenPN && PN.zero.leb ga && ga.leb yDenPN
    (ok, al, be, ga)
  let rec loopW : List Ed3Wit → Nat → List PN → List PN → List PN → List PN → Bool × Nat × List PN × List PN × List PN × List PN
    | [], wSum, qAB, qAW, qBW, qWW => (true, wSum, qAB, qAW, qBW, qWW)
    | w :: ws, wSum, qAB, qAW, qBW, qWW =>
      let (ok0, a0, b0, g0) := evalCorner w x0 y0
      let (ok1, a1, b1, g1) := evalCorner w x1 y1
      let (ok2, a2, b2, g2) := evalCorner w x2 y2
      if !(ok0 && ok1 && ok2) then (false, 0, [], [], [], []) else
        loopW ws (wSum + w.wt)
          (listAddScaledPN w.wt qAB (blossom6QuadTriList a0 a1 a2 b0 b1 b2))
          (listAddScaledPN w.wt qAW (blossom6QuadTriList a0 a1 a2 g0 g1 g2))
          (listAddScaledPN w.wt qBW (blossom6QuadTriList b0 b1 b2 g0 g1 g2))
          (listAddScaledPN w.wt qWW (blossom6QuadTriList g0 g1 g2 g0 g1 g2))
  let (okW, wSum, qAB, qAW, qBW, qWW) := loopW wits 0 zeros10 zeros10 zeros10 zeros10
  if !okW then false else
    let bP0  := blossom6EdTriList ec.p0  false x0 y0 x1 y1 x2 y2 den
    let bPAB := (blossom6EdTriList ec.pAB false x0 y0 x1 y1 x2 y2 den).map (fun v => v.mulNat ratio)
    let bPAW := (blossom6EdTriList ec.pAW false x0 y0 x1 y1 x2 y2 den).map (fun v => v.mulNat ratio)
    let bPBW := (blossom6EdTriList ec.pAW true  x0 y0 x1 y1 x2 y2 den).map (fun v => v.mulNat ratio)
    let bPWW := (blossom6EdTriList ec.pWW false x0 y0 x1 y1 x2 y2 den).map (fun v => v.mulNat ratio)
    let cap0 := PN.ofNat (den3x6 * wSum)
    (bP0.all fun v => v.leb cap0) &&
    listZipLePN qAB bPAB && listZipLePN qAW bPAW && listZipLePN qBW bPBW && listZipLePN qWW bPWW

def checkEd3Cert (ec : Ed3Cert) : Bool :=
  Nat.blt 0 ec.mSub && Nat.beq (800000 % ec.mSub) 0 &&
  ((List.range 10).all fun m =>
    (ec.p0 m).eqb (ec.p0 (edSwN m)) && (ec.pAB m).eqb (ec.pAB (edSwN m)) && (ec.pWW m).eqb (ec.pWW (edSwN m))) &&
  ((List.range ec.mSub).all fun s => (List.range (s + 1)).all fun t =>
    checkEd3TriCell ec s t false && (if Nat.blt t s then checkEd3TriCell ec s t true else true))

def evalNeHomPN (p : Nat → PN) (a b i w : PN) : PN :=
  let a2 := a.mul a; let b2 := b.mul b; let i2 := i.mul i; let w2 := w.mul w
  let ab := a.mul b; let ai := a.mul i; let bi := b.mul i
  pnSumList [
    (p 0).mul (a2.mul a), (p 1).mul (a2.mul b), (p 2).mul (a2.mul i), (p 3).mul (a2.mul w),
    (p 4).mul (a.mul b2), (p 5).mul (ab.mul i), (p 6).mul (ab.mul w),
    (p 7).mul (a.mul i2), (p 8).mul (ai.mul w), (p 9).mul (a.mul w2),
    (p 10).mul (b2.mul b), (p 11).mul (b2.mul i), (p 12).mul (b2.mul w),
    (p 13).mul (b.mul i2), (p 14).mul (bi.mul w), (p 15).mul (b.mul w2),
    (p 16).mul (i2.mul i), (p 17).mul (i2.mul w), (p 18).mul (i.mul w2),
    (p 19).mul (w2.mul w)
  ]

def blossom6NeTetList (p : Nat → PN) (swAB : Bool)
    (c0 c1 c2 c3 : PN × PN × PN × PN) : List PN :=
  let ev (v : PN × PN × PN × PN) : PN :=
    if swAB then evalNeHomPN p v.2.1 v.1 v.2.2.1 v.2.2.2
    else evalNeHomPN p v.1 v.2.1 v.2.2.1 v.2.2.2
  let add4 (u v : PN × PN × PN × PN) : PN × PN × PN × PN :=
    (PN.add u.1 v.1, PN.add u.2.1 v.2.1, PN.add u.2.2.1 v.2.2.1, PN.add u.2.2.2 v.2.2.2)
  let sub4 (u v : PN × PN × PN × PN) : PN × PN × PN × PN :=
    (PN.sub u.1 v.1, PN.sub u.2.1 v.2.1, PN.sub u.2.2.1 v.2.2.1, PN.sub u.2.2.2 v.2.2.2)
  let p0 := ev c0; let p1 := ev c1; let p2 := ev c2; let p3 := ev c3
  let p01p := ev (add4 c0 c1); let p01m := ev (sub4 c0 c1)
  let p02p := ev (add4 c0 c2); let p02m := ev (sub4 c0 c2)
  let p03p := ev (add4 c0 c3); let p03m := ev (sub4 c0 c3)
  let p12p := ev (add4 c1 c2); let p12m := ev (sub4 c1 c2)
  let p13p := ev (add4 c1 c3); let p13m := ev (sub4 c1 c3)
  let p23p := ev (add4 c2 c3); let p23m := ev (sub4 c2 c3)
  let p012 := ev (add4 (add4 c0 c1) c2)
  let p013 := ev (add4 (add4 c0 c1) c3)
  let p023 := ev (add4 (add4 c0 c2) c3)
  let p123 := ev (add4 (add4 c1 c2) c3)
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

def blossom6QuadTetList (a0 a1 a2 a3 b0 b1 b2 b3 : PN) : List PN :=
  let d0 := a0.mul b0; let d1 := a1.mul b1; let d2 := a2.mul b2; let d3 := a3.mul b3
  let sst (as_ at_ bs bt ds : PN) : PN :=
    (PN.add ds (PN.add (as_.mul bt) (at_.mul bs))).mulNat 2
  let stu (as_ at_ au bs bt bu ds dt du : PN) : PN :=
    PN.sub ((PN.add (PN.add as_ at_) au).mul (PN.add (PN.add bs bt) bu)) (PN.add (PN.add ds dt) du)
  [
    d0.mulNat 6,
    sst a0 a1 b0 b1 d0,
    sst a0 a2 b0 b2 d0,
    sst a0 a3 b0 b3 d0,
    sst a1 a0 b1 b0 d1,
    stu a0 a1 a2 b0 b1 b2 d0 d1 d2,
    stu a0 a1 a3 b0 b1 b3 d0 d1 d3,
    sst a2 a0 b2 b0 d2,
    stu a0 a2 a3 b0 b2 b3 d0 d2 d3,
    sst a3 a0 b3 b0 d3,
    d1.mulNat 6,
    sst a1 a2 b1 b2 d1,
    sst a1 a3 b1 b3 d1,
    sst a2 a1 b2 b1 d2,
    stu a1 a2 a3 b1 b2 b3 d1 d2 d3,
    sst a3 a1 b3 b1 d3,
    d2.mulNat 6,
    sst a2 a3 b2 b3 d2,
    sst a3 a2 b3 b2 d3,
    d3.mulNat 6
  ]

def kfStepX (s : Nat) : Nat := if Nat.beq s 0 then 1 else 0
def kfStepY (s : Nat) : Nat := if Nat.beq s 1 then 1 else 0
def kfStepZ (s : Nat) : Nat := if Nat.beq s 2 then 1 else 0

def kfCornerPN (den x y z : Nat) : PN × PN × PN × PN :=
  let a := 181 * (x - z)
  let b := 181 * (y - z)
  let iv := 181 * z
  let w := den - a - b - iv
  (PN.ofNat a, PN.ofNat b, PN.ofNat iv, PN.ofNat w)

def checkNe3TetCell (nc : Ne3Cert) (x y z qi : Nat) : Bool :=
  let q := perm3P qi
  let x1 := x + kfStepX q.q0; let y1 := y + kfStepY q.q0; let z1 := z + kfStepZ q.q0
  let x2 := x1 + kfStepX q.q1; let y2 := y1 + kfStepY q.q1; let z2 := z1 + kfStepZ q.q1
  let x3 := x2 + kfStepX q.q2; let y3 := y2 + kfStepY q.q2; let z3 := z2 + kfStepZ q.q2
  let validGrid :=
    Nat.ble z y && Nat.ble y x && Nat.ble x nc.kSub &&
    Nat.ble z1 y1 && Nat.ble y1 x1 && Nat.ble x1 nc.kSub &&
    Nat.ble z2 y2 && Nat.ble y2 x2 && Nat.ble x2 nc.kSub &&
    Nat.ble z3 y3 && Nat.ble y3 x3 && Nat.ble x3 nc.kSub
  if !validGrid then true else
    let den := 500 * nc.kSub
    let ratio := 800000 / nc.kSub
    let den3x6 := 6 * den * den * den
    let halfY := 10000 * den
    let yDenPN := PN.ofNat (20000 * den)
    let c0 := kfCornerPN den x y z
    let c1 := kfCornerPN den x1 y1 z1
    let c2 := kfCornerPN den x2 y2 z2
    let c3 := kfCornerPN den x3 y3 z3
    let wits := nc.cellWits (((x * nc.kSub + y) * nc.kSub + z) * 6 + qi)
    let zeros20 := List.replicate 20 PN.zero
    let evalCorner (w : Ne3Wit) (c : PN × PN × PN × PN) : Bool × PN × PN × PN × PN :=
      let av := c.1.pos; let bv := c.2.1.pos; let iv := c.2.2.1.pos; let wv := c.2.2.2.pos
      let yA := PN.add (PN.ofNat halfY) (PN.add (w.lAW.mulNat (2 * wv)) (PN.add (w.lAB.mulNat (2 * bv)) (w.lAI.mulNat (2 * iv))))
      let yB := PN.add (PN.ofNat halfY) (PN.add (PN.sub (w.lBW.mulNat (2 * wv)) (w.lAB.mulNat (2 * av))) (w.lBI.mulNat (2 * iv)))
      let yI := PN.add (PN.ofNat halfY) (PN.sub (w.lIW.mulNat (2 * wv)) (PN.add (w.lAI.mulNat (2 * av)) (w.lBI.mulNat (2 * bv))))
      let yW := PN.sub (PN.ofNat halfY) (PN.add (w.lAW.mulNat (2 * av)) (PN.add (w.lBW.mulNat (2 * bv)) (w.lIW.mulNat (2 * iv))))
      let ok := PN.zero.leb yA && yA.leb yDenPN && PN.zero.leb yB && yB.leb yDenPN &&
                PN.zero.leb yI && yI.leb yDenPN && PN.zero.leb yW && yW.leb yDenPN
      (ok, yA, yB, yI, yW)
    let rec loopW : List Ne3Wit → Nat → List PN → List PN → List PN → List PN → List PN →
        Bool × Nat × List PN × List PN × List PN × List PN × List PN
      | [], wSum, qAB, qAW, qBW, qIW, qWW => (true, wSum, qAB, qAW, qBW, qIW, qWW)
      | w :: ws, wSum, qAB, qAW, qBW, qIW, qWW =>
        let (ok0, a0, b0, i0, w0) := evalCorner w c0
        let (ok1, a1, b1, i1, w1) := evalCorner w c1
        let (ok2, a2, b2, i2, w2) := evalCorner w c2
        let (ok3, a3, b3, i3, w3) := evalCorner w c3
        if !(ok0 && ok1 && ok2 && ok3) then (false, 0, [], [], [], [], []) else
          loopW ws (wSum + w.wt)
            (listAddScaledPN w.wt qAB (blossom6QuadTetList a0 a1 a2 a3 b0 b1 b2 b3))
            (listAddScaledPN w.wt qAW (blossom6QuadTetList a0 a1 a2 a3 w0 w1 w2 w3))
            (listAddScaledPN w.wt qBW (blossom6QuadTetList b0 b1 b2 b3 w0 w1 w2 w3))
            (listAddScaledPN w.wt qIW (blossom6QuadTetList i0 i1 i2 i3 w0 w1 w2 w3))
            (listAddScaledPN w.wt qWW (blossom6QuadTetList w0 w1 w2 w3 w0 w1 w2 w3))
    let (okW, wSum, qAB, qAW, qBW, qIW, qWW) := loopW wits 0 zeros20 zeros20 zeros20 zeros20 zeros20
    if !okW then false else
      let bP0  := blossom6NeTetList nc.p0  false c0 c1 c2 c3
      let bPAB := (blossom6NeTetList nc.pAB false c0 c1 c2 c3).map (fun v => v.mulNat ratio)
      let bPAW := (blossom6NeTetList nc.pAW false c0 c1 c2 c3).map (fun v => v.mulNat ratio)
      let bPBW := (blossom6NeTetList nc.pAW true  c0 c1 c2 c3).map (fun v => v.mulNat ratio)
      let bPIW := (blossom6NeTetList nc.pIW false c0 c1 c2 c3).map (fun v => v.mulNat ratio)
      let bPWW := (blossom6NeTetList nc.pWW false c0 c1 c2 c3).map (fun v => v.mulNat ratio)
      let cap0 := PN.ofNat (den3x6 * wSum)
      (bP0.all fun v => v.leb cap0) &&
      listZipLePN qAB bPAB && listZipLePN qAW bPAW && listZipLePN qBW bPBW &&
      listZipLePN qIW bPIW && listZipLePN qWW bPWW

def checkNe3Cert (nc : Ne3Cert) : Bool :=
  Nat.blt 0 nc.kSub && Nat.beq (800000 % nc.kSub) 0 &&
  ((List.range 20).all fun m =>
    (nc.p0 m).eqb (nc.p0 (neSwN m)) && (nc.pAB m).eqb (nc.pAB (neSwN m)) &&
    (nc.pIW m).eqb (nc.pIW (neSwN m)) && (nc.pWW m).eqb (nc.pWW (neSwN m))) &&
  ((List.range nc.kSub).all fun x => (List.range (x + 1)).all fun y => (List.range (y + 1)).all fun z =>
    (List.range 6).all fun qi => checkNe3TetCell nc x y z qi)

def checkAllEd3 (sd : SliceData7) : Bool := sd.ed3Certs.all checkEd3Cert
def checkAllNe3 (sd : SliceData7) : Bool := sd.ne3Certs.all checkNe3Cert

/-! ### Folded Coset Table Checkers (`tab105`, `tab210`, `tab21`) -/

def checkTab105B (sd : SliceData7) (b : Nat) : Bool :=
  let cutsB := sd.s3Cuts.filter fun c => Nat.beq c.b b
  let auts := (autR3IdxList b).map perm3P
  (List.range 72).all fun i => (List.range (i + 1)).all fun j =>
    let cutSum := pnSumList (auts.map fun q =>
      let jq := permR3PairP q j
      let iq := permR3PairP q i
      pnSumList (cutsB.map fun c =>
        (PN.add (valS3CutPN c jq iq) (valS3CutPN c iq jq)).mulNat (4 * c.wt)))
    let rhs := PN.sub cutSum ((sd.wR3Sym b j i).mulNat 8)
    (sd.tab105 b j i).eqb rhs

def checkTab210 (sd : SliceData7) : Bool :=
  (List.range 20).all fun s236 => (List.range 11).all fun s45 =>
    let gT := repGraph210 true s236 s45
    let rhsT := pnSumList ((List.range 24).map fun h =>
      let gh := permGraph7P (permH24P h) gT
      pnSumList (sd.ed3Certs.map fun ec => (rawEd3OrdPN ec gh).mulNat ec.wt))
    let gF := repGraph210 false s236 s45
    let rhsF := pnSumList ((List.range 24).map fun h =>
      let gh := permGraph7P (permH24P h) gF
      pnSumList (sd.ne3Certs.map fun nc => (rawNe3OrdPN nc gh).mulNat nc.wt))
    (sd.tab210 true s236 s45).eqb rhsT && (sd.tab210 false s236 s45).eqb rhsF

def checkTab21B (sd : SliceData7) (b : Nat) : Bool :=
  let cutsB := sd.r5Cuts.filter fun c => Nat.beq c.b b
  let degsB := sd.deg6Cuts.filter fun d => Nat.beq d.b b
  let auts := (autR5IdxList b).map perm5P
  let nAut := auts.length
  ([false, true].all fun e56 =>
    let e56N := if e56 then 1 else 0
    let winPN := (PN.add ((PN.mk (200 * e56N) sd.p1_400).mulNat (sd.lam_le b))
                         ((PN.mk sd.p0_400 (200 * e56N)).mulNat (sd.lam_ge b))).mulNat (2 * nAut)
    let degVal : PN := ⟨500 * e56N, 181⟩
    (List.range 32).all fun i => (List.range (i + 1)).all fun j =>
      let linAut := pnSumList (auts.map fun q =>
        let jq := permMask5P q j
        let iq := permMask5P q i
        let dWt : Nat := (degsB.map fun d =>
          d.wt * ((if Nat.beq jq d.m0 then 1 else 0) + (if Nat.beq iq d.m0 then 1 else 0))).foldl (· + ·) 0
        let rSum := pnSumList (cutsB.map fun c => (valR5CutPN c sd.p1_400 jq iq e56).mulNat (2 * c.wt))
        PN.add (degVal.mulNat dWt) rSum)
      let rhs := PN.sub (PN.add winPN linAut) ((sd.wR5Sym b j i).mulNat 2)
      (sd.tab21 b j i e56).eqb rhs)

/-! ### Ultra-Fast 4-Coset (`70 + 105 + 210 + 21 = 406` Lookups/Graph) `PN` Slack Evaluator -/

@[inline] def evalSlot70PN (sd : SliceData7) (g : Graph7) : PN :=
  let i1 := fR1N g.e01 g.e02 g.e03 g.e12 g.e13 g.e23
  let i2 := fR1N g.e04 g.e05 g.e06 g.e45 g.e46 g.e56
  ((symAt sd.wR1 i1 i2).mulNat 72).negate

@[inline] def evalSlot105PN (sd : SliceData7) (g : Graph7) : PN :=
  let info := canonR3InfoP (packR3N (root3Of g))
  let b := info.1
  let q := perm3P info.2
  let i0 := fR3PairN (adj7N g q.q0 3) (adj7N g q.q1 3) (adj7N g q.q2 3)
                     (adj7N g q.q0 4) (adj7N g q.q1 4) (adj7N g q.q2 4) g.e34
  let j0 := fR3PairN (adj7N g q.q0 5) (adj7N g q.q1 5) (adj7N g q.q2 5)
                     (adj7N g q.q0 6) (adj7N g q.q1 6) (adj7N g q.q2 6) g.e56
  symAt (sd.tab105 b) i0 j0

@[inline] def evalSlot210PN (sd : SliceData7) (g : Graph7) : PN :=
  sd.tab210 g.e01 (st236Of g) (st45Of g)

@[inline] def evalSlot21PN (sd : SliceData7) (g : Graph7) : PN :=
  let info := canonR5InfoP (packR5N (root5Of g))
  let b := info.1
  let q := perm5P info.2
  let m5 := mask5N (adj7N g q.q0 5) (adj7N g q.q1 5) (adj7N g q.q2 5) (adj7N g q.q3 5) (adj7N g q.q4 5)
  let m6 := mask5N (adj7N g q.q0 6) (adj7N g q.q1 6) (adj7N g q.q2 6) (adj7N g q.q3 6) (adj7N g q.q4 6)
  if Nat.ble m5 m6 then sd.tab21 b m5 m6 g.e56 else sd.tab21 b m6 m5 g.e56

def sum70DirectPN_c0 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot70PN sd ⟨g.e01, g.e02, g.e03, g.e04, g.e05, g.e06, g.e12, g.e13, g.e14, g.e15, g.e16, g.e23, g.e24, g.e25, g.e26, g.e34, g.e35, g.e36, g.e45, g.e46, g.e56⟩)) (evalSlot70PN sd ⟨g.e01, g.e02, g.e04, g.e03, g.e05, g.e06, g.e12, g.e14, g.e13, g.e15, g.e16, g.e24, g.e23, g.e25, g.e26, g.e34, g.e45, g.e46, g.e35, g.e36, g.e56⟩)) (evalSlot70PN sd ⟨g.e01, g.e02, g.e05, g.e03, g.e04, g.e06, g.e12, g.e15, g.e13, g.e14, g.e16, g.e25, g.e23, g.e24, g.e26, g.e35, g.e45, g.e56, g.e34, g.e36, g.e46⟩)) (evalSlot70PN sd ⟨g.e01, g.e02, g.e06, g.e03, g.e04, g.e05, g.e12, g.e16, g.e13, g.e14, g.e15, g.e26, g.e23, g.e24, g.e25, g.e36, g.e46, g.e56, g.e34, g.e35, g.e45⟩)) (evalSlot70PN sd ⟨g.e01, g.e03, g.e04, g.e02, g.e05, g.e06, g.e13, g.e14, g.e12, g.e15, g.e16, g.e34, g.e23, g.e35, g.e36, g.e24, g.e45, g.e46, g.e25, g.e26, g.e56⟩)) (evalSlot70PN sd ⟨g.e01, g.e03, g.e05, g.e02, g.e04, g.e06, g.e13, g.e15, g.e12, g.e14, g.e16, g.e35, g.e23, g.e34, g.e36, g.e25, g.e45, g.e56, g.e24, g.e26, g.e46⟩)) (evalSlot70PN sd ⟨g.e01, g.e03, g.e06, g.e02, g.e04, g.e05, g.e13, g.e16, g.e12, g.e14, g.e15, g.e36, g.e23, g.e34, g.e35, g.e26, g.e46, g.e56, g.e24, g.e25, g.e45⟩)) (evalSlot70PN sd ⟨g.e01, g.e04, g.e05, g.e02, g.e03, g.e06, g.e14, g.e15, g.e12, g.e13, g.e16, g.e45, g.e24, g.e34, g.e46, g.e25, g.e35, g.e56, g.e23, g.e26, g.e36⟩)) (evalSlot70PN sd ⟨g.e01, g.e04, g.e06, g.e02, g.e03, g.e05, g.e14, g.e16, g.e12, g.e13, g.e15, g.e46, g.e24, g.e34, g.e45, g.e26, g.e36, g.e56, g.e23, g.e25, g.e35⟩)) (evalSlot70PN sd ⟨g.e01, g.e05, g.e06, g.e02, g.e03, g.e04, g.e15, g.e16, g.e12, g.e13, g.e14, g.e56, g.e25, g.e35, g.e45, g.e26, g.e36, g.e46, g.e23, g.e24, g.e34⟩)) (evalSlot70PN sd ⟨g.e01, g.e12, g.e13, g.e14, g.e15, g.e16, g.e02, g.e03, g.e04, g.e05, g.e06, g.e23, g.e24, g.e25, g.e26, g.e34, g.e35, g.e36, g.e45, g.e46, g.e56⟩)) (evalSlot70PN sd ⟨g.e01, g.e12, g.e14, g.e13, g.e15, g.e16, g.e02, g.e04, g.e03, g.e05, g.e06, g.e24, g.e23, g.e25, g.e26, g.e34, g.e45, g.e46, g.e35, g.e36, g.e56⟩)) (evalSlot70PN sd ⟨g.e01, g.e12, g.e15, g.e13, g.e14, g.e16, g.e02, g.e05, g.e03, g.e04, g.e06, g.e25, g.e23, g.e24, g.e26, g.e35, g.e45, g.e56, g.e34, g.e36, g.e46⟩)) (evalSlot70PN sd ⟨g.e01, g.e12, g.e16, g.e13, g.e14, g.e15, g.e02, g.e06, g.e03, g.e04, g.e05, g.e26, g.e23, g.e24, g.e25, g.e36, g.e46, g.e56, g.e34, g.e35, g.e45⟩)) (evalSlot70PN sd ⟨g.e01, g.e13, g.e14, g.e12, g.e15, g.e16, g.e03, g.e04, g.e02, g.e05, g.e06, g.e34, g.e23, g.e35, g.e36, g.e24, g.e45, g.e46, g.e25, g.e26, g.e56⟩)
def sum70DirectPN_c1 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot70PN sd ⟨g.e01, g.e13, g.e15, g.e12, g.e14, g.e16, g.e03, g.e05, g.e02, g.e04, g.e06, g.e35, g.e23, g.e34, g.e36, g.e25, g.e45, g.e56, g.e24, g.e26, g.e46⟩)) (evalSlot70PN sd ⟨g.e01, g.e13, g.e16, g.e12, g.e14, g.e15, g.e03, g.e06, g.e02, g.e04, g.e05, g.e36, g.e23, g.e34, g.e35, g.e26, g.e46, g.e56, g.e24, g.e25, g.e45⟩)) (evalSlot70PN sd ⟨g.e01, g.e14, g.e15, g.e12, g.e13, g.e16, g.e04, g.e05, g.e02, g.e03, g.e06, g.e45, g.e24, g.e34, g.e46, g.e25, g.e35, g.e56, g.e23, g.e26, g.e36⟩)) (evalSlot70PN sd ⟨g.e01, g.e14, g.e16, g.e12, g.e13, g.e15, g.e04, g.e06, g.e02, g.e03, g.e05, g.e46, g.e24, g.e34, g.e45, g.e26, g.e36, g.e56, g.e23, g.e25, g.e35⟩)) (evalSlot70PN sd ⟨g.e01, g.e15, g.e16, g.e12, g.e13, g.e14, g.e05, g.e06, g.e02, g.e03, g.e04, g.e56, g.e25, g.e35, g.e45, g.e26, g.e36, g.e46, g.e23, g.e24, g.e34⟩)) (evalSlot70PN sd ⟨g.e02, g.e12, g.e23, g.e24, g.e25, g.e26, g.e01, g.e03, g.e04, g.e05, g.e06, g.e13, g.e14, g.e15, g.e16, g.e34, g.e35, g.e36, g.e45, g.e46, g.e56⟩)) (evalSlot70PN sd ⟨g.e02, g.e12, g.e24, g.e23, g.e25, g.e26, g.e01, g.e04, g.e03, g.e05, g.e06, g.e14, g.e13, g.e15, g.e16, g.e34, g.e45, g.e46, g.e35, g.e36, g.e56⟩)) (evalSlot70PN sd ⟨g.e02, g.e12, g.e25, g.e23, g.e24, g.e26, g.e01, g.e05, g.e03, g.e04, g.e06, g.e15, g.e13, g.e14, g.e16, g.e35, g.e45, g.e56, g.e34, g.e36, g.e46⟩)) (evalSlot70PN sd ⟨g.e02, g.e12, g.e26, g.e23, g.e24, g.e25, g.e01, g.e06, g.e03, g.e04, g.e05, g.e16, g.e13, g.e14, g.e15, g.e36, g.e46, g.e56, g.e34, g.e35, g.e45⟩)) (evalSlot70PN sd ⟨g.e02, g.e23, g.e24, g.e12, g.e25, g.e26, g.e03, g.e04, g.e01, g.e05, g.e06, g.e34, g.e13, g.e35, g.e36, g.e14, g.e45, g.e46, g.e15, g.e16, g.e56⟩)) (evalSlot70PN sd ⟨g.e02, g.e23, g.e25, g.e12, g.e24, g.e26, g.e03, g.e05, g.e01, g.e04, g.e06, g.e35, g.e13, g.e34, g.e36, g.e15, g.e45, g.e56, g.e14, g.e16, g.e46⟩)) (evalSlot70PN sd ⟨g.e02, g.e23, g.e26, g.e12, g.e24, g.e25, g.e03, g.e06, g.e01, g.e04, g.e05, g.e36, g.e13, g.e34, g.e35, g.e16, g.e46, g.e56, g.e14, g.e15, g.e45⟩)) (evalSlot70PN sd ⟨g.e02, g.e24, g.e25, g.e12, g.e23, g.e26, g.e04, g.e05, g.e01, g.e03, g.e06, g.e45, g.e14, g.e34, g.e46, g.e15, g.e35, g.e56, g.e13, g.e16, g.e36⟩)) (evalSlot70PN sd ⟨g.e02, g.e24, g.e26, g.e12, g.e23, g.e25, g.e04, g.e06, g.e01, g.e03, g.e05, g.e46, g.e14, g.e34, g.e45, g.e16, g.e36, g.e56, g.e13, g.e15, g.e35⟩)) (evalSlot70PN sd ⟨g.e02, g.e25, g.e26, g.e12, g.e23, g.e24, g.e05, g.e06, g.e01, g.e03, g.e04, g.e56, g.e15, g.e35, g.e45, g.e16, g.e36, g.e46, g.e13, g.e14, g.e34⟩)
def sum70DirectPN_c2 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot70PN sd ⟨g.e03, g.e13, g.e23, g.e34, g.e35, g.e36, g.e01, g.e02, g.e04, g.e05, g.e06, g.e12, g.e14, g.e15, g.e16, g.e24, g.e25, g.e26, g.e45, g.e46, g.e56⟩)) (evalSlot70PN sd ⟨g.e03, g.e13, g.e34, g.e23, g.e35, g.e36, g.e01, g.e04, g.e02, g.e05, g.e06, g.e14, g.e12, g.e15, g.e16, g.e24, g.e45, g.e46, g.e25, g.e26, g.e56⟩)) (evalSlot70PN sd ⟨g.e03, g.e13, g.e35, g.e23, g.e34, g.e36, g.e01, g.e05, g.e02, g.e04, g.e06, g.e15, g.e12, g.e14, g.e16, g.e25, g.e45, g.e56, g.e24, g.e26, g.e46⟩)) (evalSlot70PN sd ⟨g.e03, g.e13, g.e36, g.e23, g.e34, g.e35, g.e01, g.e06, g.e02, g.e04, g.e05, g.e16, g.e12, g.e14, g.e15, g.e26, g.e46, g.e56, g.e24, g.e25, g.e45⟩)) (evalSlot70PN sd ⟨g.e03, g.e23, g.e34, g.e13, g.e35, g.e36, g.e02, g.e04, g.e01, g.e05, g.e06, g.e24, g.e12, g.e25, g.e26, g.e14, g.e45, g.e46, g.e15, g.e16, g.e56⟩)) (evalSlot70PN sd ⟨g.e03, g.e23, g.e35, g.e13, g.e34, g.e36, g.e02, g.e05, g.e01, g.e04, g.e06, g.e25, g.e12, g.e24, g.e26, g.e15, g.e45, g.e56, g.e14, g.e16, g.e46⟩)) (evalSlot70PN sd ⟨g.e03, g.e23, g.e36, g.e13, g.e34, g.e35, g.e02, g.e06, g.e01, g.e04, g.e05, g.e26, g.e12, g.e24, g.e25, g.e16, g.e46, g.e56, g.e14, g.e15, g.e45⟩)) (evalSlot70PN sd ⟨g.e03, g.e34, g.e35, g.e13, g.e23, g.e36, g.e04, g.e05, g.e01, g.e02, g.e06, g.e45, g.e14, g.e24, g.e46, g.e15, g.e25, g.e56, g.e12, g.e16, g.e26⟩)) (evalSlot70PN sd ⟨g.e03, g.e34, g.e36, g.e13, g.e23, g.e35, g.e04, g.e06, g.e01, g.e02, g.e05, g.e46, g.e14, g.e24, g.e45, g.e16, g.e26, g.e56, g.e12, g.e15, g.e25⟩)) (evalSlot70PN sd ⟨g.e03, g.e35, g.e36, g.e13, g.e23, g.e34, g.e05, g.e06, g.e01, g.e02, g.e04, g.e56, g.e15, g.e25, g.e45, g.e16, g.e26, g.e46, g.e12, g.e14, g.e24⟩)) (evalSlot70PN sd ⟨g.e04, g.e14, g.e24, g.e34, g.e45, g.e46, g.e01, g.e02, g.e03, g.e05, g.e06, g.e12, g.e13, g.e15, g.e16, g.e23, g.e25, g.e26, g.e35, g.e36, g.e56⟩)) (evalSlot70PN sd ⟨g.e04, g.e14, g.e34, g.e24, g.e45, g.e46, g.e01, g.e03, g.e02, g.e05, g.e06, g.e13, g.e12, g.e15, g.e16, g.e23, g.e35, g.e36, g.e25, g.e26, g.e56⟩)) (evalSlot70PN sd ⟨g.e04, g.e14, g.e45, g.e24, g.e34, g.e46, g.e01, g.e05, g.e02, g.e03, g.e06, g.e15, g.e12, g.e13, g.e16, g.e25, g.e35, g.e56, g.e23, g.e26, g.e36⟩)) (evalSlot70PN sd ⟨g.e04, g.e14, g.e46, g.e24, g.e34, g.e45, g.e01, g.e06, g.e02, g.e03, g.e05, g.e16, g.e12, g.e13, g.e15, g.e26, g.e36, g.e56, g.e23, g.e25, g.e35⟩)) (evalSlot70PN sd ⟨g.e04, g.e24, g.e34, g.e14, g.e45, g.e46, g.e02, g.e03, g.e01, g.e05, g.e06, g.e23, g.e12, g.e25, g.e26, g.e13, g.e35, g.e36, g.e15, g.e16, g.e56⟩)
def sum70DirectPN_c3 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot70PN sd ⟨g.e04, g.e24, g.e45, g.e14, g.e34, g.e46, g.e02, g.e05, g.e01, g.e03, g.e06, g.e25, g.e12, g.e23, g.e26, g.e15, g.e35, g.e56, g.e13, g.e16, g.e36⟩)) (evalSlot70PN sd ⟨g.e04, g.e24, g.e46, g.e14, g.e34, g.e45, g.e02, g.e06, g.e01, g.e03, g.e05, g.e26, g.e12, g.e23, g.e25, g.e16, g.e36, g.e56, g.e13, g.e15, g.e35⟩)) (evalSlot70PN sd ⟨g.e04, g.e34, g.e45, g.e14, g.e24, g.e46, g.e03, g.e05, g.e01, g.e02, g.e06, g.e35, g.e13, g.e23, g.e36, g.e15, g.e25, g.e56, g.e12, g.e16, g.e26⟩)) (evalSlot70PN sd ⟨g.e04, g.e34, g.e46, g.e14, g.e24, g.e45, g.e03, g.e06, g.e01, g.e02, g.e05, g.e36, g.e13, g.e23, g.e35, g.e16, g.e26, g.e56, g.e12, g.e15, g.e25⟩)) (evalSlot70PN sd ⟨g.e04, g.e45, g.e46, g.e14, g.e24, g.e34, g.e05, g.e06, g.e01, g.e02, g.e03, g.e56, g.e15, g.e25, g.e35, g.e16, g.e26, g.e36, g.e12, g.e13, g.e23⟩)) (evalSlot70PN sd ⟨g.e05, g.e15, g.e25, g.e35, g.e45, g.e56, g.e01, g.e02, g.e03, g.e04, g.e06, g.e12, g.e13, g.e14, g.e16, g.e23, g.e24, g.e26, g.e34, g.e36, g.e46⟩)) (evalSlot70PN sd ⟨g.e05, g.e15, g.e35, g.e25, g.e45, g.e56, g.e01, g.e03, g.e02, g.e04, g.e06, g.e13, g.e12, g.e14, g.e16, g.e23, g.e34, g.e36, g.e24, g.e26, g.e46⟩)) (evalSlot70PN sd ⟨g.e05, g.e15, g.e45, g.e25, g.e35, g.e56, g.e01, g.e04, g.e02, g.e03, g.e06, g.e14, g.e12, g.e13, g.e16, g.e24, g.e34, g.e46, g.e23, g.e26, g.e36⟩)) (evalSlot70PN sd ⟨g.e05, g.e15, g.e56, g.e25, g.e35, g.e45, g.e01, g.e06, g.e02, g.e03, g.e04, g.e16, g.e12, g.e13, g.e14, g.e26, g.e36, g.e46, g.e23, g.e24, g.e34⟩)) (evalSlot70PN sd ⟨g.e05, g.e25, g.e35, g.e15, g.e45, g.e56, g.e02, g.e03, g.e01, g.e04, g.e06, g.e23, g.e12, g.e24, g.e26, g.e13, g.e34, g.e36, g.e14, g.e16, g.e46⟩)) (evalSlot70PN sd ⟨g.e05, g.e25, g.e45, g.e15, g.e35, g.e56, g.e02, g.e04, g.e01, g.e03, g.e06, g.e24, g.e12, g.e23, g.e26, g.e14, g.e34, g.e46, g.e13, g.e16, g.e36⟩)) (evalSlot70PN sd ⟨g.e05, g.e25, g.e56, g.e15, g.e35, g.e45, g.e02, g.e06, g.e01, g.e03, g.e04, g.e26, g.e12, g.e23, g.e24, g.e16, g.e36, g.e46, g.e13, g.e14, g.e34⟩)) (evalSlot70PN sd ⟨g.e05, g.e35, g.e45, g.e15, g.e25, g.e56, g.e03, g.e04, g.e01, g.e02, g.e06, g.e34, g.e13, g.e23, g.e36, g.e14, g.e24, g.e46, g.e12, g.e16, g.e26⟩)) (evalSlot70PN sd ⟨g.e05, g.e35, g.e56, g.e15, g.e25, g.e45, g.e03, g.e06, g.e01, g.e02, g.e04, g.e36, g.e13, g.e23, g.e34, g.e16, g.e26, g.e46, g.e12, g.e14, g.e24⟩)) (evalSlot70PN sd ⟨g.e05, g.e45, g.e56, g.e15, g.e25, g.e35, g.e04, g.e06, g.e01, g.e02, g.e03, g.e46, g.e14, g.e24, g.e34, g.e16, g.e26, g.e36, g.e12, g.e13, g.e23⟩)
def sum70DirectPN_c4 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot70PN sd ⟨g.e06, g.e16, g.e26, g.e36, g.e46, g.e56, g.e01, g.e02, g.e03, g.e04, g.e05, g.e12, g.e13, g.e14, g.e15, g.e23, g.e24, g.e25, g.e34, g.e35, g.e45⟩)) (evalSlot70PN sd ⟨g.e06, g.e16, g.e36, g.e26, g.e46, g.e56, g.e01, g.e03, g.e02, g.e04, g.e05, g.e13, g.e12, g.e14, g.e15, g.e23, g.e34, g.e35, g.e24, g.e25, g.e45⟩)) (evalSlot70PN sd ⟨g.e06, g.e16, g.e46, g.e26, g.e36, g.e56, g.e01, g.e04, g.e02, g.e03, g.e05, g.e14, g.e12, g.e13, g.e15, g.e24, g.e34, g.e45, g.e23, g.e25, g.e35⟩)) (evalSlot70PN sd ⟨g.e06, g.e16, g.e56, g.e26, g.e36, g.e46, g.e01, g.e05, g.e02, g.e03, g.e04, g.e15, g.e12, g.e13, g.e14, g.e25, g.e35, g.e45, g.e23, g.e24, g.e34⟩)) (evalSlot70PN sd ⟨g.e06, g.e26, g.e36, g.e16, g.e46, g.e56, g.e02, g.e03, g.e01, g.e04, g.e05, g.e23, g.e12, g.e24, g.e25, g.e13, g.e34, g.e35, g.e14, g.e15, g.e45⟩)) (evalSlot70PN sd ⟨g.e06, g.e26, g.e46, g.e16, g.e36, g.e56, g.e02, g.e04, g.e01, g.e03, g.e05, g.e24, g.e12, g.e23, g.e25, g.e14, g.e34, g.e45, g.e13, g.e15, g.e35⟩)) (evalSlot70PN sd ⟨g.e06, g.e26, g.e56, g.e16, g.e36, g.e46, g.e02, g.e05, g.e01, g.e03, g.e04, g.e25, g.e12, g.e23, g.e24, g.e15, g.e35, g.e45, g.e13, g.e14, g.e34⟩)) (evalSlot70PN sd ⟨g.e06, g.e36, g.e46, g.e16, g.e26, g.e56, g.e03, g.e04, g.e01, g.e02, g.e05, g.e34, g.e13, g.e23, g.e35, g.e14, g.e24, g.e45, g.e12, g.e15, g.e25⟩)) (evalSlot70PN sd ⟨g.e06, g.e36, g.e56, g.e16, g.e26, g.e46, g.e03, g.e05, g.e01, g.e02, g.e04, g.e35, g.e13, g.e23, g.e34, g.e15, g.e25, g.e45, g.e12, g.e14, g.e24⟩)) (evalSlot70PN sd ⟨g.e06, g.e46, g.e56, g.e16, g.e26, g.e36, g.e04, g.e05, g.e01, g.e02, g.e03, g.e45, g.e14, g.e24, g.e34, g.e15, g.e25, g.e35, g.e12, g.e13, g.e23⟩)
def sum70DirectPN (sd : SliceData7) (g : Graph7) : PN := PN.add (PN.add (PN.add (PN.add (sum70DirectPN_c0 sd g) (sum70DirectPN_c1 sd g)) (sum70DirectPN_c2 sd g)) (sum70DirectPN_c3 sd g)) (sum70DirectPN_c4 sd g)

def sum105DirectPN_c0 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot105PN sd ⟨g.e01, g.e02, g.e03, g.e04, g.e05, g.e06, g.e12, g.e13, g.e14, g.e15, g.e16, g.e23, g.e24, g.e25, g.e26, g.e34, g.e35, g.e36, g.e45, g.e46, g.e56⟩)) (evalSlot105PN sd ⟨g.e01, g.e02, g.e03, g.e05, g.e04, g.e06, g.e12, g.e13, g.e15, g.e14, g.e16, g.e23, g.e25, g.e24, g.e26, g.e35, g.e34, g.e36, g.e45, g.e56, g.e46⟩)) (evalSlot105PN sd ⟨g.e01, g.e02, g.e03, g.e06, g.e04, g.e05, g.e12, g.e13, g.e16, g.e14, g.e15, g.e23, g.e26, g.e24, g.e25, g.e36, g.e34, g.e35, g.e46, g.e56, g.e45⟩)) (evalSlot105PN sd ⟨g.e01, g.e03, g.e02, g.e04, g.e05, g.e06, g.e13, g.e12, g.e14, g.e15, g.e16, g.e23, g.e34, g.e35, g.e36, g.e24, g.e25, g.e26, g.e45, g.e46, g.e56⟩)) (evalSlot105PN sd ⟨g.e01, g.e03, g.e02, g.e05, g.e04, g.e06, g.e13, g.e12, g.e15, g.e14, g.e16, g.e23, g.e35, g.e34, g.e36, g.e25, g.e24, g.e26, g.e45, g.e56, g.e46⟩)) (evalSlot105PN sd ⟨g.e01, g.e03, g.e02, g.e06, g.e04, g.e05, g.e13, g.e12, g.e16, g.e14, g.e15, g.e23, g.e36, g.e34, g.e35, g.e26, g.e24, g.e25, g.e46, g.e56, g.e45⟩)) (evalSlot105PN sd ⟨g.e01, g.e04, g.e02, g.e03, g.e05, g.e06, g.e14, g.e12, g.e13, g.e15, g.e16, g.e24, g.e34, g.e45, g.e46, g.e23, g.e25, g.e26, g.e35, g.e36, g.e56⟩)) (evalSlot105PN sd ⟨g.e01, g.e04, g.e02, g.e05, g.e03, g.e06, g.e14, g.e12, g.e15, g.e13, g.e16, g.e24, g.e45, g.e34, g.e46, g.e25, g.e23, g.e26, g.e35, g.e56, g.e36⟩)) (evalSlot105PN sd ⟨g.e01, g.e04, g.e02, g.e06, g.e03, g.e05, g.e14, g.e12, g.e16, g.e13, g.e15, g.e24, g.e46, g.e34, g.e45, g.e26, g.e23, g.e25, g.e36, g.e56, g.e35⟩)) (evalSlot105PN sd ⟨g.e01, g.e05, g.e02, g.e03, g.e04, g.e06, g.e15, g.e12, g.e13, g.e14, g.e16, g.e25, g.e35, g.e45, g.e56, g.e23, g.e24, g.e26, g.e34, g.e36, g.e46⟩)) (evalSlot105PN sd ⟨g.e01, g.e05, g.e02, g.e04, g.e03, g.e06, g.e15, g.e12, g.e14, g.e13, g.e16, g.e25, g.e45, g.e35, g.e56, g.e24, g.e23, g.e26, g.e34, g.e46, g.e36⟩)) (evalSlot105PN sd ⟨g.e01, g.e05, g.e02, g.e06, g.e03, g.e04, g.e15, g.e12, g.e16, g.e13, g.e14, g.e25, g.e56, g.e35, g.e45, g.e26, g.e23, g.e24, g.e36, g.e46, g.e34⟩)) (evalSlot105PN sd ⟨g.e01, g.e06, g.e02, g.e03, g.e04, g.e05, g.e16, g.e12, g.e13, g.e14, g.e15, g.e26, g.e36, g.e46, g.e56, g.e23, g.e24, g.e25, g.e34, g.e35, g.e45⟩)) (evalSlot105PN sd ⟨g.e01, g.e06, g.e02, g.e04, g.e03, g.e05, g.e16, g.e12, g.e14, g.e13, g.e15, g.e26, g.e46, g.e36, g.e56, g.e24, g.e23, g.e25, g.e34, g.e45, g.e35⟩)) (evalSlot105PN sd ⟨g.e01, g.e06, g.e02, g.e05, g.e03, g.e04, g.e16, g.e12, g.e15, g.e13, g.e14, g.e26, g.e56, g.e36, g.e46, g.e25, g.e23, g.e24, g.e35, g.e45, g.e34⟩)
def sum105DirectPN_c1 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot105PN sd ⟨g.e02, g.e03, g.e01, g.e04, g.e05, g.e06, g.e23, g.e12, g.e24, g.e25, g.e26, g.e13, g.e34, g.e35, g.e36, g.e14, g.e15, g.e16, g.e45, g.e46, g.e56⟩)) (evalSlot105PN sd ⟨g.e02, g.e03, g.e01, g.e05, g.e04, g.e06, g.e23, g.e12, g.e25, g.e24, g.e26, g.e13, g.e35, g.e34, g.e36, g.e15, g.e14, g.e16, g.e45, g.e56, g.e46⟩)) (evalSlot105PN sd ⟨g.e02, g.e03, g.e01, g.e06, g.e04, g.e05, g.e23, g.e12, g.e26, g.e24, g.e25, g.e13, g.e36, g.e34, g.e35, g.e16, g.e14, g.e15, g.e46, g.e56, g.e45⟩)) (evalSlot105PN sd ⟨g.e02, g.e04, g.e01, g.e03, g.e05, g.e06, g.e24, g.e12, g.e23, g.e25, g.e26, g.e14, g.e34, g.e45, g.e46, g.e13, g.e15, g.e16, g.e35, g.e36, g.e56⟩)) (evalSlot105PN sd ⟨g.e02, g.e04, g.e01, g.e05, g.e03, g.e06, g.e24, g.e12, g.e25, g.e23, g.e26, g.e14, g.e45, g.e34, g.e46, g.e15, g.e13, g.e16, g.e35, g.e56, g.e36⟩)) (evalSlot105PN sd ⟨g.e02, g.e04, g.e01, g.e06, g.e03, g.e05, g.e24, g.e12, g.e26, g.e23, g.e25, g.e14, g.e46, g.e34, g.e45, g.e16, g.e13, g.e15, g.e36, g.e56, g.e35⟩)) (evalSlot105PN sd ⟨g.e02, g.e05, g.e01, g.e03, g.e04, g.e06, g.e25, g.e12, g.e23, g.e24, g.e26, g.e15, g.e35, g.e45, g.e56, g.e13, g.e14, g.e16, g.e34, g.e36, g.e46⟩)) (evalSlot105PN sd ⟨g.e02, g.e05, g.e01, g.e04, g.e03, g.e06, g.e25, g.e12, g.e24, g.e23, g.e26, g.e15, g.e45, g.e35, g.e56, g.e14, g.e13, g.e16, g.e34, g.e46, g.e36⟩)) (evalSlot105PN sd ⟨g.e02, g.e05, g.e01, g.e06, g.e03, g.e04, g.e25, g.e12, g.e26, g.e23, g.e24, g.e15, g.e56, g.e35, g.e45, g.e16, g.e13, g.e14, g.e36, g.e46, g.e34⟩)) (evalSlot105PN sd ⟨g.e02, g.e06, g.e01, g.e03, g.e04, g.e05, g.e26, g.e12, g.e23, g.e24, g.e25, g.e16, g.e36, g.e46, g.e56, g.e13, g.e14, g.e15, g.e34, g.e35, g.e45⟩)) (evalSlot105PN sd ⟨g.e02, g.e06, g.e01, g.e04, g.e03, g.e05, g.e26, g.e12, g.e24, g.e23, g.e25, g.e16, g.e46, g.e36, g.e56, g.e14, g.e13, g.e15, g.e34, g.e45, g.e35⟩)) (evalSlot105PN sd ⟨g.e02, g.e06, g.e01, g.e05, g.e03, g.e04, g.e26, g.e12, g.e25, g.e23, g.e24, g.e16, g.e56, g.e36, g.e46, g.e15, g.e13, g.e14, g.e35, g.e45, g.e34⟩)) (evalSlot105PN sd ⟨g.e03, g.e04, g.e01, g.e02, g.e05, g.e06, g.e34, g.e13, g.e23, g.e35, g.e36, g.e14, g.e24, g.e45, g.e46, g.e12, g.e15, g.e16, g.e25, g.e26, g.e56⟩)) (evalSlot105PN sd ⟨g.e03, g.e04, g.e01, g.e05, g.e02, g.e06, g.e34, g.e13, g.e35, g.e23, g.e36, g.e14, g.e45, g.e24, g.e46, g.e15, g.e12, g.e16, g.e25, g.e56, g.e26⟩)) (evalSlot105PN sd ⟨g.e03, g.e04, g.e01, g.e06, g.e02, g.e05, g.e34, g.e13, g.e36, g.e23, g.e35, g.e14, g.e46, g.e24, g.e45, g.e16, g.e12, g.e15, g.e26, g.e56, g.e25⟩)
def sum105DirectPN_c2 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot105PN sd ⟨g.e03, g.e05, g.e01, g.e02, g.e04, g.e06, g.e35, g.e13, g.e23, g.e34, g.e36, g.e15, g.e25, g.e45, g.e56, g.e12, g.e14, g.e16, g.e24, g.e26, g.e46⟩)) (evalSlot105PN sd ⟨g.e03, g.e05, g.e01, g.e04, g.e02, g.e06, g.e35, g.e13, g.e34, g.e23, g.e36, g.e15, g.e45, g.e25, g.e56, g.e14, g.e12, g.e16, g.e24, g.e46, g.e26⟩)) (evalSlot105PN sd ⟨g.e03, g.e05, g.e01, g.e06, g.e02, g.e04, g.e35, g.e13, g.e36, g.e23, g.e34, g.e15, g.e56, g.e25, g.e45, g.e16, g.e12, g.e14, g.e26, g.e46, g.e24⟩)) (evalSlot105PN sd ⟨g.e03, g.e06, g.e01, g.e02, g.e04, g.e05, g.e36, g.e13, g.e23, g.e34, g.e35, g.e16, g.e26, g.e46, g.e56, g.e12, g.e14, g.e15, g.e24, g.e25, g.e45⟩)) (evalSlot105PN sd ⟨g.e03, g.e06, g.e01, g.e04, g.e02, g.e05, g.e36, g.e13, g.e34, g.e23, g.e35, g.e16, g.e46, g.e26, g.e56, g.e14, g.e12, g.e15, g.e24, g.e45, g.e25⟩)) (evalSlot105PN sd ⟨g.e03, g.e06, g.e01, g.e05, g.e02, g.e04, g.e36, g.e13, g.e35, g.e23, g.e34, g.e16, g.e56, g.e26, g.e46, g.e15, g.e12, g.e14, g.e25, g.e45, g.e24⟩)) (evalSlot105PN sd ⟨g.e04, g.e05, g.e01, g.e02, g.e03, g.e06, g.e45, g.e14, g.e24, g.e34, g.e46, g.e15, g.e25, g.e35, g.e56, g.e12, g.e13, g.e16, g.e23, g.e26, g.e36⟩)) (evalSlot105PN sd ⟨g.e04, g.e05, g.e01, g.e03, g.e02, g.e06, g.e45, g.e14, g.e34, g.e24, g.e46, g.e15, g.e35, g.e25, g.e56, g.e13, g.e12, g.e16, g.e23, g.e36, g.e26⟩)) (evalSlot105PN sd ⟨g.e04, g.e05, g.e01, g.e06, g.e02, g.e03, g.e45, g.e14, g.e46, g.e24, g.e34, g.e15, g.e56, g.e25, g.e35, g.e16, g.e12, g.e13, g.e26, g.e36, g.e23⟩)) (evalSlot105PN sd ⟨g.e04, g.e06, g.e01, g.e02, g.e03, g.e05, g.e46, g.e14, g.e24, g.e34, g.e45, g.e16, g.e26, g.e36, g.e56, g.e12, g.e13, g.e15, g.e23, g.e25, g.e35⟩)) (evalSlot105PN sd ⟨g.e04, g.e06, g.e01, g.e03, g.e02, g.e05, g.e46, g.e14, g.e34, g.e24, g.e45, g.e16, g.e36, g.e26, g.e56, g.e13, g.e12, g.e15, g.e23, g.e35, g.e25⟩)) (evalSlot105PN sd ⟨g.e04, g.e06, g.e01, g.e05, g.e02, g.e03, g.e46, g.e14, g.e45, g.e24, g.e34, g.e16, g.e56, g.e26, g.e36, g.e15, g.e12, g.e13, g.e25, g.e35, g.e23⟩)) (evalSlot105PN sd ⟨g.e05, g.e06, g.e01, g.e02, g.e03, g.e04, g.e56, g.e15, g.e25, g.e35, g.e45, g.e16, g.e26, g.e36, g.e46, g.e12, g.e13, g.e14, g.e23, g.e24, g.e34⟩)) (evalSlot105PN sd ⟨g.e05, g.e06, g.e01, g.e03, g.e02, g.e04, g.e56, g.e15, g.e35, g.e25, g.e45, g.e16, g.e36, g.e26, g.e46, g.e13, g.e12, g.e14, g.e23, g.e34, g.e24⟩)) (evalSlot105PN sd ⟨g.e05, g.e06, g.e01, g.e04, g.e02, g.e03, g.e56, g.e15, g.e45, g.e25, g.e35, g.e16, g.e46, g.e26, g.e36, g.e14, g.e12, g.e13, g.e24, g.e34, g.e23⟩)
def sum105DirectPN_c3 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot105PN sd ⟨g.e12, g.e13, g.e01, g.e14, g.e15, g.e16, g.e23, g.e02, g.e24, g.e25, g.e26, g.e03, g.e34, g.e35, g.e36, g.e04, g.e05, g.e06, g.e45, g.e46, g.e56⟩)) (evalSlot105PN sd ⟨g.e12, g.e13, g.e01, g.e15, g.e14, g.e16, g.e23, g.e02, g.e25, g.e24, g.e26, g.e03, g.e35, g.e34, g.e36, g.e05, g.e04, g.e06, g.e45, g.e56, g.e46⟩)) (evalSlot105PN sd ⟨g.e12, g.e13, g.e01, g.e16, g.e14, g.e15, g.e23, g.e02, g.e26, g.e24, g.e25, g.e03, g.e36, g.e34, g.e35, g.e06, g.e04, g.e05, g.e46, g.e56, g.e45⟩)) (evalSlot105PN sd ⟨g.e12, g.e14, g.e01, g.e13, g.e15, g.e16, g.e24, g.e02, g.e23, g.e25, g.e26, g.e04, g.e34, g.e45, g.e46, g.e03, g.e05, g.e06, g.e35, g.e36, g.e56⟩)) (evalSlot105PN sd ⟨g.e12, g.e14, g.e01, g.e15, g.e13, g.e16, g.e24, g.e02, g.e25, g.e23, g.e26, g.e04, g.e45, g.e34, g.e46, g.e05, g.e03, g.e06, g.e35, g.e56, g.e36⟩)) (evalSlot105PN sd ⟨g.e12, g.e14, g.e01, g.e16, g.e13, g.e15, g.e24, g.e02, g.e26, g.e23, g.e25, g.e04, g.e46, g.e34, g.e45, g.e06, g.e03, g.e05, g.e36, g.e56, g.e35⟩)) (evalSlot105PN sd ⟨g.e12, g.e15, g.e01, g.e13, g.e14, g.e16, g.e25, g.e02, g.e23, g.e24, g.e26, g.e05, g.e35, g.e45, g.e56, g.e03, g.e04, g.e06, g.e34, g.e36, g.e46⟩)) (evalSlot105PN sd ⟨g.e12, g.e15, g.e01, g.e14, g.e13, g.e16, g.e25, g.e02, g.e24, g.e23, g.e26, g.e05, g.e45, g.e35, g.e56, g.e04, g.e03, g.e06, g.e34, g.e46, g.e36⟩)) (evalSlot105PN sd ⟨g.e12, g.e15, g.e01, g.e16, g.e13, g.e14, g.e25, g.e02, g.e26, g.e23, g.e24, g.e05, g.e56, g.e35, g.e45, g.e06, g.e03, g.e04, g.e36, g.e46, g.e34⟩)) (evalSlot105PN sd ⟨g.e12, g.e16, g.e01, g.e13, g.e14, g.e15, g.e26, g.e02, g.e23, g.e24, g.e25, g.e06, g.e36, g.e46, g.e56, g.e03, g.e04, g.e05, g.e34, g.e35, g.e45⟩)) (evalSlot105PN sd ⟨g.e12, g.e16, g.e01, g.e14, g.e13, g.e15, g.e26, g.e02, g.e24, g.e23, g.e25, g.e06, g.e46, g.e36, g.e56, g.e04, g.e03, g.e05, g.e34, g.e45, g.e35⟩)) (evalSlot105PN sd ⟨g.e12, g.e16, g.e01, g.e15, g.e13, g.e14, g.e26, g.e02, g.e25, g.e23, g.e24, g.e06, g.e56, g.e36, g.e46, g.e05, g.e03, g.e04, g.e35, g.e45, g.e34⟩)) (evalSlot105PN sd ⟨g.e13, g.e14, g.e01, g.e12, g.e15, g.e16, g.e34, g.e03, g.e23, g.e35, g.e36, g.e04, g.e24, g.e45, g.e46, g.e02, g.e05, g.e06, g.e25, g.e26, g.e56⟩)) (evalSlot105PN sd ⟨g.e13, g.e14, g.e01, g.e15, g.e12, g.e16, g.e34, g.e03, g.e35, g.e23, g.e36, g.e04, g.e45, g.e24, g.e46, g.e05, g.e02, g.e06, g.e25, g.e56, g.e26⟩)) (evalSlot105PN sd ⟨g.e13, g.e14, g.e01, g.e16, g.e12, g.e15, g.e34, g.e03, g.e36, g.e23, g.e35, g.e04, g.e46, g.e24, g.e45, g.e06, g.e02, g.e05, g.e26, g.e56, g.e25⟩)
def sum105DirectPN_c4 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot105PN sd ⟨g.e13, g.e15, g.e01, g.e12, g.e14, g.e16, g.e35, g.e03, g.e23, g.e34, g.e36, g.e05, g.e25, g.e45, g.e56, g.e02, g.e04, g.e06, g.e24, g.e26, g.e46⟩)) (evalSlot105PN sd ⟨g.e13, g.e15, g.e01, g.e14, g.e12, g.e16, g.e35, g.e03, g.e34, g.e23, g.e36, g.e05, g.e45, g.e25, g.e56, g.e04, g.e02, g.e06, g.e24, g.e46, g.e26⟩)) (evalSlot105PN sd ⟨g.e13, g.e15, g.e01, g.e16, g.e12, g.e14, g.e35, g.e03, g.e36, g.e23, g.e34, g.e05, g.e56, g.e25, g.e45, g.e06, g.e02, g.e04, g.e26, g.e46, g.e24⟩)) (evalSlot105PN sd ⟨g.e13, g.e16, g.e01, g.e12, g.e14, g.e15, g.e36, g.e03, g.e23, g.e34, g.e35, g.e06, g.e26, g.e46, g.e56, g.e02, g.e04, g.e05, g.e24, g.e25, g.e45⟩)) (evalSlot105PN sd ⟨g.e13, g.e16, g.e01, g.e14, g.e12, g.e15, g.e36, g.e03, g.e34, g.e23, g.e35, g.e06, g.e46, g.e26, g.e56, g.e04, g.e02, g.e05, g.e24, g.e45, g.e25⟩)) (evalSlot105PN sd ⟨g.e13, g.e16, g.e01, g.e15, g.e12, g.e14, g.e36, g.e03, g.e35, g.e23, g.e34, g.e06, g.e56, g.e26, g.e46, g.e05, g.e02, g.e04, g.e25, g.e45, g.e24⟩)) (evalSlot105PN sd ⟨g.e14, g.e15, g.e01, g.e12, g.e13, g.e16, g.e45, g.e04, g.e24, g.e34, g.e46, g.e05, g.e25, g.e35, g.e56, g.e02, g.e03, g.e06, g.e23, g.e26, g.e36⟩)) (evalSlot105PN sd ⟨g.e14, g.e15, g.e01, g.e13, g.e12, g.e16, g.e45, g.e04, g.e34, g.e24, g.e46, g.e05, g.e35, g.e25, g.e56, g.e03, g.e02, g.e06, g.e23, g.e36, g.e26⟩)) (evalSlot105PN sd ⟨g.e14, g.e15, g.e01, g.e16, g.e12, g.e13, g.e45, g.e04, g.e46, g.e24, g.e34, g.e05, g.e56, g.e25, g.e35, g.e06, g.e02, g.e03, g.e26, g.e36, g.e23⟩)) (evalSlot105PN sd ⟨g.e14, g.e16, g.e01, g.e12, g.e13, g.e15, g.e46, g.e04, g.e24, g.e34, g.e45, g.e06, g.e26, g.e36, g.e56, g.e02, g.e03, g.e05, g.e23, g.e25, g.e35⟩)) (evalSlot105PN sd ⟨g.e14, g.e16, g.e01, g.e13, g.e12, g.e15, g.e46, g.e04, g.e34, g.e24, g.e45, g.e06, g.e36, g.e26, g.e56, g.e03, g.e02, g.e05, g.e23, g.e35, g.e25⟩)) (evalSlot105PN sd ⟨g.e14, g.e16, g.e01, g.e15, g.e12, g.e13, g.e46, g.e04, g.e45, g.e24, g.e34, g.e06, g.e56, g.e26, g.e36, g.e05, g.e02, g.e03, g.e25, g.e35, g.e23⟩)) (evalSlot105PN sd ⟨g.e15, g.e16, g.e01, g.e12, g.e13, g.e14, g.e56, g.e05, g.e25, g.e35, g.e45, g.e06, g.e26, g.e36, g.e46, g.e02, g.e03, g.e04, g.e23, g.e24, g.e34⟩)) (evalSlot105PN sd ⟨g.e15, g.e16, g.e01, g.e13, g.e12, g.e14, g.e56, g.e05, g.e35, g.e25, g.e45, g.e06, g.e36, g.e26, g.e46, g.e03, g.e02, g.e04, g.e23, g.e34, g.e24⟩)) (evalSlot105PN sd ⟨g.e15, g.e16, g.e01, g.e14, g.e12, g.e13, g.e56, g.e05, g.e45, g.e25, g.e35, g.e06, g.e46, g.e26, g.e36, g.e04, g.e02, g.e03, g.e24, g.e34, g.e23⟩)
def sum105DirectPN_c5 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot105PN sd ⟨g.e23, g.e24, g.e02, g.e12, g.e25, g.e26, g.e34, g.e03, g.e13, g.e35, g.e36, g.e04, g.e14, g.e45, g.e46, g.e01, g.e05, g.e06, g.e15, g.e16, g.e56⟩)) (evalSlot105PN sd ⟨g.e23, g.e24, g.e02, g.e25, g.e12, g.e26, g.e34, g.e03, g.e35, g.e13, g.e36, g.e04, g.e45, g.e14, g.e46, g.e05, g.e01, g.e06, g.e15, g.e56, g.e16⟩)) (evalSlot105PN sd ⟨g.e23, g.e24, g.e02, g.e26, g.e12, g.e25, g.e34, g.e03, g.e36, g.e13, g.e35, g.e04, g.e46, g.e14, g.e45, g.e06, g.e01, g.e05, g.e16, g.e56, g.e15⟩)) (evalSlot105PN sd ⟨g.e23, g.e25, g.e02, g.e12, g.e24, g.e26, g.e35, g.e03, g.e13, g.e34, g.e36, g.e05, g.e15, g.e45, g.e56, g.e01, g.e04, g.e06, g.e14, g.e16, g.e46⟩)) (evalSlot105PN sd ⟨g.e23, g.e25, g.e02, g.e24, g.e12, g.e26, g.e35, g.e03, g.e34, g.e13, g.e36, g.e05, g.e45, g.e15, g.e56, g.e04, g.e01, g.e06, g.e14, g.e46, g.e16⟩)) (evalSlot105PN sd ⟨g.e23, g.e25, g.e02, g.e26, g.e12, g.e24, g.e35, g.e03, g.e36, g.e13, g.e34, g.e05, g.e56, g.e15, g.e45, g.e06, g.e01, g.e04, g.e16, g.e46, g.e14⟩)) (evalSlot105PN sd ⟨g.e23, g.e26, g.e02, g.e12, g.e24, g.e25, g.e36, g.e03, g.e13, g.e34, g.e35, g.e06, g.e16, g.e46, g.e56, g.e01, g.e04, g.e05, g.e14, g.e15, g.e45⟩)) (evalSlot105PN sd ⟨g.e23, g.e26, g.e02, g.e24, g.e12, g.e25, g.e36, g.e03, g.e34, g.e13, g.e35, g.e06, g.e46, g.e16, g.e56, g.e04, g.e01, g.e05, g.e14, g.e45, g.e15⟩)) (evalSlot105PN sd ⟨g.e23, g.e26, g.e02, g.e25, g.e12, g.e24, g.e36, g.e03, g.e35, g.e13, g.e34, g.e06, g.e56, g.e16, g.e46, g.e05, g.e01, g.e04, g.e15, g.e45, g.e14⟩)) (evalSlot105PN sd ⟨g.e24, g.e25, g.e02, g.e12, g.e23, g.e26, g.e45, g.e04, g.e14, g.e34, g.e46, g.e05, g.e15, g.e35, g.e56, g.e01, g.e03, g.e06, g.e13, g.e16, g.e36⟩)) (evalSlot105PN sd ⟨g.e24, g.e25, g.e02, g.e23, g.e12, g.e26, g.e45, g.e04, g.e34, g.e14, g.e46, g.e05, g.e35, g.e15, g.e56, g.e03, g.e01, g.e06, g.e13, g.e36, g.e16⟩)) (evalSlot105PN sd ⟨g.e24, g.e25, g.e02, g.e26, g.e12, g.e23, g.e45, g.e04, g.e46, g.e14, g.e34, g.e05, g.e56, g.e15, g.e35, g.e06, g.e01, g.e03, g.e16, g.e36, g.e13⟩)) (evalSlot105PN sd ⟨g.e24, g.e26, g.e02, g.e12, g.e23, g.e25, g.e46, g.e04, g.e14, g.e34, g.e45, g.e06, g.e16, g.e36, g.e56, g.e01, g.e03, g.e05, g.e13, g.e15, g.e35⟩)) (evalSlot105PN sd ⟨g.e24, g.e26, g.e02, g.e23, g.e12, g.e25, g.e46, g.e04, g.e34, g.e14, g.e45, g.e06, g.e36, g.e16, g.e56, g.e03, g.e01, g.e05, g.e13, g.e35, g.e15⟩)) (evalSlot105PN sd ⟨g.e24, g.e26, g.e02, g.e25, g.e12, g.e23, g.e46, g.e04, g.e45, g.e14, g.e34, g.e06, g.e56, g.e16, g.e36, g.e05, g.e01, g.e03, g.e15, g.e35, g.e13⟩)
def sum105DirectPN_c6 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot105PN sd ⟨g.e25, g.e26, g.e02, g.e12, g.e23, g.e24, g.e56, g.e05, g.e15, g.e35, g.e45, g.e06, g.e16, g.e36, g.e46, g.e01, g.e03, g.e04, g.e13, g.e14, g.e34⟩)) (evalSlot105PN sd ⟨g.e25, g.e26, g.e02, g.e23, g.e12, g.e24, g.e56, g.e05, g.e35, g.e15, g.e45, g.e06, g.e36, g.e16, g.e46, g.e03, g.e01, g.e04, g.e13, g.e34, g.e14⟩)) (evalSlot105PN sd ⟨g.e25, g.e26, g.e02, g.e24, g.e12, g.e23, g.e56, g.e05, g.e45, g.e15, g.e35, g.e06, g.e46, g.e16, g.e36, g.e04, g.e01, g.e03, g.e14, g.e34, g.e13⟩)) (evalSlot105PN sd ⟨g.e34, g.e35, g.e03, g.e13, g.e23, g.e36, g.e45, g.e04, g.e14, g.e24, g.e46, g.e05, g.e15, g.e25, g.e56, g.e01, g.e02, g.e06, g.e12, g.e16, g.e26⟩)) (evalSlot105PN sd ⟨g.e34, g.e35, g.e03, g.e23, g.e13, g.e36, g.e45, g.e04, g.e24, g.e14, g.e46, g.e05, g.e25, g.e15, g.e56, g.e02, g.e01, g.e06, g.e12, g.e26, g.e16⟩)) (evalSlot105PN sd ⟨g.e34, g.e35, g.e03, g.e36, g.e13, g.e23, g.e45, g.e04, g.e46, g.e14, g.e24, g.e05, g.e56, g.e15, g.e25, g.e06, g.e01, g.e02, g.e16, g.e26, g.e12⟩)) (evalSlot105PN sd ⟨g.e34, g.e36, g.e03, g.e13, g.e23, g.e35, g.e46, g.e04, g.e14, g.e24, g.e45, g.e06, g.e16, g.e26, g.e56, g.e01, g.e02, g.e05, g.e12, g.e15, g.e25⟩)) (evalSlot105PN sd ⟨g.e34, g.e36, g.e03, g.e23, g.e13, g.e35, g.e46, g.e04, g.e24, g.e14, g.e45, g.e06, g.e26, g.e16, g.e56, g.e02, g.e01, g.e05, g.e12, g.e25, g.e15⟩)) (evalSlot105PN sd ⟨g.e34, g.e36, g.e03, g.e35, g.e13, g.e23, g.e46, g.e04, g.e45, g.e14, g.e24, g.e06, g.e56, g.e16, g.e26, g.e05, g.e01, g.e02, g.e15, g.e25, g.e12⟩)) (evalSlot105PN sd ⟨g.e35, g.e36, g.e03, g.e13, g.e23, g.e34, g.e56, g.e05, g.e15, g.e25, g.e45, g.e06, g.e16, g.e26, g.e46, g.e01, g.e02, g.e04, g.e12, g.e14, g.e24⟩)) (evalSlot105PN sd ⟨g.e35, g.e36, g.e03, g.e23, g.e13, g.e34, g.e56, g.e05, g.e25, g.e15, g.e45, g.e06, g.e26, g.e16, g.e46, g.e02, g.e01, g.e04, g.e12, g.e24, g.e14⟩)) (evalSlot105PN sd ⟨g.e35, g.e36, g.e03, g.e34, g.e13, g.e23, g.e56, g.e05, g.e45, g.e15, g.e25, g.e06, g.e46, g.e16, g.e26, g.e04, g.e01, g.e02, g.e14, g.e24, g.e12⟩)) (evalSlot105PN sd ⟨g.e45, g.e46, g.e04, g.e14, g.e24, g.e34, g.e56, g.e05, g.e15, g.e25, g.e35, g.e06, g.e16, g.e26, g.e36, g.e01, g.e02, g.e03, g.e12, g.e13, g.e23⟩)) (evalSlot105PN sd ⟨g.e45, g.e46, g.e04, g.e24, g.e14, g.e34, g.e56, g.e05, g.e25, g.e15, g.e35, g.e06, g.e26, g.e16, g.e36, g.e02, g.e01, g.e03, g.e12, g.e23, g.e13⟩)) (evalSlot105PN sd ⟨g.e45, g.e46, g.e04, g.e34, g.e14, g.e24, g.e56, g.e05, g.e35, g.e15, g.e25, g.e06, g.e36, g.e16, g.e26, g.e03, g.e01, g.e02, g.e13, g.e23, g.e12⟩)
def sum105DirectPN (sd : SliceData7) (g : Graph7) : PN := PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (sum105DirectPN_c0 sd g) (sum105DirectPN_c1 sd g)) (sum105DirectPN_c2 sd g)) (sum105DirectPN_c3 sd g)) (sum105DirectPN_c4 sd g)) (sum105DirectPN_c5 sd g)) (sum105DirectPN_c6 sd g)

def sum210DirectPN_c0 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot210PN sd ⟨g.e01, g.e04, g.e05, g.e02, g.e03, g.e06, g.e14, g.e15, g.e12, g.e13, g.e16, g.e45, g.e24, g.e34, g.e46, g.e25, g.e35, g.e56, g.e23, g.e26, g.e36⟩)) (evalSlot210PN sd ⟨g.e01, g.e03, g.e05, g.e02, g.e04, g.e06, g.e13, g.e15, g.e12, g.e14, g.e16, g.e35, g.e23, g.e34, g.e36, g.e25, g.e45, g.e56, g.e24, g.e26, g.e46⟩)) (evalSlot210PN sd ⟨g.e01, g.e03, g.e04, g.e02, g.e05, g.e06, g.e13, g.e14, g.e12, g.e15, g.e16, g.e34, g.e23, g.e35, g.e36, g.e24, g.e45, g.e46, g.e25, g.e26, g.e56⟩)) (evalSlot210PN sd ⟨g.e01, g.e03, g.e04, g.e02, g.e06, g.e05, g.e13, g.e14, g.e12, g.e16, g.e15, g.e34, g.e23, g.e36, g.e35, g.e24, g.e46, g.e45, g.e26, g.e25, g.e56⟩)) (evalSlot210PN sd ⟨g.e01, g.e02, g.e05, g.e03, g.e04, g.e06, g.e12, g.e15, g.e13, g.e14, g.e16, g.e25, g.e23, g.e24, g.e26, g.e35, g.e45, g.e56, g.e34, g.e36, g.e46⟩)) (evalSlot210PN sd ⟨g.e01, g.e02, g.e04, g.e03, g.e05, g.e06, g.e12, g.e14, g.e13, g.e15, g.e16, g.e24, g.e23, g.e25, g.e26, g.e34, g.e45, g.e46, g.e35, g.e36, g.e56⟩)) (evalSlot210PN sd ⟨g.e01, g.e02, g.e04, g.e03, g.e06, g.e05, g.e12, g.e14, g.e13, g.e16, g.e15, g.e24, g.e23, g.e26, g.e25, g.e34, g.e46, g.e45, g.e36, g.e35, g.e56⟩)) (evalSlot210PN sd ⟨g.e01, g.e02, g.e03, g.e04, g.e05, g.e06, g.e12, g.e13, g.e14, g.e15, g.e16, g.e23, g.e24, g.e25, g.e26, g.e34, g.e35, g.e36, g.e45, g.e46, g.e56⟩)) (evalSlot210PN sd ⟨g.e01, g.e02, g.e03, g.e04, g.e06, g.e05, g.e12, g.e13, g.e14, g.e16, g.e15, g.e23, g.e24, g.e26, g.e25, g.e34, g.e36, g.e35, g.e46, g.e45, g.e56⟩)) (evalSlot210PN sd ⟨g.e01, g.e02, g.e03, g.e05, g.e06, g.e04, g.e12, g.e13, g.e15, g.e16, g.e14, g.e23, g.e25, g.e26, g.e24, g.e35, g.e36, g.e34, g.e56, g.e45, g.e46⟩)) (evalSlot210PN sd ⟨g.e02, g.e04, g.e05, g.e01, g.e03, g.e06, g.e24, g.e25, g.e12, g.e23, g.e26, g.e45, g.e14, g.e34, g.e46, g.e15, g.e35, g.e56, g.e13, g.e16, g.e36⟩)) (evalSlot210PN sd ⟨g.e02, g.e03, g.e05, g.e01, g.e04, g.e06, g.e23, g.e25, g.e12, g.e24, g.e26, g.e35, g.e13, g.e34, g.e36, g.e15, g.e45, g.e56, g.e14, g.e16, g.e46⟩)) (evalSlot210PN sd ⟨g.e02, g.e03, g.e04, g.e01, g.e05, g.e06, g.e23, g.e24, g.e12, g.e25, g.e26, g.e34, g.e13, g.e35, g.e36, g.e14, g.e45, g.e46, g.e15, g.e16, g.e56⟩)) (evalSlot210PN sd ⟨g.e02, g.e03, g.e04, g.e01, g.e06, g.e05, g.e23, g.e24, g.e12, g.e26, g.e25, g.e34, g.e13, g.e36, g.e35, g.e14, g.e46, g.e45, g.e16, g.e15, g.e56⟩)) (evalSlot210PN sd ⟨g.e02, g.e01, g.e05, g.e03, g.e04, g.e06, g.e12, g.e25, g.e23, g.e24, g.e26, g.e15, g.e13, g.e14, g.e16, g.e35, g.e45, g.e56, g.e34, g.e36, g.e46⟩)
def sum210DirectPN_c1 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot210PN sd ⟨g.e02, g.e01, g.e04, g.e03, g.e05, g.e06, g.e12, g.e24, g.e23, g.e25, g.e26, g.e14, g.e13, g.e15, g.e16, g.e34, g.e45, g.e46, g.e35, g.e36, g.e56⟩)) (evalSlot210PN sd ⟨g.e02, g.e01, g.e04, g.e03, g.e06, g.e05, g.e12, g.e24, g.e23, g.e26, g.e25, g.e14, g.e13, g.e16, g.e15, g.e34, g.e46, g.e45, g.e36, g.e35, g.e56⟩)) (evalSlot210PN sd ⟨g.e02, g.e01, g.e03, g.e04, g.e05, g.e06, g.e12, g.e23, g.e24, g.e25, g.e26, g.e13, g.e14, g.e15, g.e16, g.e34, g.e35, g.e36, g.e45, g.e46, g.e56⟩)) (evalSlot210PN sd ⟨g.e02, g.e01, g.e03, g.e04, g.e06, g.e05, g.e12, g.e23, g.e24, g.e26, g.e25, g.e13, g.e14, g.e16, g.e15, g.e34, g.e36, g.e35, g.e46, g.e45, g.e56⟩)) (evalSlot210PN sd ⟨g.e02, g.e01, g.e03, g.e05, g.e06, g.e04, g.e12, g.e23, g.e25, g.e26, g.e24, g.e13, g.e15, g.e16, g.e14, g.e35, g.e36, g.e34, g.e56, g.e45, g.e46⟩)) (evalSlot210PN sd ⟨g.e03, g.e04, g.e05, g.e01, g.e02, g.e06, g.e34, g.e35, g.e13, g.e23, g.e36, g.e45, g.e14, g.e24, g.e46, g.e15, g.e25, g.e56, g.e12, g.e16, g.e26⟩)) (evalSlot210PN sd ⟨g.e03, g.e02, g.e05, g.e01, g.e04, g.e06, g.e23, g.e35, g.e13, g.e34, g.e36, g.e25, g.e12, g.e24, g.e26, g.e15, g.e45, g.e56, g.e14, g.e16, g.e46⟩)) (evalSlot210PN sd ⟨g.e03, g.e02, g.e04, g.e01, g.e05, g.e06, g.e23, g.e34, g.e13, g.e35, g.e36, g.e24, g.e12, g.e25, g.e26, g.e14, g.e45, g.e46, g.e15, g.e16, g.e56⟩)) (evalSlot210PN sd ⟨g.e03, g.e02, g.e04, g.e01, g.e06, g.e05, g.e23, g.e34, g.e13, g.e36, g.e35, g.e24, g.e12, g.e26, g.e25, g.e14, g.e46, g.e45, g.e16, g.e15, g.e56⟩)) (evalSlot210PN sd ⟨g.e03, g.e01, g.e05, g.e02, g.e04, g.e06, g.e13, g.e35, g.e23, g.e34, g.e36, g.e15, g.e12, g.e14, g.e16, g.e25, g.e45, g.e56, g.e24, g.e26, g.e46⟩)) (evalSlot210PN sd ⟨g.e03, g.e01, g.e04, g.e02, g.e05, g.e06, g.e13, g.e34, g.e23, g.e35, g.e36, g.e14, g.e12, g.e15, g.e16, g.e24, g.e45, g.e46, g.e25, g.e26, g.e56⟩)) (evalSlot210PN sd ⟨g.e03, g.e01, g.e04, g.e02, g.e06, g.e05, g.e13, g.e34, g.e23, g.e36, g.e35, g.e14, g.e12, g.e16, g.e15, g.e24, g.e46, g.e45, g.e26, g.e25, g.e56⟩)) (evalSlot210PN sd ⟨g.e03, g.e01, g.e02, g.e04, g.e05, g.e06, g.e13, g.e23, g.e34, g.e35, g.e36, g.e12, g.e14, g.e15, g.e16, g.e24, g.e25, g.e26, g.e45, g.e46, g.e56⟩)) (evalSlot210PN sd ⟨g.e03, g.e01, g.e02, g.e04, g.e06, g.e05, g.e13, g.e23, g.e34, g.e36, g.e35, g.e12, g.e14, g.e16, g.e15, g.e24, g.e26, g.e25, g.e46, g.e45, g.e56⟩)) (evalSlot210PN sd ⟨g.e03, g.e01, g.e02, g.e05, g.e06, g.e04, g.e13, g.e23, g.e35, g.e36, g.e34, g.e12, g.e15, g.e16, g.e14, g.e25, g.e26, g.e24, g.e56, g.e45, g.e46⟩)
def sum210DirectPN_c2 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot210PN sd ⟨g.e04, g.e03, g.e05, g.e01, g.e02, g.e06, g.e34, g.e45, g.e14, g.e24, g.e46, g.e35, g.e13, g.e23, g.e36, g.e15, g.e25, g.e56, g.e12, g.e16, g.e26⟩)) (evalSlot210PN sd ⟨g.e04, g.e02, g.e05, g.e01, g.e03, g.e06, g.e24, g.e45, g.e14, g.e34, g.e46, g.e25, g.e12, g.e23, g.e26, g.e15, g.e35, g.e56, g.e13, g.e16, g.e36⟩)) (evalSlot210PN sd ⟨g.e04, g.e02, g.e03, g.e01, g.e05, g.e06, g.e24, g.e34, g.e14, g.e45, g.e46, g.e23, g.e12, g.e25, g.e26, g.e13, g.e35, g.e36, g.e15, g.e16, g.e56⟩)) (evalSlot210PN sd ⟨g.e04, g.e02, g.e03, g.e01, g.e06, g.e05, g.e24, g.e34, g.e14, g.e46, g.e45, g.e23, g.e12, g.e26, g.e25, g.e13, g.e36, g.e35, g.e16, g.e15, g.e56⟩)) (evalSlot210PN sd ⟨g.e04, g.e01, g.e05, g.e02, g.e03, g.e06, g.e14, g.e45, g.e24, g.e34, g.e46, g.e15, g.e12, g.e13, g.e16, g.e25, g.e35, g.e56, g.e23, g.e26, g.e36⟩)) (evalSlot210PN sd ⟨g.e04, g.e01, g.e03, g.e02, g.e05, g.e06, g.e14, g.e34, g.e24, g.e45, g.e46, g.e13, g.e12, g.e15, g.e16, g.e23, g.e35, g.e36, g.e25, g.e26, g.e56⟩)) (evalSlot210PN sd ⟨g.e04, g.e01, g.e03, g.e02, g.e06, g.e05, g.e14, g.e34, g.e24, g.e46, g.e45, g.e13, g.e12, g.e16, g.e15, g.e23, g.e36, g.e35, g.e26, g.e25, g.e56⟩)) (evalSlot210PN sd ⟨g.e04, g.e01, g.e02, g.e03, g.e05, g.e06, g.e14, g.e24, g.e34, g.e45, g.e46, g.e12, g.e13, g.e15, g.e16, g.e23, g.e25, g.e26, g.e35, g.e36, g.e56⟩)) (evalSlot210PN sd ⟨g.e04, g.e01, g.e02, g.e03, g.e06, g.e05, g.e14, g.e24, g.e34, g.e46, g.e45, g.e12, g.e13, g.e16, g.e15, g.e23, g.e26, g.e25, g.e36, g.e35, g.e56⟩)) (evalSlot210PN sd ⟨g.e04, g.e01, g.e02, g.e05, g.e06, g.e03, g.e14, g.e24, g.e45, g.e46, g.e34, g.e12, g.e15, g.e16, g.e13, g.e25, g.e26, g.e23, g.e56, g.e35, g.e36⟩)) (evalSlot210PN sd ⟨g.e05, g.e03, g.e04, g.e01, g.e02, g.e06, g.e35, g.e45, g.e15, g.e25, g.e56, g.e34, g.e13, g.e23, g.e36, g.e14, g.e24, g.e46, g.e12, g.e16, g.e26⟩)) (evalSlot210PN sd ⟨g.e05, g.e02, g.e04, g.e01, g.e03, g.e06, g.e25, g.e45, g.e15, g.e35, g.e56, g.e24, g.e12, g.e23, g.e26, g.e14, g.e34, g.e46, g.e13, g.e16, g.e36⟩)) (evalSlot210PN sd ⟨g.e05, g.e02, g.e03, g.e01, g.e04, g.e06, g.e25, g.e35, g.e15, g.e45, g.e56, g.e23, g.e12, g.e24, g.e26, g.e13, g.e34, g.e36, g.e14, g.e16, g.e46⟩)) (evalSlot210PN sd ⟨g.e05, g.e02, g.e03, g.e01, g.e06, g.e04, g.e25, g.e35, g.e15, g.e56, g.e45, g.e23, g.e12, g.e26, g.e24, g.e13, g.e36, g.e34, g.e16, g.e14, g.e46⟩)) (evalSlot210PN sd ⟨g.e05, g.e01, g.e04, g.e02, g.e03, g.e06, g.e15, g.e45, g.e25, g.e35, g.e56, g.e14, g.e12, g.e13, g.e16, g.e24, g.e34, g.e46, g.e23, g.e26, g.e36⟩)
def sum210DirectPN_c3 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot210PN sd ⟨g.e05, g.e01, g.e03, g.e02, g.e04, g.e06, g.e15, g.e35, g.e25, g.e45, g.e56, g.e13, g.e12, g.e14, g.e16, g.e23, g.e34, g.e36, g.e24, g.e26, g.e46⟩)) (evalSlot210PN sd ⟨g.e05, g.e01, g.e03, g.e02, g.e06, g.e04, g.e15, g.e35, g.e25, g.e56, g.e45, g.e13, g.e12, g.e16, g.e14, g.e23, g.e36, g.e34, g.e26, g.e24, g.e46⟩)) (evalSlot210PN sd ⟨g.e05, g.e01, g.e02, g.e03, g.e04, g.e06, g.e15, g.e25, g.e35, g.e45, g.e56, g.e12, g.e13, g.e14, g.e16, g.e23, g.e24, g.e26, g.e34, g.e36, g.e46⟩)) (evalSlot210PN sd ⟨g.e05, g.e01, g.e02, g.e03, g.e06, g.e04, g.e15, g.e25, g.e35, g.e56, g.e45, g.e12, g.e13, g.e16, g.e14, g.e23, g.e26, g.e24, g.e36, g.e34, g.e46⟩)) (evalSlot210PN sd ⟨g.e05, g.e01, g.e02, g.e04, g.e06, g.e03, g.e15, g.e25, g.e45, g.e56, g.e35, g.e12, g.e14, g.e16, g.e13, g.e24, g.e26, g.e23, g.e46, g.e34, g.e36⟩)) (evalSlot210PN sd ⟨g.e06, g.e03, g.e04, g.e01, g.e02, g.e05, g.e36, g.e46, g.e16, g.e26, g.e56, g.e34, g.e13, g.e23, g.e35, g.e14, g.e24, g.e45, g.e12, g.e15, g.e25⟩)) (evalSlot210PN sd ⟨g.e06, g.e02, g.e04, g.e01, g.e03, g.e05, g.e26, g.e46, g.e16, g.e36, g.e56, g.e24, g.e12, g.e23, g.e25, g.e14, g.e34, g.e45, g.e13, g.e15, g.e35⟩)) (evalSlot210PN sd ⟨g.e06, g.e02, g.e03, g.e01, g.e04, g.e05, g.e26, g.e36, g.e16, g.e46, g.e56, g.e23, g.e12, g.e24, g.e25, g.e13, g.e34, g.e35, g.e14, g.e15, g.e45⟩)) (evalSlot210PN sd ⟨g.e06, g.e02, g.e03, g.e01, g.e05, g.e04, g.e26, g.e36, g.e16, g.e56, g.e46, g.e23, g.e12, g.e25, g.e24, g.e13, g.e35, g.e34, g.e15, g.e14, g.e45⟩)) (evalSlot210PN sd ⟨g.e06, g.e01, g.e04, g.e02, g.e03, g.e05, g.e16, g.e46, g.e26, g.e36, g.e56, g.e14, g.e12, g.e13, g.e15, g.e24, g.e34, g.e45, g.e23, g.e25, g.e35⟩)) (evalSlot210PN sd ⟨g.e06, g.e01, g.e03, g.e02, g.e04, g.e05, g.e16, g.e36, g.e26, g.e46, g.e56, g.e13, g.e12, g.e14, g.e15, g.e23, g.e34, g.e35, g.e24, g.e25, g.e45⟩)) (evalSlot210PN sd ⟨g.e06, g.e01, g.e03, g.e02, g.e05, g.e04, g.e16, g.e36, g.e26, g.e56, g.e46, g.e13, g.e12, g.e15, g.e14, g.e23, g.e35, g.e34, g.e25, g.e24, g.e45⟩)) (evalSlot210PN sd ⟨g.e06, g.e01, g.e02, g.e03, g.e04, g.e05, g.e16, g.e26, g.e36, g.e46, g.e56, g.e12, g.e13, g.e14, g.e15, g.e23, g.e24, g.e25, g.e34, g.e35, g.e45⟩)) (evalSlot210PN sd ⟨g.e06, g.e01, g.e02, g.e03, g.e05, g.e04, g.e16, g.e26, g.e36, g.e56, g.e46, g.e12, g.e13, g.e15, g.e14, g.e23, g.e25, g.e24, g.e35, g.e34, g.e45⟩)) (evalSlot210PN sd ⟨g.e06, g.e01, g.e02, g.e04, g.e05, g.e03, g.e16, g.e26, g.e46, g.e56, g.e36, g.e12, g.e14, g.e15, g.e13, g.e24, g.e25, g.e23, g.e45, g.e34, g.e35⟩)
def sum210DirectPN_c4 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot210PN sd ⟨g.e12, g.e14, g.e15, g.e01, g.e13, g.e16, g.e24, g.e25, g.e02, g.e23, g.e26, g.e45, g.e04, g.e34, g.e46, g.e05, g.e35, g.e56, g.e03, g.e06, g.e36⟩)) (evalSlot210PN sd ⟨g.e12, g.e13, g.e15, g.e01, g.e14, g.e16, g.e23, g.e25, g.e02, g.e24, g.e26, g.e35, g.e03, g.e34, g.e36, g.e05, g.e45, g.e56, g.e04, g.e06, g.e46⟩)) (evalSlot210PN sd ⟨g.e12, g.e13, g.e14, g.e01, g.e15, g.e16, g.e23, g.e24, g.e02, g.e25, g.e26, g.e34, g.e03, g.e35, g.e36, g.e04, g.e45, g.e46, g.e05, g.e06, g.e56⟩)) (evalSlot210PN sd ⟨g.e12, g.e13, g.e14, g.e01, g.e16, g.e15, g.e23, g.e24, g.e02, g.e26, g.e25, g.e34, g.e03, g.e36, g.e35, g.e04, g.e46, g.e45, g.e06, g.e05, g.e56⟩)) (evalSlot210PN sd ⟨g.e12, g.e01, g.e15, g.e13, g.e14, g.e16, g.e02, g.e25, g.e23, g.e24, g.e26, g.e05, g.e03, g.e04, g.e06, g.e35, g.e45, g.e56, g.e34, g.e36, g.e46⟩)) (evalSlot210PN sd ⟨g.e12, g.e01, g.e14, g.e13, g.e15, g.e16, g.e02, g.e24, g.e23, g.e25, g.e26, g.e04, g.e03, g.e05, g.e06, g.e34, g.e45, g.e46, g.e35, g.e36, g.e56⟩)) (evalSlot210PN sd ⟨g.e12, g.e01, g.e14, g.e13, g.e16, g.e15, g.e02, g.e24, g.e23, g.e26, g.e25, g.e04, g.e03, g.e06, g.e05, g.e34, g.e46, g.e45, g.e36, g.e35, g.e56⟩)) (evalSlot210PN sd ⟨g.e12, g.e01, g.e13, g.e14, g.e15, g.e16, g.e02, g.e23, g.e24, g.e25, g.e26, g.e03, g.e04, g.e05, g.e06, g.e34, g.e35, g.e36, g.e45, g.e46, g.e56⟩)) (evalSlot210PN sd ⟨g.e12, g.e01, g.e13, g.e14, g.e16, g.e15, g.e02, g.e23, g.e24, g.e26, g.e25, g.e03, g.e04, g.e06, g.e05, g.e34, g.e36, g.e35, g.e46, g.e45, g.e56⟩)) (evalSlot210PN sd ⟨g.e12, g.e01, g.e13, g.e15, g.e16, g.e14, g.e02, g.e23, g.e25, g.e26, g.e24, g.e03, g.e05, g.e06, g.e04, g.e35, g.e36, g.e34, g.e56, g.e45, g.e46⟩)) (evalSlot210PN sd ⟨g.e13, g.e14, g.e15, g.e01, g.e12, g.e16, g.e34, g.e35, g.e03, g.e23, g.e36, g.e45, g.e04, g.e24, g.e46, g.e05, g.e25, g.e56, g.e02, g.e06, g.e26⟩)) (evalSlot210PN sd ⟨g.e13, g.e12, g.e15, g.e01, g.e14, g.e16, g.e23, g.e35, g.e03, g.e34, g.e36, g.e25, g.e02, g.e24, g.e26, g.e05, g.e45, g.e56, g.e04, g.e06, g.e46⟩)) (evalSlot210PN sd ⟨g.e13, g.e12, g.e14, g.e01, g.e15, g.e16, g.e23, g.e34, g.e03, g.e35, g.e36, g.e24, g.e02, g.e25, g.e26, g.e04, g.e45, g.e46, g.e05, g.e06, g.e56⟩)) (evalSlot210PN sd ⟨g.e13, g.e12, g.e14, g.e01, g.e16, g.e15, g.e23, g.e34, g.e03, g.e36, g.e35, g.e24, g.e02, g.e26, g.e25, g.e04, g.e46, g.e45, g.e06, g.e05, g.e56⟩)) (evalSlot210PN sd ⟨g.e13, g.e01, g.e15, g.e12, g.e14, g.e16, g.e03, g.e35, g.e23, g.e34, g.e36, g.e05, g.e02, g.e04, g.e06, g.e25, g.e45, g.e56, g.e24, g.e26, g.e46⟩)
def sum210DirectPN_c5 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot210PN sd ⟨g.e13, g.e01, g.e14, g.e12, g.e15, g.e16, g.e03, g.e34, g.e23, g.e35, g.e36, g.e04, g.e02, g.e05, g.e06, g.e24, g.e45, g.e46, g.e25, g.e26, g.e56⟩)) (evalSlot210PN sd ⟨g.e13, g.e01, g.e14, g.e12, g.e16, g.e15, g.e03, g.e34, g.e23, g.e36, g.e35, g.e04, g.e02, g.e06, g.e05, g.e24, g.e46, g.e45, g.e26, g.e25, g.e56⟩)) (evalSlot210PN sd ⟨g.e13, g.e01, g.e12, g.e14, g.e15, g.e16, g.e03, g.e23, g.e34, g.e35, g.e36, g.e02, g.e04, g.e05, g.e06, g.e24, g.e25, g.e26, g.e45, g.e46, g.e56⟩)) (evalSlot210PN sd ⟨g.e13, g.e01, g.e12, g.e14, g.e16, g.e15, g.e03, g.e23, g.e34, g.e36, g.e35, g.e02, g.e04, g.e06, g.e05, g.e24, g.e26, g.e25, g.e46, g.e45, g.e56⟩)) (evalSlot210PN sd ⟨g.e13, g.e01, g.e12, g.e15, g.e16, g.e14, g.e03, g.e23, g.e35, g.e36, g.e34, g.e02, g.e05, g.e06, g.e04, g.e25, g.e26, g.e24, g.e56, g.e45, g.e46⟩)) (evalSlot210PN sd ⟨g.e14, g.e13, g.e15, g.e01, g.e12, g.e16, g.e34, g.e45, g.e04, g.e24, g.e46, g.e35, g.e03, g.e23, g.e36, g.e05, g.e25, g.e56, g.e02, g.e06, g.e26⟩)) (evalSlot210PN sd ⟨g.e14, g.e12, g.e15, g.e01, g.e13, g.e16, g.e24, g.e45, g.e04, g.e34, g.e46, g.e25, g.e02, g.e23, g.e26, g.e05, g.e35, g.e56, g.e03, g.e06, g.e36⟩)) (evalSlot210PN sd ⟨g.e14, g.e12, g.e13, g.e01, g.e15, g.e16, g.e24, g.e34, g.e04, g.e45, g.e46, g.e23, g.e02, g.e25, g.e26, g.e03, g.e35, g.e36, g.e05, g.e06, g.e56⟩)) (evalSlot210PN sd ⟨g.e14, g.e12, g.e13, g.e01, g.e16, g.e15, g.e24, g.e34, g.e04, g.e46, g.e45, g.e23, g.e02, g.e26, g.e25, g.e03, g.e36, g.e35, g.e06, g.e05, g.e56⟩)) (evalSlot210PN sd ⟨g.e14, g.e01, g.e15, g.e12, g.e13, g.e16, g.e04, g.e45, g.e24, g.e34, g.e46, g.e05, g.e02, g.e03, g.e06, g.e25, g.e35, g.e56, g.e23, g.e26, g.e36⟩)) (evalSlot210PN sd ⟨g.e14, g.e01, g.e13, g.e12, g.e15, g.e16, g.e04, g.e34, g.e24, g.e45, g.e46, g.e03, g.e02, g.e05, g.e06, g.e23, g.e35, g.e36, g.e25, g.e26, g.e56⟩)) (evalSlot210PN sd ⟨g.e14, g.e01, g.e13, g.e12, g.e16, g.e15, g.e04, g.e34, g.e24, g.e46, g.e45, g.e03, g.e02, g.e06, g.e05, g.e23, g.e36, g.e35, g.e26, g.e25, g.e56⟩)) (evalSlot210PN sd ⟨g.e14, g.e01, g.e12, g.e13, g.e15, g.e16, g.e04, g.e24, g.e34, g.e45, g.e46, g.e02, g.e03, g.e05, g.e06, g.e23, g.e25, g.e26, g.e35, g.e36, g.e56⟩)) (evalSlot210PN sd ⟨g.e14, g.e01, g.e12, g.e13, g.e16, g.e15, g.e04, g.e24, g.e34, g.e46, g.e45, g.e02, g.e03, g.e06, g.e05, g.e23, g.e26, g.e25, g.e36, g.e35, g.e56⟩)) (evalSlot210PN sd ⟨g.e14, g.e01, g.e12, g.e15, g.e16, g.e13, g.e04, g.e24, g.e45, g.e46, g.e34, g.e02, g.e05, g.e06, g.e03, g.e25, g.e26, g.e23, g.e56, g.e35, g.e36⟩)
def sum210DirectPN_c6 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot210PN sd ⟨g.e15, g.e13, g.e14, g.e01, g.e12, g.e16, g.e35, g.e45, g.e05, g.e25, g.e56, g.e34, g.e03, g.e23, g.e36, g.e04, g.e24, g.e46, g.e02, g.e06, g.e26⟩)) (evalSlot210PN sd ⟨g.e15, g.e12, g.e14, g.e01, g.e13, g.e16, g.e25, g.e45, g.e05, g.e35, g.e56, g.e24, g.e02, g.e23, g.e26, g.e04, g.e34, g.e46, g.e03, g.e06, g.e36⟩)) (evalSlot210PN sd ⟨g.e15, g.e12, g.e13, g.e01, g.e14, g.e16, g.e25, g.e35, g.e05, g.e45, g.e56, g.e23, g.e02, g.e24, g.e26, g.e03, g.e34, g.e36, g.e04, g.e06, g.e46⟩)) (evalSlot210PN sd ⟨g.e15, g.e12, g.e13, g.e01, g.e16, g.e14, g.e25, g.e35, g.e05, g.e56, g.e45, g.e23, g.e02, g.e26, g.e24, g.e03, g.e36, g.e34, g.e06, g.e04, g.e46⟩)) (evalSlot210PN sd ⟨g.e15, g.e01, g.e14, g.e12, g.e13, g.e16, g.e05, g.e45, g.e25, g.e35, g.e56, g.e04, g.e02, g.e03, g.e06, g.e24, g.e34, g.e46, g.e23, g.e26, g.e36⟩)) (evalSlot210PN sd ⟨g.e15, g.e01, g.e13, g.e12, g.e14, g.e16, g.e05, g.e35, g.e25, g.e45, g.e56, g.e03, g.e02, g.e04, g.e06, g.e23, g.e34, g.e36, g.e24, g.e26, g.e46⟩)) (evalSlot210PN sd ⟨g.e15, g.e01, g.e13, g.e12, g.e16, g.e14, g.e05, g.e35, g.e25, g.e56, g.e45, g.e03, g.e02, g.e06, g.e04, g.e23, g.e36, g.e34, g.e26, g.e24, g.e46⟩)) (evalSlot210PN sd ⟨g.e15, g.e01, g.e12, g.e13, g.e14, g.e16, g.e05, g.e25, g.e35, g.e45, g.e56, g.e02, g.e03, g.e04, g.e06, g.e23, g.e24, g.e26, g.e34, g.e36, g.e46⟩)) (evalSlot210PN sd ⟨g.e15, g.e01, g.e12, g.e13, g.e16, g.e14, g.e05, g.e25, g.e35, g.e56, g.e45, g.e02, g.e03, g.e06, g.e04, g.e23, g.e26, g.e24, g.e36, g.e34, g.e46⟩)) (evalSlot210PN sd ⟨g.e15, g.e01, g.e12, g.e14, g.e16, g.e13, g.e05, g.e25, g.e45, g.e56, g.e35, g.e02, g.e04, g.e06, g.e03, g.e24, g.e26, g.e23, g.e46, g.e34, g.e36⟩)) (evalSlot210PN sd ⟨g.e16, g.e13, g.e14, g.e01, g.e12, g.e15, g.e36, g.e46, g.e06, g.e26, g.e56, g.e34, g.e03, g.e23, g.e35, g.e04, g.e24, g.e45, g.e02, g.e05, g.e25⟩)) (evalSlot210PN sd ⟨g.e16, g.e12, g.e14, g.e01, g.e13, g.e15, g.e26, g.e46, g.e06, g.e36, g.e56, g.e24, g.e02, g.e23, g.e25, g.e04, g.e34, g.e45, g.e03, g.e05, g.e35⟩)) (evalSlot210PN sd ⟨g.e16, g.e12, g.e13, g.e01, g.e14, g.e15, g.e26, g.e36, g.e06, g.e46, g.e56, g.e23, g.e02, g.e24, g.e25, g.e03, g.e34, g.e35, g.e04, g.e05, g.e45⟩)) (evalSlot210PN sd ⟨g.e16, g.e12, g.e13, g.e01, g.e15, g.e14, g.e26, g.e36, g.e06, g.e56, g.e46, g.e23, g.e02, g.e25, g.e24, g.e03, g.e35, g.e34, g.e05, g.e04, g.e45⟩)) (evalSlot210PN sd ⟨g.e16, g.e01, g.e14, g.e12, g.e13, g.e15, g.e06, g.e46, g.e26, g.e36, g.e56, g.e04, g.e02, g.e03, g.e05, g.e24, g.e34, g.e45, g.e23, g.e25, g.e35⟩)
def sum210DirectPN_c7 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot210PN sd ⟨g.e16, g.e01, g.e13, g.e12, g.e14, g.e15, g.e06, g.e36, g.e26, g.e46, g.e56, g.e03, g.e02, g.e04, g.e05, g.e23, g.e34, g.e35, g.e24, g.e25, g.e45⟩)) (evalSlot210PN sd ⟨g.e16, g.e01, g.e13, g.e12, g.e15, g.e14, g.e06, g.e36, g.e26, g.e56, g.e46, g.e03, g.e02, g.e05, g.e04, g.e23, g.e35, g.e34, g.e25, g.e24, g.e45⟩)) (evalSlot210PN sd ⟨g.e16, g.e01, g.e12, g.e13, g.e14, g.e15, g.e06, g.e26, g.e36, g.e46, g.e56, g.e02, g.e03, g.e04, g.e05, g.e23, g.e24, g.e25, g.e34, g.e35, g.e45⟩)) (evalSlot210PN sd ⟨g.e16, g.e01, g.e12, g.e13, g.e15, g.e14, g.e06, g.e26, g.e36, g.e56, g.e46, g.e02, g.e03, g.e05, g.e04, g.e23, g.e25, g.e24, g.e35, g.e34, g.e45⟩)) (evalSlot210PN sd ⟨g.e16, g.e01, g.e12, g.e14, g.e15, g.e13, g.e06, g.e26, g.e46, g.e56, g.e36, g.e02, g.e04, g.e05, g.e03, g.e24, g.e25, g.e23, g.e45, g.e34, g.e35⟩)) (evalSlot210PN sd ⟨g.e23, g.e24, g.e25, g.e02, g.e12, g.e26, g.e34, g.e35, g.e03, g.e13, g.e36, g.e45, g.e04, g.e14, g.e46, g.e05, g.e15, g.e56, g.e01, g.e06, g.e16⟩)) (evalSlot210PN sd ⟨g.e23, g.e12, g.e25, g.e02, g.e24, g.e26, g.e13, g.e35, g.e03, g.e34, g.e36, g.e15, g.e01, g.e14, g.e16, g.e05, g.e45, g.e56, g.e04, g.e06, g.e46⟩)) (evalSlot210PN sd ⟨g.e23, g.e12, g.e24, g.e02, g.e25, g.e26, g.e13, g.e34, g.e03, g.e35, g.e36, g.e14, g.e01, g.e15, g.e16, g.e04, g.e45, g.e46, g.e05, g.e06, g.e56⟩)) (evalSlot210PN sd ⟨g.e23, g.e12, g.e24, g.e02, g.e26, g.e25, g.e13, g.e34, g.e03, g.e36, g.e35, g.e14, g.e01, g.e16, g.e15, g.e04, g.e46, g.e45, g.e06, g.e05, g.e56⟩)) (evalSlot210PN sd ⟨g.e23, g.e02, g.e25, g.e12, g.e24, g.e26, g.e03, g.e35, g.e13, g.e34, g.e36, g.e05, g.e01, g.e04, g.e06, g.e15, g.e45, g.e56, g.e14, g.e16, g.e46⟩)) (evalSlot210PN sd ⟨g.e23, g.e02, g.e24, g.e12, g.e25, g.e26, g.e03, g.e34, g.e13, g.e35, g.e36, g.e04, g.e01, g.e05, g.e06, g.e14, g.e45, g.e46, g.e15, g.e16, g.e56⟩)) (evalSlot210PN sd ⟨g.e23, g.e02, g.e24, g.e12, g.e26, g.e25, g.e03, g.e34, g.e13, g.e36, g.e35, g.e04, g.e01, g.e06, g.e05, g.e14, g.e46, g.e45, g.e16, g.e15, g.e56⟩)) (evalSlot210PN sd ⟨g.e23, g.e02, g.e12, g.e24, g.e25, g.e26, g.e03, g.e13, g.e34, g.e35, g.e36, g.e01, g.e04, g.e05, g.e06, g.e14, g.e15, g.e16, g.e45, g.e46, g.e56⟩)) (evalSlot210PN sd ⟨g.e23, g.e02, g.e12, g.e24, g.e26, g.e25, g.e03, g.e13, g.e34, g.e36, g.e35, g.e01, g.e04, g.e06, g.e05, g.e14, g.e16, g.e15, g.e46, g.e45, g.e56⟩)) (evalSlot210PN sd ⟨g.e23, g.e02, g.e12, g.e25, g.e26, g.e24, g.e03, g.e13, g.e35, g.e36, g.e34, g.e01, g.e05, g.e06, g.e04, g.e15, g.e16, g.e14, g.e56, g.e45, g.e46⟩)
def sum210DirectPN_c8 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot210PN sd ⟨g.e24, g.e23, g.e25, g.e02, g.e12, g.e26, g.e34, g.e45, g.e04, g.e14, g.e46, g.e35, g.e03, g.e13, g.e36, g.e05, g.e15, g.e56, g.e01, g.e06, g.e16⟩)) (evalSlot210PN sd ⟨g.e24, g.e12, g.e25, g.e02, g.e23, g.e26, g.e14, g.e45, g.e04, g.e34, g.e46, g.e15, g.e01, g.e13, g.e16, g.e05, g.e35, g.e56, g.e03, g.e06, g.e36⟩)) (evalSlot210PN sd ⟨g.e24, g.e12, g.e23, g.e02, g.e25, g.e26, g.e14, g.e34, g.e04, g.e45, g.e46, g.e13, g.e01, g.e15, g.e16, g.e03, g.e35, g.e36, g.e05, g.e06, g.e56⟩)) (evalSlot210PN sd ⟨g.e24, g.e12, g.e23, g.e02, g.e26, g.e25, g.e14, g.e34, g.e04, g.e46, g.e45, g.e13, g.e01, g.e16, g.e15, g.e03, g.e36, g.e35, g.e06, g.e05, g.e56⟩)) (evalSlot210PN sd ⟨g.e24, g.e02, g.e25, g.e12, g.e23, g.e26, g.e04, g.e45, g.e14, g.e34, g.e46, g.e05, g.e01, g.e03, g.e06, g.e15, g.e35, g.e56, g.e13, g.e16, g.e36⟩)) (evalSlot210PN sd ⟨g.e24, g.e02, g.e23, g.e12, g.e25, g.e26, g.e04, g.e34, g.e14, g.e45, g.e46, g.e03, g.e01, g.e05, g.e06, g.e13, g.e35, g.e36, g.e15, g.e16, g.e56⟩)) (evalSlot210PN sd ⟨g.e24, g.e02, g.e23, g.e12, g.e26, g.e25, g.e04, g.e34, g.e14, g.e46, g.e45, g.e03, g.e01, g.e06, g.e05, g.e13, g.e36, g.e35, g.e16, g.e15, g.e56⟩)) (evalSlot210PN sd ⟨g.e24, g.e02, g.e12, g.e23, g.e25, g.e26, g.e04, g.e14, g.e34, g.e45, g.e46, g.e01, g.e03, g.e05, g.e06, g.e13, g.e15, g.e16, g.e35, g.e36, g.e56⟩)) (evalSlot210PN sd ⟨g.e24, g.e02, g.e12, g.e23, g.e26, g.e25, g.e04, g.e14, g.e34, g.e46, g.e45, g.e01, g.e03, g.e06, g.e05, g.e13, g.e16, g.e15, g.e36, g.e35, g.e56⟩)) (evalSlot210PN sd ⟨g.e24, g.e02, g.e12, g.e25, g.e26, g.e23, g.e04, g.e14, g.e45, g.e46, g.e34, g.e01, g.e05, g.e06, g.e03, g.e15, g.e16, g.e13, g.e56, g.e35, g.e36⟩)) (evalSlot210PN sd ⟨g.e25, g.e23, g.e24, g.e02, g.e12, g.e26, g.e35, g.e45, g.e05, g.e15, g.e56, g.e34, g.e03, g.e13, g.e36, g.e04, g.e14, g.e46, g.e01, g.e06, g.e16⟩)) (evalSlot210PN sd ⟨g.e25, g.e12, g.e24, g.e02, g.e23, g.e26, g.e15, g.e45, g.e05, g.e35, g.e56, g.e14, g.e01, g.e13, g.e16, g.e04, g.e34, g.e46, g.e03, g.e06, g.e36⟩)) (evalSlot210PN sd ⟨g.e25, g.e12, g.e23, g.e02, g.e24, g.e26, g.e15, g.e35, g.e05, g.e45, g.e56, g.e13, g.e01, g.e14, g.e16, g.e03, g.e34, g.e36, g.e04, g.e06, g.e46⟩)) (evalSlot210PN sd ⟨g.e25, g.e12, g.e23, g.e02, g.e26, g.e24, g.e15, g.e35, g.e05, g.e56, g.e45, g.e13, g.e01, g.e16, g.e14, g.e03, g.e36, g.e34, g.e06, g.e04, g.e46⟩)) (evalSlot210PN sd ⟨g.e25, g.e02, g.e24, g.e12, g.e23, g.e26, g.e05, g.e45, g.e15, g.e35, g.e56, g.e04, g.e01, g.e03, g.e06, g.e14, g.e34, g.e46, g.e13, g.e16, g.e36⟩)
def sum210DirectPN_c9 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot210PN sd ⟨g.e25, g.e02, g.e23, g.e12, g.e24, g.e26, g.e05, g.e35, g.e15, g.e45, g.e56, g.e03, g.e01, g.e04, g.e06, g.e13, g.e34, g.e36, g.e14, g.e16, g.e46⟩)) (evalSlot210PN sd ⟨g.e25, g.e02, g.e23, g.e12, g.e26, g.e24, g.e05, g.e35, g.e15, g.e56, g.e45, g.e03, g.e01, g.e06, g.e04, g.e13, g.e36, g.e34, g.e16, g.e14, g.e46⟩)) (evalSlot210PN sd ⟨g.e25, g.e02, g.e12, g.e23, g.e24, g.e26, g.e05, g.e15, g.e35, g.e45, g.e56, g.e01, g.e03, g.e04, g.e06, g.e13, g.e14, g.e16, g.e34, g.e36, g.e46⟩)) (evalSlot210PN sd ⟨g.e25, g.e02, g.e12, g.e23, g.e26, g.e24, g.e05, g.e15, g.e35, g.e56, g.e45, g.e01, g.e03, g.e06, g.e04, g.e13, g.e16, g.e14, g.e36, g.e34, g.e46⟩)) (evalSlot210PN sd ⟨g.e25, g.e02, g.e12, g.e24, g.e26, g.e23, g.e05, g.e15, g.e45, g.e56, g.e35, g.e01, g.e04, g.e06, g.e03, g.e14, g.e16, g.e13, g.e46, g.e34, g.e36⟩)) (evalSlot210PN sd ⟨g.e26, g.e23, g.e24, g.e02, g.e12, g.e25, g.e36, g.e46, g.e06, g.e16, g.e56, g.e34, g.e03, g.e13, g.e35, g.e04, g.e14, g.e45, g.e01, g.e05, g.e15⟩)) (evalSlot210PN sd ⟨g.e26, g.e12, g.e24, g.e02, g.e23, g.e25, g.e16, g.e46, g.e06, g.e36, g.e56, g.e14, g.e01, g.e13, g.e15, g.e04, g.e34, g.e45, g.e03, g.e05, g.e35⟩)) (evalSlot210PN sd ⟨g.e26, g.e12, g.e23, g.e02, g.e24, g.e25, g.e16, g.e36, g.e06, g.e46, g.e56, g.e13, g.e01, g.e14, g.e15, g.e03, g.e34, g.e35, g.e04, g.e05, g.e45⟩)) (evalSlot210PN sd ⟨g.e26, g.e12, g.e23, g.e02, g.e25, g.e24, g.e16, g.e36, g.e06, g.e56, g.e46, g.e13, g.e01, g.e15, g.e14, g.e03, g.e35, g.e34, g.e05, g.e04, g.e45⟩)) (evalSlot210PN sd ⟨g.e26, g.e02, g.e24, g.e12, g.e23, g.e25, g.e06, g.e46, g.e16, g.e36, g.e56, g.e04, g.e01, g.e03, g.e05, g.e14, g.e34, g.e45, g.e13, g.e15, g.e35⟩)) (evalSlot210PN sd ⟨g.e26, g.e02, g.e23, g.e12, g.e24, g.e25, g.e06, g.e36, g.e16, g.e46, g.e56, g.e03, g.e01, g.e04, g.e05, g.e13, g.e34, g.e35, g.e14, g.e15, g.e45⟩)) (evalSlot210PN sd ⟨g.e26, g.e02, g.e23, g.e12, g.e25, g.e24, g.e06, g.e36, g.e16, g.e56, g.e46, g.e03, g.e01, g.e05, g.e04, g.e13, g.e35, g.e34, g.e15, g.e14, g.e45⟩)) (evalSlot210PN sd ⟨g.e26, g.e02, g.e12, g.e23, g.e24, g.e25, g.e06, g.e16, g.e36, g.e46, g.e56, g.e01, g.e03, g.e04, g.e05, g.e13, g.e14, g.e15, g.e34, g.e35, g.e45⟩)) (evalSlot210PN sd ⟨g.e26, g.e02, g.e12, g.e23, g.e25, g.e24, g.e06, g.e16, g.e36, g.e56, g.e46, g.e01, g.e03, g.e05, g.e04, g.e13, g.e15, g.e14, g.e35, g.e34, g.e45⟩)) (evalSlot210PN sd ⟨g.e26, g.e02, g.e12, g.e24, g.e25, g.e23, g.e06, g.e16, g.e46, g.e56, g.e36, g.e01, g.e04, g.e05, g.e03, g.e14, g.e15, g.e13, g.e45, g.e34, g.e35⟩)
def sum210DirectPN_c10 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot210PN sd ⟨g.e34, g.e23, g.e35, g.e03, g.e13, g.e36, g.e24, g.e45, g.e04, g.e14, g.e46, g.e25, g.e02, g.e12, g.e26, g.e05, g.e15, g.e56, g.e01, g.e06, g.e16⟩)) (evalSlot210PN sd ⟨g.e34, g.e13, g.e35, g.e03, g.e23, g.e36, g.e14, g.e45, g.e04, g.e24, g.e46, g.e15, g.e01, g.e12, g.e16, g.e05, g.e25, g.e56, g.e02, g.e06, g.e26⟩)) (evalSlot210PN sd ⟨g.e34, g.e13, g.e23, g.e03, g.e35, g.e36, g.e14, g.e24, g.e04, g.e45, g.e46, g.e12, g.e01, g.e15, g.e16, g.e02, g.e25, g.e26, g.e05, g.e06, g.e56⟩)) (evalSlot210PN sd ⟨g.e34, g.e13, g.e23, g.e03, g.e36, g.e35, g.e14, g.e24, g.e04, g.e46, g.e45, g.e12, g.e01, g.e16, g.e15, g.e02, g.e26, g.e25, g.e06, g.e05, g.e56⟩)) (evalSlot210PN sd ⟨g.e34, g.e03, g.e35, g.e13, g.e23, g.e36, g.e04, g.e45, g.e14, g.e24, g.e46, g.e05, g.e01, g.e02, g.e06, g.e15, g.e25, g.e56, g.e12, g.e16, g.e26⟩)) (evalSlot210PN sd ⟨g.e34, g.e03, g.e23, g.e13, g.e35, g.e36, g.e04, g.e24, g.e14, g.e45, g.e46, g.e02, g.e01, g.e05, g.e06, g.e12, g.e25, g.e26, g.e15, g.e16, g.e56⟩)) (evalSlot210PN sd ⟨g.e34, g.e03, g.e23, g.e13, g.e36, g.e35, g.e04, g.e24, g.e14, g.e46, g.e45, g.e02, g.e01, g.e06, g.e05, g.e12, g.e26, g.e25, g.e16, g.e15, g.e56⟩)) (evalSlot210PN sd ⟨g.e34, g.e03, g.e13, g.e23, g.e35, g.e36, g.e04, g.e14, g.e24, g.e45, g.e46, g.e01, g.e02, g.e05, g.e06, g.e12, g.e15, g.e16, g.e25, g.e26, g.e56⟩)) (evalSlot210PN sd ⟨g.e34, g.e03, g.e13, g.e23, g.e36, g.e35, g.e04, g.e14, g.e24, g.e46, g.e45, g.e01, g.e02, g.e06, g.e05, g.e12, g.e16, g.e15, g.e26, g.e25, g.e56⟩)) (evalSlot210PN sd ⟨g.e34, g.e03, g.e13, g.e35, g.e36, g.e23, g.e04, g.e14, g.e45, g.e46, g.e24, g.e01, g.e05, g.e06, g.e02, g.e15, g.e16, g.e12, g.e56, g.e25, g.e26⟩)) (evalSlot210PN sd ⟨g.e35, g.e23, g.e34, g.e03, g.e13, g.e36, g.e25, g.e45, g.e05, g.e15, g.e56, g.e24, g.e02, g.e12, g.e26, g.e04, g.e14, g.e46, g.e01, g.e06, g.e16⟩)) (evalSlot210PN sd ⟨g.e35, g.e13, g.e34, g.e03, g.e23, g.e36, g.e15, g.e45, g.e05, g.e25, g.e56, g.e14, g.e01, g.e12, g.e16, g.e04, g.e24, g.e46, g.e02, g.e06, g.e26⟩)) (evalSlot210PN sd ⟨g.e35, g.e13, g.e23, g.e03, g.e34, g.e36, g.e15, g.e25, g.e05, g.e45, g.e56, g.e12, g.e01, g.e14, g.e16, g.e02, g.e24, g.e26, g.e04, g.e06, g.e46⟩)) (evalSlot210PN sd ⟨g.e35, g.e13, g.e23, g.e03, g.e36, g.e34, g.e15, g.e25, g.e05, g.e56, g.e45, g.e12, g.e01, g.e16, g.e14, g.e02, g.e26, g.e24, g.e06, g.e04, g.e46⟩)) (evalSlot210PN sd ⟨g.e35, g.e03, g.e34, g.e13, g.e23, g.e36, g.e05, g.e45, g.e15, g.e25, g.e56, g.e04, g.e01, g.e02, g.e06, g.e14, g.e24, g.e46, g.e12, g.e16, g.e26⟩)
def sum210DirectPN_c11 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot210PN sd ⟨g.e35, g.e03, g.e23, g.e13, g.e34, g.e36, g.e05, g.e25, g.e15, g.e45, g.e56, g.e02, g.e01, g.e04, g.e06, g.e12, g.e24, g.e26, g.e14, g.e16, g.e46⟩)) (evalSlot210PN sd ⟨g.e35, g.e03, g.e23, g.e13, g.e36, g.e34, g.e05, g.e25, g.e15, g.e56, g.e45, g.e02, g.e01, g.e06, g.e04, g.e12, g.e26, g.e24, g.e16, g.e14, g.e46⟩)) (evalSlot210PN sd ⟨g.e35, g.e03, g.e13, g.e23, g.e34, g.e36, g.e05, g.e15, g.e25, g.e45, g.e56, g.e01, g.e02, g.e04, g.e06, g.e12, g.e14, g.e16, g.e24, g.e26, g.e46⟩)) (evalSlot210PN sd ⟨g.e35, g.e03, g.e13, g.e23, g.e36, g.e34, g.e05, g.e15, g.e25, g.e56, g.e45, g.e01, g.e02, g.e06, g.e04, g.e12, g.e16, g.e14, g.e26, g.e24, g.e46⟩)) (evalSlot210PN sd ⟨g.e35, g.e03, g.e13, g.e34, g.e36, g.e23, g.e05, g.e15, g.e45, g.e56, g.e25, g.e01, g.e04, g.e06, g.e02, g.e14, g.e16, g.e12, g.e46, g.e24, g.e26⟩)) (evalSlot210PN sd ⟨g.e36, g.e23, g.e34, g.e03, g.e13, g.e35, g.e26, g.e46, g.e06, g.e16, g.e56, g.e24, g.e02, g.e12, g.e25, g.e04, g.e14, g.e45, g.e01, g.e05, g.e15⟩)) (evalSlot210PN sd ⟨g.e36, g.e13, g.e34, g.e03, g.e23, g.e35, g.e16, g.e46, g.e06, g.e26, g.e56, g.e14, g.e01, g.e12, g.e15, g.e04, g.e24, g.e45, g.e02, g.e05, g.e25⟩)) (evalSlot210PN sd ⟨g.e36, g.e13, g.e23, g.e03, g.e34, g.e35, g.e16, g.e26, g.e06, g.e46, g.e56, g.e12, g.e01, g.e14, g.e15, g.e02, g.e24, g.e25, g.e04, g.e05, g.e45⟩)) (evalSlot210PN sd ⟨g.e36, g.e13, g.e23, g.e03, g.e35, g.e34, g.e16, g.e26, g.e06, g.e56, g.e46, g.e12, g.e01, g.e15, g.e14, g.e02, g.e25, g.e24, g.e05, g.e04, g.e45⟩)) (evalSlot210PN sd ⟨g.e36, g.e03, g.e34, g.e13, g.e23, g.e35, g.e06, g.e46, g.e16, g.e26, g.e56, g.e04, g.e01, g.e02, g.e05, g.e14, g.e24, g.e45, g.e12, g.e15, g.e25⟩)) (evalSlot210PN sd ⟨g.e36, g.e03, g.e23, g.e13, g.e34, g.e35, g.e06, g.e26, g.e16, g.e46, g.e56, g.e02, g.e01, g.e04, g.e05, g.e12, g.e24, g.e25, g.e14, g.e15, g.e45⟩)) (evalSlot210PN sd ⟨g.e36, g.e03, g.e23, g.e13, g.e35, g.e34, g.e06, g.e26, g.e16, g.e56, g.e46, g.e02, g.e01, g.e05, g.e04, g.e12, g.e25, g.e24, g.e15, g.e14, g.e45⟩)) (evalSlot210PN sd ⟨g.e36, g.e03, g.e13, g.e23, g.e34, g.e35, g.e06, g.e16, g.e26, g.e46, g.e56, g.e01, g.e02, g.e04, g.e05, g.e12, g.e14, g.e15, g.e24, g.e25, g.e45⟩)) (evalSlot210PN sd ⟨g.e36, g.e03, g.e13, g.e23, g.e35, g.e34, g.e06, g.e16, g.e26, g.e56, g.e46, g.e01, g.e02, g.e05, g.e04, g.e12, g.e15, g.e14, g.e25, g.e24, g.e45⟩)) (evalSlot210PN sd ⟨g.e36, g.e03, g.e13, g.e34, g.e35, g.e23, g.e06, g.e16, g.e46, g.e56, g.e26, g.e01, g.e04, g.e05, g.e02, g.e14, g.e15, g.e12, g.e45, g.e24, g.e25⟩)
def sum210DirectPN_c12 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot210PN sd ⟨g.e45, g.e24, g.e34, g.e04, g.e14, g.e46, g.e25, g.e35, g.e05, g.e15, g.e56, g.e23, g.e02, g.e12, g.e26, g.e03, g.e13, g.e36, g.e01, g.e06, g.e16⟩)) (evalSlot210PN sd ⟨g.e45, g.e14, g.e34, g.e04, g.e24, g.e46, g.e15, g.e35, g.e05, g.e25, g.e56, g.e13, g.e01, g.e12, g.e16, g.e03, g.e23, g.e36, g.e02, g.e06, g.e26⟩)) (evalSlot210PN sd ⟨g.e45, g.e14, g.e24, g.e04, g.e34, g.e46, g.e15, g.e25, g.e05, g.e35, g.e56, g.e12, g.e01, g.e13, g.e16, g.e02, g.e23, g.e26, g.e03, g.e06, g.e36⟩)) (evalSlot210PN sd ⟨g.e45, g.e14, g.e24, g.e04, g.e46, g.e34, g.e15, g.e25, g.e05, g.e56, g.e35, g.e12, g.e01, g.e16, g.e13, g.e02, g.e26, g.e23, g.e06, g.e03, g.e36⟩)) (evalSlot210PN sd ⟨g.e45, g.e04, g.e34, g.e14, g.e24, g.e46, g.e05, g.e35, g.e15, g.e25, g.e56, g.e03, g.e01, g.e02, g.e06, g.e13, g.e23, g.e36, g.e12, g.e16, g.e26⟩)) (evalSlot210PN sd ⟨g.e45, g.e04, g.e24, g.e14, g.e34, g.e46, g.e05, g.e25, g.e15, g.e35, g.e56, g.e02, g.e01, g.e03, g.e06, g.e12, g.e23, g.e26, g.e13, g.e16, g.e36⟩)) (evalSlot210PN sd ⟨g.e45, g.e04, g.e24, g.e14, g.e46, g.e34, g.e05, g.e25, g.e15, g.e56, g.e35, g.e02, g.e01, g.e06, g.e03, g.e12, g.e26, g.e23, g.e16, g.e13, g.e36⟩)) (evalSlot210PN sd ⟨g.e45, g.e04, g.e14, g.e24, g.e34, g.e46, g.e05, g.e15, g.e25, g.e35, g.e56, g.e01, g.e02, g.e03, g.e06, g.e12, g.e13, g.e16, g.e23, g.e26, g.e36⟩)) (evalSlot210PN sd ⟨g.e45, g.e04, g.e14, g.e24, g.e46, g.e34, g.e05, g.e15, g.e25, g.e56, g.e35, g.e01, g.e02, g.e06, g.e03, g.e12, g.e16, g.e13, g.e26, g.e23, g.e36⟩)) (evalSlot210PN sd ⟨g.e45, g.e04, g.e14, g.e34, g.e46, g.e24, g.e05, g.e15, g.e35, g.e56, g.e25, g.e01, g.e03, g.e06, g.e02, g.e13, g.e16, g.e12, g.e36, g.e23, g.e26⟩)) (evalSlot210PN sd ⟨g.e46, g.e24, g.e34, g.e04, g.e14, g.e45, g.e26, g.e36, g.e06, g.e16, g.e56, g.e23, g.e02, g.e12, g.e25, g.e03, g.e13, g.e35, g.e01, g.e05, g.e15⟩)) (evalSlot210PN sd ⟨g.e46, g.e14, g.e34, g.e04, g.e24, g.e45, g.e16, g.e36, g.e06, g.e26, g.e56, g.e13, g.e01, g.e12, g.e15, g.e03, g.e23, g.e35, g.e02, g.e05, g.e25⟩)) (evalSlot210PN sd ⟨g.e46, g.e14, g.e24, g.e04, g.e34, g.e45, g.e16, g.e26, g.e06, g.e36, g.e56, g.e12, g.e01, g.e13, g.e15, g.e02, g.e23, g.e25, g.e03, g.e05, g.e35⟩)) (evalSlot210PN sd ⟨g.e46, g.e14, g.e24, g.e04, g.e45, g.e34, g.e16, g.e26, g.e06, g.e56, g.e36, g.e12, g.e01, g.e15, g.e13, g.e02, g.e25, g.e23, g.e05, g.e03, g.e35⟩)) (evalSlot210PN sd ⟨g.e46, g.e04, g.e34, g.e14, g.e24, g.e45, g.e06, g.e36, g.e16, g.e26, g.e56, g.e03, g.e01, g.e02, g.e05, g.e13, g.e23, g.e35, g.e12, g.e15, g.e25⟩)
def sum210DirectPN_c13 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot210PN sd ⟨g.e46, g.e04, g.e24, g.e14, g.e34, g.e45, g.e06, g.e26, g.e16, g.e36, g.e56, g.e02, g.e01, g.e03, g.e05, g.e12, g.e23, g.e25, g.e13, g.e15, g.e35⟩)) (evalSlot210PN sd ⟨g.e46, g.e04, g.e24, g.e14, g.e45, g.e34, g.e06, g.e26, g.e16, g.e56, g.e36, g.e02, g.e01, g.e05, g.e03, g.e12, g.e25, g.e23, g.e15, g.e13, g.e35⟩)) (evalSlot210PN sd ⟨g.e46, g.e04, g.e14, g.e24, g.e34, g.e45, g.e06, g.e16, g.e26, g.e36, g.e56, g.e01, g.e02, g.e03, g.e05, g.e12, g.e13, g.e15, g.e23, g.e25, g.e35⟩)) (evalSlot210PN sd ⟨g.e46, g.e04, g.e14, g.e24, g.e45, g.e34, g.e06, g.e16, g.e26, g.e56, g.e36, g.e01, g.e02, g.e05, g.e03, g.e12, g.e15, g.e13, g.e25, g.e23, g.e35⟩)) (evalSlot210PN sd ⟨g.e46, g.e04, g.e14, g.e34, g.e45, g.e24, g.e06, g.e16, g.e36, g.e56, g.e26, g.e01, g.e03, g.e05, g.e02, g.e13, g.e15, g.e12, g.e35, g.e23, g.e25⟩)) (evalSlot210PN sd ⟨g.e56, g.e25, g.e35, g.e05, g.e15, g.e45, g.e26, g.e36, g.e06, g.e16, g.e46, g.e23, g.e02, g.e12, g.e24, g.e03, g.e13, g.e34, g.e01, g.e04, g.e14⟩)) (evalSlot210PN sd ⟨g.e56, g.e15, g.e35, g.e05, g.e25, g.e45, g.e16, g.e36, g.e06, g.e26, g.e46, g.e13, g.e01, g.e12, g.e14, g.e03, g.e23, g.e34, g.e02, g.e04, g.e24⟩)) (evalSlot210PN sd ⟨g.e56, g.e15, g.e25, g.e05, g.e35, g.e45, g.e16, g.e26, g.e06, g.e36, g.e46, g.e12, g.e01, g.e13, g.e14, g.e02, g.e23, g.e24, g.e03, g.e04, g.e34⟩)) (evalSlot210PN sd ⟨g.e56, g.e15, g.e25, g.e05, g.e45, g.e35, g.e16, g.e26, g.e06, g.e46, g.e36, g.e12, g.e01, g.e14, g.e13, g.e02, g.e24, g.e23, g.e04, g.e03, g.e34⟩)) (evalSlot210PN sd ⟨g.e56, g.e05, g.e35, g.e15, g.e25, g.e45, g.e06, g.e36, g.e16, g.e26, g.e46, g.e03, g.e01, g.e02, g.e04, g.e13, g.e23, g.e34, g.e12, g.e14, g.e24⟩)) (evalSlot210PN sd ⟨g.e56, g.e05, g.e25, g.e15, g.e35, g.e45, g.e06, g.e26, g.e16, g.e36, g.e46, g.e02, g.e01, g.e03, g.e04, g.e12, g.e23, g.e24, g.e13, g.e14, g.e34⟩)) (evalSlot210PN sd ⟨g.e56, g.e05, g.e25, g.e15, g.e45, g.e35, g.e06, g.e26, g.e16, g.e46, g.e36, g.e02, g.e01, g.e04, g.e03, g.e12, g.e24, g.e23, g.e14, g.e13, g.e34⟩)) (evalSlot210PN sd ⟨g.e56, g.e05, g.e15, g.e25, g.e35, g.e45, g.e06, g.e16, g.e26, g.e36, g.e46, g.e01, g.e02, g.e03, g.e04, g.e12, g.e13, g.e14, g.e23, g.e24, g.e34⟩)) (evalSlot210PN sd ⟨g.e56, g.e05, g.e15, g.e25, g.e45, g.e35, g.e06, g.e16, g.e26, g.e46, g.e36, g.e01, g.e02, g.e04, g.e03, g.e12, g.e14, g.e13, g.e24, g.e23, g.e34⟩)) (evalSlot210PN sd ⟨g.e56, g.e05, g.e15, g.e35, g.e45, g.e25, g.e06, g.e16, g.e36, g.e46, g.e26, g.e01, g.e03, g.e04, g.e02, g.e13, g.e14, g.e12, g.e34, g.e23, g.e24⟩)
def sum210DirectPN (sd : SliceData7) (g : Graph7) : PN := PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (sum210DirectPN_c0 sd g) (sum210DirectPN_c1 sd g)) (sum210DirectPN_c2 sd g)) (sum210DirectPN_c3 sd g)) (sum210DirectPN_c4 sd g)) (sum210DirectPN_c5 sd g)) (sum210DirectPN_c6 sd g)) (sum210DirectPN_c7 sd g)) (sum210DirectPN_c8 sd g)) (sum210DirectPN_c9 sd g)) (sum210DirectPN_c10 sd g)) (sum210DirectPN_c11 sd g)) (sum210DirectPN_c12 sd g)) (sum210DirectPN_c13 sd g)

def sum21DirectPN_c0 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot21PN sd ⟨g.e23, g.e24, g.e25, g.e26, g.e02, g.e12, g.e34, g.e35, g.e36, g.e03, g.e13, g.e45, g.e46, g.e04, g.e14, g.e56, g.e05, g.e15, g.e06, g.e16, g.e01⟩)) (evalSlot21PN sd ⟨g.e13, g.e14, g.e15, g.e16, g.e01, g.e12, g.e34, g.e35, g.e36, g.e03, g.e23, g.e45, g.e46, g.e04, g.e24, g.e56, g.e05, g.e25, g.e06, g.e26, g.e02⟩)) (evalSlot21PN sd ⟨g.e12, g.e14, g.e15, g.e16, g.e01, g.e13, g.e24, g.e25, g.e26, g.e02, g.e23, g.e45, g.e46, g.e04, g.e34, g.e56, g.e05, g.e35, g.e06, g.e36, g.e03⟩)) (evalSlot21PN sd ⟨g.e12, g.e13, g.e15, g.e16, g.e01, g.e14, g.e23, g.e25, g.e26, g.e02, g.e24, g.e35, g.e36, g.e03, g.e34, g.e56, g.e05, g.e45, g.e06, g.e46, g.e04⟩)) (evalSlot21PN sd ⟨g.e12, g.e13, g.e14, g.e16, g.e01, g.e15, g.e23, g.e24, g.e26, g.e02, g.e25, g.e34, g.e36, g.e03, g.e35, g.e46, g.e04, g.e45, g.e06, g.e56, g.e05⟩)) (evalSlot21PN sd ⟨g.e12, g.e13, g.e14, g.e15, g.e01, g.e16, g.e23, g.e24, g.e25, g.e02, g.e26, g.e34, g.e35, g.e03, g.e36, g.e45, g.e04, g.e46, g.e05, g.e56, g.e06⟩)) (evalSlot21PN sd ⟨g.e03, g.e04, g.e05, g.e06, g.e01, g.e02, g.e34, g.e35, g.e36, g.e13, g.e23, g.e45, g.e46, g.e14, g.e24, g.e56, g.e15, g.e25, g.e16, g.e26, g.e12⟩)) (evalSlot21PN sd ⟨g.e02, g.e04, g.e05, g.e06, g.e01, g.e03, g.e24, g.e25, g.e26, g.e12, g.e23, g.e45, g.e46, g.e14, g.e34, g.e56, g.e15, g.e35, g.e16, g.e36, g.e13⟩)) (evalSlot21PN sd ⟨g.e02, g.e03, g.e05, g.e06, g.e01, g.e04, g.e23, g.e25, g.e26, g.e12, g.e24, g.e35, g.e36, g.e13, g.e34, g.e56, g.e15, g.e45, g.e16, g.e46, g.e14⟩)) (evalSlot21PN sd ⟨g.e02, g.e03, g.e04, g.e06, g.e01, g.e05, g.e23, g.e24, g.e26, g.e12, g.e25, g.e34, g.e36, g.e13, g.e35, g.e46, g.e14, g.e45, g.e16, g.e56, g.e15⟩)) (evalSlot21PN sd ⟨g.e02, g.e03, g.e04, g.e05, g.e01, g.e06, g.e23, g.e24, g.e25, g.e12, g.e26, g.e34, g.e35, g.e13, g.e36, g.e45, g.e14, g.e46, g.e15, g.e56, g.e16⟩)) (evalSlot21PN sd ⟨g.e01, g.e04, g.e05, g.e06, g.e02, g.e03, g.e14, g.e15, g.e16, g.e12, g.e13, g.e45, g.e46, g.e24, g.e34, g.e56, g.e25, g.e35, g.e26, g.e36, g.e23⟩)) (evalSlot21PN sd ⟨g.e01, g.e03, g.e05, g.e06, g.e02, g.e04, g.e13, g.e15, g.e16, g.e12, g.e14, g.e35, g.e36, g.e23, g.e34, g.e56, g.e25, g.e45, g.e26, g.e46, g.e24⟩)) (evalSlot21PN sd ⟨g.e01, g.e03, g.e04, g.e06, g.e02, g.e05, g.e13, g.e14, g.e16, g.e12, g.e15, g.e34, g.e36, g.e23, g.e35, g.e46, g.e24, g.e45, g.e26, g.e56, g.e25⟩)) (evalSlot21PN sd ⟨g.e01, g.e03, g.e04, g.e05, g.e02, g.e06, g.e13, g.e14, g.e15, g.e12, g.e16, g.e34, g.e35, g.e23, g.e36, g.e45, g.e24, g.e46, g.e25, g.e56, g.e26⟩)
def sum21DirectPN_c1 (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot21PN sd ⟨g.e01, g.e02, g.e05, g.e06, g.e03, g.e04, g.e12, g.e15, g.e16, g.e13, g.e14, g.e25, g.e26, g.e23, g.e24, g.e56, g.e35, g.e45, g.e36, g.e46, g.e34⟩)) (evalSlot21PN sd ⟨g.e01, g.e02, g.e04, g.e06, g.e03, g.e05, g.e12, g.e14, g.e16, g.e13, g.e15, g.e24, g.e26, g.e23, g.e25, g.e46, g.e34, g.e45, g.e36, g.e56, g.e35⟩)) (evalSlot21PN sd ⟨g.e01, g.e02, g.e04, g.e05, g.e03, g.e06, g.e12, g.e14, g.e15, g.e13, g.e16, g.e24, g.e25, g.e23, g.e26, g.e45, g.e34, g.e46, g.e35, g.e56, g.e36⟩)) (evalSlot21PN sd ⟨g.e01, g.e02, g.e03, g.e06, g.e04, g.e05, g.e12, g.e13, g.e16, g.e14, g.e15, g.e23, g.e26, g.e24, g.e25, g.e36, g.e34, g.e35, g.e46, g.e56, g.e45⟩)) (evalSlot21PN sd ⟨g.e01, g.e02, g.e03, g.e05, g.e04, g.e06, g.e12, g.e13, g.e15, g.e14, g.e16, g.e23, g.e25, g.e24, g.e26, g.e35, g.e34, g.e36, g.e45, g.e56, g.e46⟩)) (evalSlot21PN sd ⟨g.e01, g.e02, g.e03, g.e04, g.e05, g.e06, g.e12, g.e13, g.e14, g.e15, g.e16, g.e23, g.e24, g.e25, g.e26, g.e34, g.e35, g.e36, g.e45, g.e46, g.e56⟩)
def sum21DirectPN (sd : SliceData7) (g : Graph7) : PN := PN.add (sum21DirectPN_c0 sd g) (sum21DirectPN_c1 sd g)

def evalSlack7PN (sd : SliceData7) (g : Graph7) : PN :=
  PN.add (PN.add (sum70DirectPN sd g) (sum105DirectPN sd g))
         (PN.add (sum210DirectPN sd g) (sum21DirectPN sd g))

def checkSlack7 (sd : SliceData7) (lo len : Nat) : Bool :=
  (List.range len).all fun i =>
    let s := evalSlack7PN sd (canonG7P (lo + i))
    Nat.blt s.neg s.pos

end Erdos128Flag7
