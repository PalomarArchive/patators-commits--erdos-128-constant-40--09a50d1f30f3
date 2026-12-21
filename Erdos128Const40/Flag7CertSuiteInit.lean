module

public import Erdos128Const40.Flag7CertEngineInit

@[expose] public section

namespace Erdos128Flag7

/-! ### Top-Level Pure-`Init` Boolean Verification Suite (`checkSliceAll`) -/

def checkAllWR3 (sd : SliceData7) : Bool :=
  (List.range 3).all fun b => checkWR3RawB sd b && checkWR3SymB sd b

def checkAllWR5 (sd : SliceData7) : Bool :=
  (List.range 14).all fun b => checkWR5RawB sd b && checkWR5SymB sd b

def checkAllTab105 (sd : SliceData7) : Bool :=
  (List.range 3).all fun b => checkTab105B sd b

def checkAllTab21 (sd : SliceData7) : Bool :=
  (List.range 14).all fun b => checkTab21B sd b

def checkAllSlack7 (sd : SliceData7) : Bool :=
  checkSlack7 sd 0 36 && checkSlack7 sd 36 36 && checkSlack7 sd 72 35

def checkSliceAll (sd : SliceData7) : Bool :=
  checkWR1 sd && checkAllWR3 sd && checkAllWR5 sd &&
  checkCutsMeta sd && checkAllEd3 sd && checkAllNe3 sd &&
  checkAllTab105 sd && checkTab210 sd && checkAllTab21 sd &&
  checkAllSlack7 sd

end Erdos128Flag7
