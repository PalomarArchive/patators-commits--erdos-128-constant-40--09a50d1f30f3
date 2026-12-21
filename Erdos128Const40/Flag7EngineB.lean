module

public import Erdos128Const40.Flag7CertSuiteInit
public import Erdos128Const40.Flag7EngineA
public import Erdos128Const40.Flag7EngineEdNe

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

namespace Erdos128Flag7

open Erdos128

noncomputable section

/-! ### Unrolled Direct Coset Sums = `Fin` Coset Sums -/

private def chunk15PN (f : Nat → PN) (o : Nat) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add
    PN.zero (f (o + 0))) (f (o + 1))) (f (o + 2))) (f (o + 3))) (f (o + 4))) (f (o + 5))) (f (o + 6))) (f (o + 7)))
    (f (o + 8))) (f (o + 9))) (f (o + 10))) (f (o + 11))) (f (o + 12))) (f (o + 13))) (f (o + 14))

private def chunk10PN (f : Nat → PN) (o : Nat) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add
    PN.zero (f (o + 0))) (f (o + 1))) (f (o + 2))) (f (o + 3))) (f (o + 4))) (f (o + 5))) (f (o + 6))) (f (o + 7)))
    (f (o + 8))) (f (o + 9))

private def chunk6PN (f : Nat → PN) (o : Nat) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add
    PN.zero (f (o + 0))) (f (o + 1))) (f (o + 2))) (f (o + 3))) (f (o + 4))) (f (o + 5))

private lemma chunk15PN_val (f : Nat → PN) (o : Nat) :
    (chunk15PN f o).val = (((List.range 15).map (o + ·)).map fun k => (f k).val).sum := by
  have hr : List.range 15 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide
  rw [hr]; dsimp only [chunk15PN, List.map]
  simp only [PN.add_val, PN.zero_val, List.sum_cons, List.sum_nil]; ring

private lemma chunk10PN_val (f : Nat → PN) (o : Nat) :
    (chunk10PN f o).val = (((List.range 10).map (o + ·)).map fun k => (f k).val).sum := by
  have hr : List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  rw [hr]; dsimp only [chunk10PN, List.map]
  simp only [PN.add_val, PN.zero_val, List.sum_cons, List.sum_nil]; ring

private lemma chunk6PN_val (f : Nat → PN) (o : Nat) :
    (chunk6PN f o).val = (((List.range 6).map (o + ·)).map fun k => (f k).val).sum := by
  have hr : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
  rw [hr]; dsimp only [chunk6PN, List.map]
  simp only [PN.add_val, PN.zero_val, List.sum_cons, List.sum_nil]; ring

lemma sum70DirectPN_val (sd : SliceData7) (g : Graph7) :
    (sum70DirectPN sd g).val = ∑ k : Fin 70, (evalSlot70PN sd (permGraph7 (perm70 k) g)).val := by
  let f : Nat → PN := fun k => evalSlot70PN sd (permGraph7P (perm70P k) g)
  have hc0 : sum70DirectPN_c0 sd g = chunk15PN f 0 := rfl
  have hc1 : sum70DirectPN_c1 sd g = chunk15PN f 15 := rfl
  have hc2 : sum70DirectPN_c2 sd g = chunk15PN f 30 := rfl
  have hc3 : sum70DirectPN_c3 sd g = chunk15PN f 45 := rfl
  have hc4 : sum70DirectPN_c4 sd g = chunk10PN f 60 := rfl
  dsimp only [sum70DirectPN]
  rw [hc0, hc1, hc2, hc3, hc4]
  simp only [PN.add_val, chunk15PN_val, chunk10PN_val, ← List.sum_append, ← List.map_append]
  have hr : (List.range 15).map (0 + ·) ++ (List.range 15).map (15 + ·) ++
      (List.range 15).map (30 + ·) ++ (List.range 15).map (45 + ·) ++
      (List.range 10).map (60 + ·) = List.range 70 := by decide
  rw [hr, sum_range_eq_fin_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [f, perm70]; rw [permGraph7_toEquiv]

lemma sum105DirectPN_val (sd : SliceData7) (g : Graph7) :
    (sum105DirectPN sd g).val = ∑ k : Fin 105, (evalSlot105PN sd (permGraph7 (perm105 k) g)).val := by
  let f : Nat → PN := fun k => evalSlot105PN sd (permGraph7P (perm105P k) g)
  have hc0 : sum105DirectPN_c0 sd g = chunk15PN f 0 := rfl
  have hc1 : sum105DirectPN_c1 sd g = chunk15PN f 15 := rfl
  have hc2 : sum105DirectPN_c2 sd g = chunk15PN f 30 := rfl
  have hc3 : sum105DirectPN_c3 sd g = chunk15PN f 45 := rfl
  have hc4 : sum105DirectPN_c4 sd g = chunk15PN f 60 := rfl
  have hc5 : sum105DirectPN_c5 sd g = chunk15PN f 75 := rfl
  have hc6 : sum105DirectPN_c6 sd g = chunk15PN f 90 := rfl
  dsimp only [sum105DirectPN]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
  simp only [PN.add_val, chunk15PN_val, ← List.sum_append, ← List.map_append]
  have hr : (List.range 15).map (0 + ·) ++ (List.range 15).map (15 + ·) ++
      (List.range 15).map (30 + ·) ++ (List.range 15).map (45 + ·) ++
      (List.range 15).map (60 + ·) ++ (List.range 15).map (75 + ·) ++
      (List.range 15).map (90 + ·) = List.range 105 := by decide
  rw [hr, sum_range_eq_fin_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [f, perm105]; rw [permGraph7_toEquiv]

lemma sum210DirectPN_val (sd : SliceData7) (g : Graph7) :
    (sum210DirectPN sd g).val = ∑ k : Fin 210, (evalSlot210PN sd (permGraph7 (perm210 k) g)).val := by
  let f : Nat → PN := fun k => evalSlot210PN sd (permGraph7P (perm210P k) g)
  have hc0 : sum210DirectPN_c0 sd g = chunk15PN f 0 := rfl
  have hc1 : sum210DirectPN_c1 sd g = chunk15PN f 15 := rfl
  have hc2 : sum210DirectPN_c2 sd g = chunk15PN f 30 := rfl
  have hc3 : sum210DirectPN_c3 sd g = chunk15PN f 45 := rfl
  have hc4 : sum210DirectPN_c4 sd g = chunk15PN f 60 := rfl
  have hc5 : sum210DirectPN_c5 sd g = chunk15PN f 75 := rfl
  have hc6 : sum210DirectPN_c6 sd g = chunk15PN f 90 := rfl
  have hc7 : sum210DirectPN_c7 sd g = chunk15PN f 105 := rfl
  have hc8 : sum210DirectPN_c8 sd g = chunk15PN f 120 := rfl
  have hc9 : sum210DirectPN_c9 sd g = chunk15PN f 135 := rfl
  have hc10 : sum210DirectPN_c10 sd g = chunk15PN f 150 := rfl
  have hc11 : sum210DirectPN_c11 sd g = chunk15PN f 165 := rfl
  have hc12 : sum210DirectPN_c12 sd g = chunk15PN f 180 := rfl
  have hc13 : sum210DirectPN_c13 sd g = chunk15PN f 195 := rfl
  dsimp only [sum210DirectPN]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]
  simp only [PN.add_val, chunk15PN_val, ← List.sum_append, ← List.map_append]
  have hr : (List.range 15).map (0 + ·) ++ (List.range 15).map (15 + ·) ++
      (List.range 15).map (30 + ·) ++ (List.range 15).map (45 + ·) ++
      (List.range 15).map (60 + ·) ++ (List.range 15).map (75 + ·) ++
      (List.range 15).map (90 + ·) ++ (List.range 15).map (105 + ·) ++
      (List.range 15).map (120 + ·) ++ (List.range 15).map (135 + ·) ++
      (List.range 15).map (150 + ·) ++ (List.range 15).map (165 + ·) ++
      (List.range 15).map (180 + ·) ++ (List.range 15).map (195 + ·) = List.range 210 := by decide
  rw [hr, sum_range_eq_fin_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [f, perm210]; rw [permGraph7_toEquiv]

lemma sum21DirectPN_val (sd : SliceData7) (g : Graph7) :
    (sum21DirectPN sd g).val = ∑ k : Fin 21, (evalSlot21PN sd (permGraph7 (perm21 k) g)).val := by
  let f : Nat → PN := fun k => evalSlot21PN sd (permGraph7P (perm21P k) g)
  have hc0 : sum21DirectPN_c0 sd g = chunk15PN f 0 := rfl
  have hc1 : sum21DirectPN_c1 sd g = chunk6PN f 15 := rfl
  dsimp only [sum21DirectPN]
  rw [hc0, hc1]
  simp only [PN.add_val, chunk15PN_val, chunk6PN_val, ← List.sum_append, ← List.map_append]
  have hr : (List.range 15).map (0 + ·) ++ (List.range 6).map (15 + ·) = List.range 21 := by decide
  rw [hr, sum_range_eq_fin_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [f, perm21]; rw [permGraph7_toEquiv]

/-! ### `symAt` Symmetry & List/Finset Sum Exchange Helpers -/

private lemma ble_iff_le_72 (i j : Nat) (hi : i < 72) (hj : j < 72) :
    Nat.ble i j = true ↔ i ≤ j := by
  have h : ∀ (a b : Fin 72), Nat.ble a.1 b.1 = decide (a.1 ≤ b.1) := by decide
  rw [h ⟨i, hi⟩ ⟨j, hj⟩, decide_eq_true_eq]

private lemma symAt_eq_of_le (f : Nat → Nat → PN) {i j : Nat}
    (hi : i < 72) (hj : j < 72) (hij : i ≤ j) :
    symAt f i j = f i j := by
  dsimp only [symAt]; rw [(ble_iff_le_72 i j hi hj).mpr hij]; rfl

private lemma symAt_eq_of_gt (f : Nat → Nat → PN) {i j : Nat}
    (hi : i < 72) (hj : j < 72) (hji : j < i) :
    symAt f i j = f j i := by
  dsimp only [symAt]
  have hnot : ¬ Nat.ble i j = true := fun h => Nat.not_le_of_gt hji ((ble_iff_le_72 i j hi hj).mp h)
  rw [Bool.eq_false_iff.mpr hnot]; rfl

private lemma symAt_val_eq_sym_72 (f : Nat → Nat → PN) (g : Nat → Nat → ℤ)
    (hg_sym : ∀ i j, i < 72 → j < 72 → g i j = g j i)
    (N : Nat) (hN : N ≤ 72)
    (hchk : ∀ i < N, ∀ j ≤ i, (f j i).val = g j i)
    {i j : Nat} (hi : i < N) (hj : j < N) :
    (symAt f i j).val = g i j := by
  have hi72 : i < 72 := by omega
  have hj72 : j < 72 := by omega
  by_cases hij : i ≤ j
  · rw [symAt_eq_of_le f hi72 hj72 hij]; exact hchk j hj i hij
  · have hji : j < i := by omega
    rw [symAt_eq_of_gt f hi72 hj72 hji, hchk i hi j (Nat.le_of_lt hji), hg_sym j i hj72 hi72]

private lemma symAt_val_eq_fin {N : Nat} (hN : N ≤ 72)
    (f : Nat → Nat → PN) (g : Fin N → Fin N → ℤ)
    (hg_sym : ∀ i j : Fin N, g i j = g j i)
    (hchk : ∀ i : Fin N, ∀ j : Fin N, j.1 ≤ i.1 → (f j.1 i.1).val = g j i)
    (i j : Fin N) :
    (symAt f i.1 j.1).val = g i j := by
  have hi72 : i.1 < 72 := by omega
  have hj72 : j.1 < 72 := by omega
  by_cases hij : i.1 ≤ j.1
  · rw [symAt_eq_of_le f hi72 hj72 hij]; exact hchk j i hij
  · have hji : j.1 < i.1 := by omega
    rw [symAt_eq_of_gt f hi72 hj72 hji, hchk i j (Nat.le_of_lt hji), hg_sym j i]

private lemma list_sum_comm {α β : Type*} (la : List α) (lb : List β) (F : α → β → ℤ) :
    (la.map fun a => (lb.map fun b => F a b).sum).sum =
      (lb.map fun b => (la.map fun a => F a b).sum).sum := by
  induction la with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction lb with
    | nil => simp
    | cons b bs ihb => simp only [List.map_cons, List.sum_cons]; linarith

private lemma list_sum_filter {α : Type*} (l : List α) (p : α → Bool) (F : α → ℤ) :
    ((l.filter p).map F).sum = (l.map fun x => if p x = true then F x else 0).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [List.filter, hp, ih]

private lemma list_sum_finset_comm {α ι : Type*} [Fintype ι] (l : List α) (F : α → ι → ℤ) :
    (l.map fun x => ∑ k : ι, F x k).sum = ∑ k : ι, (l.map fun x => F x k).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]

private lemma list_foldl_add_aux (l : List Nat) (acc : Nat) :
    l.foldl (· + ·) acc = acc + l.sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => dsimp only [List.foldl, List.sum_cons]; rw [ih]; omega

private lemma list_foldl_add_zero_cast (l : List Nat) :
    ((l.foldl (· + ·) 0 : Nat) : ℤ) = (l.map fun x : Nat => (x : ℤ)).sum := by
  rw [list_foldl_add_aux, zero_add]
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-! ### PSD Matrix Extraction & `sym7` Linearity -/

def wR1Mat (sd : SliceData7) (i j : Fin 12) : ℤ := (symAt sd.wR1 i.1 j.1).val
def wR3RawMat (sd : SliceData7) (b : Fin 3) (i j : Fin 72) : ℤ := (symAt (sd.wR3Raw b.1) i.1 j.1).val
def wR5RawMat (sd : SliceData7) (b : Fin 14) (i j : Fin 32) : ℤ := (symAt (sd.wR5Raw b.1) i.1 j.1).val

lemma wR1Mat_symm (sd : SliceData7) (i j : Fin 12) : wR1Mat sd i j = wR1Mat sd j i := by
  dsimp only [wR1Mat]
  exact congrArg PN.val (symAt_comm_72 _ (by omega) (by omega))
  where
    symAt_comm_72 (f : Nat → Nat → PN) {a b : Nat} (ha : a < 72) (hb : b < 72) :
        symAt f a b = symAt f b a := by
      by_cases hab : a < b
      · rw [symAt_eq_of_le f ha hb (Nat.le_of_lt hab), symAt_eq_of_gt f hb ha hab]
      · by_cases hba : b < a
        · rw [symAt_eq_of_gt f ha hb hba, symAt_eq_of_le f hb ha (Nat.le_of_lt hba)]
        · have heq : a = b := by omega
          subst heq; rfl

lemma wR1Mat_eq_matFromSq (sd : SliceData7) (hw : checkWR1 sd = true) :
    wR1Mat sd = matFromSq (sd.sqR1.map fun v (k : Fin 12) => (v k.1).val) := by
  funext i j
  refine symAt_val_eq_fin (by decide) sd.wR1 _ (matFromSq_symm _) (fun a c hca => ?_) i j
  have h1 := List.all_eq_true.mp hw a.1 (List.mem_range.mpr a.2)
  have h2 := List.all_eq_true.mp h1 c.1 (List.mem_range.mpr (Nat.lt_succ_of_le hca))
  rw [PN.val_eq_of_eqb h2, matFromSqPN_val]

lemma wR3RawMat_eq_matFromSq (sd : SliceData7) (b : Fin 3) (hw : checkWR3RawB sd b.1 = true) :
    wR3RawMat sd b = matFromSq ((sd.sqR3 b.1).map fun v (k : Fin 72) => (v k.1).val) := by
  funext i j
  refine symAt_val_eq_fin (by decide) (sd.wR3Raw b.1) _ (matFromSq_symm _) (fun a c hca => ?_) i j
  have h1 := List.all_eq_true.mp hw a.1 (List.mem_range.mpr a.2)
  have h2 := List.all_eq_true.mp h1 c.1 (List.mem_range.mpr (Nat.lt_succ_of_le hca))
  rw [PN.val_eq_of_eqb h2, matFromSqPN_val]

lemma wR5RawMat_eq_matFromSq (sd : SliceData7) (b : Fin 14) (hw : checkWR5RawB sd b.1 = true) :
    wR5RawMat sd b = matFromSq ((sd.sqR5 b.1).map fun v (k : Fin 32) => (v k.1).val) := by
  funext i j
  refine symAt_val_eq_fin (by decide) (sd.wR5Raw b.1) _ (matFromSq_symm _) (fun a c hca => ?_) i j
  have h1 := List.all_eq_true.mp hw a.1 (List.mem_range.mpr a.2)
  have h2 := List.all_eq_true.mp h1 c.1 (List.mem_range.mpr (Nat.lt_succ_of_le hca))
  rw [PN.val_eq_of_eqb h2, matFromSqPN_val]

/-! ### Exact Folded-Slot Reductions for `70`, `105`, and `21` Cosets -/

lemma sum70DirectPN_eq_sym7 (sd : SliceData7) (g : Graph7) :
    (sum70DirectPN sd g).val = - sym7 (rawR1 (wR1Mat sd)) g := by
  rw [sum70DirectPN_val, sym7_rawR1_eq (wR1Mat sd) (wR1Mat_symm sd) g, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [evalSlot70PN, rawR1, wR1Mat, fR1]
  rw [PN.negate_val, PN.mulNat_val]; rfl

private lemma autR3_map_eq (b : Fin 3) (G : Nat → Nat → ℤ) (i j : Fin 72) :
    (((autR3IdxList b.1).map perm3P).map fun q =>
      G (permR3PairP q i.1) (permR3PairP q j.1)) =
    ((autR3List b).map fun π => G (permR3Pair π i).1 (permR3Pair π j).1) := by
  conv_lhs => rw [List.map_map, ← List.attach_map_subtype_val (autR3IdxList b.1), List.map_map]
  dsimp only [autR3List]; rw [List.map_map]
  refine List.map_congr_left fun ⟨qi, _⟩ _ => ?_
  dsimp only [Function.comp]
  rw [permR3Pair_perm3, permR3Pair_perm3]

private lemma wR3Sym_val_eq (sd : SliceData7) (b : Fin 3) (hsym : checkWR3SymB sd b.1 = true)
    (i j : Fin 72) (hji : j.1 ≤ i.1) :
    (sd.wR3Sym b.1 j.1 i.1).val = symAutR3 b (wR3RawMat sd b) j i := by
  have h1 := List.all_eq_true.mp hsym i.1 (List.mem_range.mpr i.2)
  have h2 := List.all_eq_true.mp h1 j.1 (List.mem_range.mpr (Nat.lt_succ_of_le hji))
  rw [PN.val_eq_of_eqb h2, pnSumList_val, List.map_map, Function.comp_def]
  dsimp only [symAutR3, wR3RawMat]
  rw [autR3_map_eq b (fun a c => (symAt (sd.wR3Raw b.1) a c).val) j i]

lemma sum105DirectPN_eq_sym7 (sd : SliceData7)
    (hwr3 : checkAllWR3 sd = true)
    (hcmeta : checkCutsMeta sd = true)
    (htab : checkAllTab105 sd = true)
    (g : Graph7) (htf : isTF7 g = true) :
    (sum105DirectPN sd g).val =
      ((sd.s3Cuts.map fun c => (c.wt : ℤ) * sym7 (rawS3Cut c) g).sum) -
      ∑ b : Fin 3, sym7 (rawR3 b (wR3RawMat sd b)) g := by
  have hcb_lt : ∀ c ∈ sd.s3Cuts, c.b < 3 := fun c hc => by
    dsimp only [checkCutsMeta] at hcmeta
    simp only [Bool.and_eq_true] at hcmeta
    have h := List.all_eq_true.mp hcmeta.1.1 c hc
    simp only [Bool.and_eq_true] at h
    exact lt_of_blt h.1.1.1
  have hwraw_sym : ∀ (b : Fin 3) (x y : Fin 72), wR3RawMat sd b x y = wR3RawMat sd b y x := fun b x y => by
    have hb_all := List.all_eq_true.mp hwr3 b.1 (List.mem_range.mpr b.2)
    simp only [Bool.and_eq_true] at hb_all
    rw [wR3RawMat_eq_matFromSq sd b hb_all.1]; exact matFromSq_symm _ _ _
  rw [sum105DirectPN_val]
  have hslot : ∀ k : Fin 105,
      let gk := permGraph7 (perm105 k) g
      (evalSlot105PN sd gk).val =
        ((sd.s3Cuts.map fun c =>
          if h : c.b < 3 then
            (c.wt : ℤ) * (4 * (if (⟨c.b, h⟩ : Fin 3) = canonR3Type (root3Of gk) then
              let g0 := permGraph7 (liftPerm3 (canonR3Perm (root3Of gk))) gk
              let i0 := fR3Pair g0.e03 g0.e13 g0.e23 g0.e04 g0.e14 g0.e24 g0.e34
              let j0 := fR3Pair g0.e05 g0.e15 g0.e25 g0.e06 g0.e16 g0.e26 g0.e56
              ((autR3List ⟨c.b, h⟩).map fun π =>
                (valS3CutPN c (permR3Pair π i0).1 (permR3Pair π j0).1).val +
                (valS3CutPN c (permR3Pair π j0).1 (permR3Pair π i0).1).val).sum
            else 0))
          else 0).sum) -
        ∑ b : Fin 3, 8 * (if b = canonR3Type (root3Of gk) then
          let g0 := permGraph7 (liftPerm3 (canonR3Perm (root3Of gk))) gk
          symAutR3 b (wR3RawMat sd b)
            (fR3Pair g0.e03 g0.e13 g0.e23 g0.e04 g0.e14 g0.e24 g0.e34)
            (fR3Pair g0.e05 g0.e15 g0.e25 g0.e06 g0.e16 g0.e26 g0.e56)
        else 0) := by
    intro k
    dsimp only
    set gk := permGraph7 (perm105 k) g
    have htf_k : isTF7 gk = true := isTF7_permGraph7 (perm105 k) g htf
    have hr3 : isTFR3 (root3Of gk) = true := isTFR3_of_isTF7 gk htf_k
    have hok := List.all_eq_true.mp t_r3_canon (packR3N (root3Of gk)) (List.mem_range.mpr (mask3N_lt' _ _ _))
    rw [mkR3_packR3N] at hok
    simp only [hr3, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok
    have hb_lt : (canonR3InfoP (packR3N (root3Of gk))).1 < 3 := lt_of_blt hok.1.1
    have hq_lt : (canonR3InfoP (packR3N (root3Of gk))).2 < 6 := lt_of_blt hok.1.2
    have hb0_raw : (canonR3Type (root3Of gk)).1 = (canonR3InfoP (packR3N (root3Of gk))).1 := by
      dsimp only [canonR3Type]; simp [hb_lt]
    have hperm_eq : canonR3Perm (root3Of gk) = perm3 ⟨(canonR3InfoP (packR3N (root3Of gk))).2, hq_lt⟩ := by
      dsimp only [canonR3Perm]; simp [hq_lt]
    set g0 := permGraph7 (liftPerm3 (canonR3Perm (root3Of gk))) gk
    have hi0_raw : fR3PairN (adj7N gk (perm3P (canonR3InfoP (packR3N (root3Of gk))).2).q0 3)
        (adj7N gk (perm3P (canonR3InfoP (packR3N (root3Of gk))).2).q1 3)
        (adj7N gk (perm3P (canonR3InfoP (packR3N (root3Of gk))).2).q2 3)
        (adj7N gk (perm3P (canonR3InfoP (packR3N (root3Of gk))).2).q0 4)
        (adj7N gk (perm3P (canonR3InfoP (packR3N (root3Of gk))).2).q1 4)
        (adj7N gk (perm3P (canonR3InfoP (packR3N (root3Of gk))).2).q2 4) gk.e34 =
        (fR3Pair g0.e03 g0.e13 g0.e23 g0.e04 g0.e14 g0.e24 g0.e34).1 := by
      dsimp only [fR3Pair, g0]; rw [hperm_eq]; rfl
    have hj0_raw : fR3PairN (adj7N gk (perm3P (canonR3InfoP (packR3N (root3Of gk))).2).q0 5)
        (adj7N gk (perm3P (canonR3InfoP (packR3N (root3Of gk))).2).q1 5)
        (adj7N gk (perm3P (canonR3InfoP (packR3N (root3Of gk))).2).q2 5)
        (adj7N gk (perm3P (canonR3InfoP (packR3N (root3Of gk))).2).q0 6)
        (adj7N gk (perm3P (canonR3InfoP (packR3N (root3Of gk))).2).q1 6)
        (adj7N gk (perm3P (canonR3InfoP (packR3N (root3Of gk))).2).q2 6) gk.e56 =
        (fR3Pair g0.e05 g0.e15 g0.e25 g0.e06 g0.e16 g0.e26 g0.e56).1 := by
      dsimp only [fR3Pair, g0]; rw [hperm_eq]; rfl
    dsimp only [evalSlot105PN]
    rw [← hb0_raw, hi0_raw, hj0_raw]
    generalize canonR3Type (root3Of gk) = b0
    generalize fR3Pair g0.e03 g0.e13 g0.e23 g0.e04 g0.e14 g0.e24 g0.e34 = i0
    generalize fR3Pair g0.e05 g0.e15 g0.e25 g0.e06 g0.e16 g0.e26 g0.e56 = j0
    clear htf_k hr3 hok hb_lt hq_lt hb0_raw hperm_eq hi0_raw hj0_raw g0 gk
    let target : Fin 72 → Fin 72 → ℤ := fun x y =>
      (((sd.s3Cuts.filter fun c => Nat.beq c.b b0.1).map fun c =>
        (4 * (c.wt : ℤ)) * ((autR3List b0).map fun π =>
          (valS3CutPN c (permR3Pair π x).1 (permR3Pair π y).1).val +
          (valS3CutPN c (permR3Pair π y).1 (permR3Pair π x).1).val).sum).sum) -
      8 * symAutR3 b0 (wR3RawMat sd b0) x y
    have htarget_sym : ∀ x y : Fin 72, target x y = target y x := fun x y => by
      dsimp only [target]
      rw [symAutR3_symm b0 (wR3RawMat sd b0) (hwraw_sym b0) x y]
      congr 2; refine List.map_congr_left fun c _ => ?_
      congr 1; congr 1; exact List.map_congr_left fun _ _ => add_comm _ _
    have htab_b := List.all_eq_true.mp htab b0.1 (List.mem_range.mpr b0.2)
    have hwr3_b := List.all_eq_true.mp hwr3 b0.1 (List.mem_range.mpr b0.2)
    simp only [Bool.and_eq_true] at hwr3_b
    have hchk : ∀ a : Fin 72, ∀ d : Fin 72, d.1 ≤ a.1 → (sd.tab105 b0.1 d.1 a.1).val = target d a := by
      intro a d hda
      have h1 := List.all_eq_true.mp htab_b a.1 (List.mem_range.mpr a.2)
      have h2 := List.all_eq_true.mp h1 d.1 (List.mem_range.mpr (Nat.lt_succ_of_le hda))
      rw [PN.val_eq_of_eqb h2, PN.sub_val, PN.mulNat_val, wR3Sym_val_eq sd b0 hwr3_b.2 a d hda]
      push_cast; congr 1
      rw [pnSumList_val, List.map_map, Function.comp_def]
      have hstep : (((autR3IdxList b0.1).map perm3P).map fun q =>
          (pnSumList ((sd.s3Cuts.filter fun c => Nat.beq c.b b0.1).map fun c =>
            ((valS3CutPN c (permR3PairP q d.1) (permR3PairP q a.1)).add
             (valS3CutPN c (permR3PairP q a.1) (permR3PairP q d.1))).mulNat (4 * c.wt))).val).sum =
        (((autR3IdxList b0.1).map perm3P).map fun q =>
          ((sd.s3Cuts.filter fun c => Nat.beq c.b b0.1).map fun c =>
            (4 * (c.wt : ℤ)) * ((valS3CutPN c (permR3PairP q d.1) (permR3PairP q a.1)).val +
                               (valS3CutPN c (permR3PairP q a.1) (permR3PairP q d.1)).val)).sum).sum := by
        congr 1; refine List.map_congr_left fun q _ => ?_
        rw [pnSumList_val, List.map_map]; congr 1
        refine List.map_congr_left fun c _ => ?_
        dsimp only [Function.comp]; rw [PN.mulNat_val, PN.add_val]; push_cast; ring
      rw [hstep, list_sum_comm]
      congr 1; refine List.map_congr_left fun c _ => ?_
      have hpull : (((autR3IdxList b0.1).map perm3P).map fun q =>
          (4 * (c.wt : ℤ)) * ((valS3CutPN c (permR3PairP q d.1) (permR3PairP q a.1)).val +
                             (valS3CutPN c (permR3PairP q a.1) (permR3PairP q d.1)).val)).sum =
        (4 * (c.wt : ℤ)) * (((autR3IdxList b0.1).map perm3P).map fun q =>
          (valS3CutPN c (permR3PairP q d.1) (permR3PairP q a.1)).val +
          (valS3CutPN c (permR3PairP q a.1) (permR3PairP q d.1)).val).sum := by
        induction ((autR3IdxList b0.1).map perm3P) with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [hpull, autR3_map_eq b0 (fun u v => (valS3CutPN c u v).val + (valS3CutPN c v u).val) d a]
    rw [symAt_val_eq_fin (by decide) (sd.tab105 b0.1) target htarget_sym hchk i0 j0]
    dsimp only [target]
    congr 1
    · rw [list_sum_filter]
      congr 1; refine List.map_congr_left fun c hc => ?_
      have hcb := hcb_lt c hc
      simp only [hcb, ↓reduceDIte, Nat.beq_eq]
      by_cases hbeq : c.b = b0.1
      · have hfin : (⟨c.b, hcb⟩ : Fin 3) = b0 := Fin.ext hbeq
        subst hfin; simp only [eq_self, ↓reduceIte]; ring
      · have hfin : (⟨c.b, hcb⟩ : Fin 3) ≠ b0 := fun h => hbeq (congrArg Fin.val h)
        simp only [hbeq, hfin, ↓reduceIte]; ring
    · have hite : (∑ b : Fin 3, 8 * (if b = b0 then symAutR3 b (wR3RawMat sd b) i0 j0 else 0)) =
          8 * symAutR3 b0 (wR3RawMat sd b0) i0 j0 := by
        rw [← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ b0]
        simp
      exact hite.symm
  simp_rw [hslot, Finset.sum_sub_distrib]
  congr 1
  · rw [← list_sum_finset_comm]
    congr 1; refine List.map_congr_left fun c hc => ?_
    have hcb := hcb_lt c hc
    simp only [hcb, ↓reduceDIte]
    rw [← Finset.mul_sum, ← Finset.mul_sum, sym7_rawS3Cut_eq c hcb g htf]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, sym7_rawR3_eq b (wR3RawMat sd b) (hwraw_sym b) g htf]

private lemma autR5_map_eq (b : Fin 14) (G : Nat → Nat → ℤ) (i j : Fin 32) :
    (((autR5IdxList b.1).map perm5P).map fun q =>
      G (permMask5P q i.1) (permMask5P q j.1)) =
    ((autR5List b).map fun π => G (permMask5 π i).1 (permMask5 π j).1) := by
  conv_lhs => rw [List.map_map, ← List.attach_map_subtype_val (autR5IdxList b.1), List.map_map]
  dsimp only [autR5List]; rw [List.map_map]
  refine List.map_congr_left fun ⟨qi, _⟩ _ => ?_
  dsimp only [Function.comp, permMask5_val, perm5]
  rw [Perm5.ofEquiv_toEquiv]

private lemma autR5List_length_eq (b : Fin 14) :
    ((autR5IdxList b.1).map perm5P).length = (autR5List b).length := by
  dsimp only [autR5List]; simp

private lemma wR5Sym_val_eq (sd : SliceData7) (b : Fin 14) (hsym : checkWR5SymB sd b.1 = true)
    (i j : Fin 32) (hji : j.1 ≤ i.1) :
    (sd.wR5Sym b.1 j.1 i.1).val = symAutR5 b (wR5RawMat sd b) j i := by
  have h1 := List.all_eq_true.mp hsym i.1 (List.mem_range.mpr i.2)
  have h2 := List.all_eq_true.mp h1 j.1 (List.mem_range.mpr (Nat.lt_succ_of_le hji))
  rw [PN.val_eq_of_eqb h2, pnSumList_val, List.map_map, Function.comp_def]
  dsimp only [symAutR5, wR5RawMat]
  rw [autR5_map_eq b (fun a c => (symAt (sd.wR5Raw b.1) a c).val) j i]

lemma sum21DirectPN_eq_sym7 (sd : SliceData7)
    (hwr5 : checkAllWR5 sd = true)
    (hcmeta : checkCutsMeta sd = true)
    (htab : checkAllTab21 sd = true)
    (g : Graph7) (htf : isTF7 g = true) :
    (sum21DirectPN sd g).val =
      (∑ b : Fin 14, sym7 (rawWin5B b sd.p0_400 sd.p1_400 (sd.lam_le b.1) (sd.lam_ge b.1)) g) +
      ((sd.deg6Cuts.map fun d => (d.wt : ℤ) * sym7 (rawDeg6 d) g).sum) +
      ((sd.r5Cuts.map fun c => (c.wt : ℤ) * sym7 (rawR5Cut c sd.p1_400) g).sum) -
      ∑ b : Fin 14, sym7 (rawR5 b (wR5RawMat sd b)) g := by
  have hdb_lt : ∀ d ∈ sd.deg6Cuts, d.b < 14 := fun d hd => by
    dsimp only [checkCutsMeta] at hcmeta; simp only [Bool.and_eq_true] at hcmeta
    have h := List.all_eq_true.mp hcmeta.1.2 d hd; simp only [Bool.and_eq_true] at h
    exact lt_of_blt h.1
  have hcb_lt : ∀ c ∈ sd.r5Cuts, c.b < 14 := fun c hc => by
    dsimp only [checkCutsMeta] at hcmeta; simp only [Bool.and_eq_true] at hcmeta
    have h := List.all_eq_true.mp hcmeta.2 c hc; simp only [Bool.and_eq_true] at h
    exact lt_of_blt h.1.1.1.1
  have hwraw_sym : ∀ (b : Fin 14) (x y : Fin 32), wR5RawMat sd b x y = wR5RawMat sd b y x := fun b x y => by
    have hb_all := List.all_eq_true.mp hwr5 b.1 (List.mem_range.mpr b.2)
    simp only [Bool.and_eq_true] at hb_all
    rw [wR5RawMat_eq_matFromSq sd b hb_all.1]; exact matFromSq_symm _ _ _
  rw [sum21DirectPN_val]
  have hslot : ∀ k : Fin 21,
      let gk := permGraph7 (perm21 k) g
      (evalSlot21PN sd gk).val =
        (∑ b : Fin 14, 2 * (if b = canonR5Type (root5Of gk) then
          let e56Z : ℤ := if gk.e56 then 1 else 0
          ((autR5List b).length : ℤ) *
            ((sd.lam_le b.1 : ℤ) * (200 * e56Z - (sd.p1_400 : ℤ)) +
             (sd.lam_ge b.1 : ℤ) * ((sd.p0_400 : ℤ) - 200 * e56Z))
        else 0)) +
        ((sd.deg6Cuts.map fun d =>
          if hd : d.b < 14 then
            (d.wt : ℤ) * (if (⟨d.b, hd⟩ : Fin 14) = canonR5Type (root5Of gk) then
              let g0 := permGraph7 (liftPerm5 (canonR5Perm (root5Of gk))) gk
              let m5 := mask5 g0.e05 g0.e15 g0.e25 g0.e35 g0.e45
              let m6 := mask5 g0.e06 g0.e16 g0.e26 g0.e36 g0.e46
              let degV : ℤ := 500 * (if gk.e56 then 1 else 0) - 181
              ((autR5List ⟨d.b, hd⟩).map fun π =>
                ((if (permMask5 π m5).1 = d.m0 then (1 : ℤ) else 0) +
                 (if (permMask5 π m6).1 = d.m0 then (1 : ℤ) else 0)) * degV).sum
            else 0)
          else 0).sum) +
        ((sd.r5Cuts.map fun c =>
          if hc : c.b < 14 then
            (c.wt : ℤ) * (2 * (if (⟨c.b, hc⟩ : Fin 14) = canonR5Type (root5Of gk) then
              let g0 := permGraph7 (liftPerm5 (canonR5Perm (root5Of gk))) gk
              let m5 := mask5 g0.e05 g0.e15 g0.e25 g0.e35 g0.e45
              let m6 := mask5 g0.e06 g0.e16 g0.e26 g0.e36 g0.e46
              ((autR5List ⟨c.b, hc⟩).map fun π =>
                (valR5CutPN c sd.p1_400 (permMask5 π m5).1 (permMask5 π m6).1 gk.e56).val).sum
            else 0))
          else 0).sum) -
        ∑ b : Fin 14, 2 * (if b = canonR5Type (root5Of gk) then
          let g0 := permGraph7 (liftPerm5 (canonR5Perm (root5Of gk))) gk
          symAutR5 b (wR5RawMat sd b)
            (mask5 g0.e05 g0.e15 g0.e25 g0.e35 g0.e45)
            (mask5 g0.e06 g0.e16 g0.e26 g0.e36 g0.e46)
        else 0) := by
    intro k
    dsimp only
    set gk := permGraph7 (perm21 k) g
    have htf_k : isTF7 gk = true := isTF7_permGraph7 (perm21 k) g htf
    have hr5 : isTFR5 (root5Of gk) = true := isTFR5_of_isTF7 gk htf_k
    have hm_lt : packR5N (root5Of gk) < 1024 := pack10N_lt _ _ _ _ _ _ _ _ _ _
    have hok := List.all_eq_true.mp t_r5_canon (packR5N (root5Of gk)) (List.mem_range.mpr hm_lt)
    rw [mkR5_packR5N] at hok
    simp only [hr5, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok
    have hb_lt : (canonR5InfoP (packR5N (root5Of gk))).1 < 14 := lt_of_blt hok.1.1
    have hq_lt : (canonR5InfoP (packR5N (root5Of gk))).2 < 120 := lt_of_blt hok.1.2
    have hb0_raw : (canonR5Type (root5Of gk)).1 = (canonR5InfoP (packR5N (root5Of gk))).1 := by
      dsimp only [canonR5Type]; simp [hb_lt]
    have hperm_eq : canonR5Perm (root5Of gk) = perm5 ⟨(canonR5InfoP (packR5N (root5Of gk))).2, hq_lt⟩ := by
      dsimp only [canonR5Perm]; simp [hq_lt]
    set g0 := permGraph7 (liftPerm5 (canonR5Perm (root5Of gk))) gk
    have hm5_raw : mask5N (adj7N gk (perm5P (canonR5InfoP (packR5N (root5Of gk))).2).q0 5)
        (adj7N gk (perm5P (canonR5InfoP (packR5N (root5Of gk))).2).q1 5)
        (adj7N gk (perm5P (canonR5InfoP (packR5N (root5Of gk))).2).q2 5)
        (adj7N gk (perm5P (canonR5InfoP (packR5N (root5Of gk))).2).q3 5)
        (adj7N gk (perm5P (canonR5InfoP (packR5N (root5Of gk))).2).q4 5) =
        (mask5 g0.e05 g0.e15 g0.e25 g0.e35 g0.e45).1 := by
      dsimp only [mask5, g0]; rw [hperm_eq]; rfl
    have hm6_raw : mask5N (adj7N gk (perm5P (canonR5InfoP (packR5N (root5Of gk))).2).q0 6)
        (adj7N gk (perm5P (canonR5InfoP (packR5N (root5Of gk))).2).q1 6)
        (adj7N gk (perm5P (canonR5InfoP (packR5N (root5Of gk))).2).q2 6)
        (adj7N gk (perm5P (canonR5InfoP (packR5N (root5Of gk))).2).q3 6)
        (adj7N gk (perm5P (canonR5InfoP (packR5N (root5Of gk))).2).q4 6) =
        (mask5 g0.e06 g0.e16 g0.e26 g0.e36 g0.e46).1 := by
      dsimp only [mask5, g0]; rw [hperm_eq]; rfl
    have hslot_sym : evalSlot21PN sd gk =
        symAt (fun x y => sd.tab21 (canonR5Type (root5Of gk)).1 x y gk.e56)
          (mask5 g0.e05 g0.e15 g0.e25 g0.e35 g0.e45).1 (mask5 g0.e06 g0.e16 g0.e26 g0.e36 g0.e46).1 := by
      dsimp only [evalSlot21PN, symAt]; rw [← hb0_raw, hm5_raw, hm6_raw]
    rw [hslot_sym]
    generalize canonR5Type (root5Of gk) = b0
    generalize mask5 g0.e05 g0.e15 g0.e25 g0.e35 g0.e45 = m5
    generalize mask5 g0.e06 g0.e16 g0.e26 g0.e36 g0.e46 = m6
    clear htf_k hr5 hm_lt hok hb_lt hq_lt hb0_raw hperm_eq hm5_raw hm6_raw hslot_sym g0
    let e56Z : ℤ := if gk.e56 then 1 else 0
    let degV : ℤ := 500 * e56Z - 181
    let winZ : ℤ := 2 * ((autR5List b0).length : ℤ) *
      ((sd.lam_le b0.1 : ℤ) * (200 * e56Z - (sd.p1_400 : ℤ)) +
       (sd.lam_ge b0.1 : ℤ) * ((sd.p0_400 : ℤ) - 200 * e56Z))
    let target : Fin 32 → Fin 32 → ℤ := fun x y =>
      winZ +
      (((sd.deg6Cuts.filter fun d => Nat.beq d.b b0.1).map fun d =>
        (d.wt : ℤ) * ((autR5List b0).map fun π =>
          ((if (permMask5 π x).1 = d.m0 then (1 : ℤ) else 0) +
           (if (permMask5 π y).1 = d.m0 then (1 : ℤ) else 0)) * degV).sum).sum) +
      (((sd.r5Cuts.filter fun c => Nat.beq c.b b0.1).map fun c =>
        (2 * (c.wt : ℤ)) * ((autR5List b0).map fun π =>
          (valR5CutPN c sd.p1_400 (permMask5 π x).1 (permMask5 π y).1 gk.e56).val).sum).sum) -
      2 * symAutR5 b0 (wR5RawMat sd b0) x y
    have htarget_sym : ∀ x y : Fin 32, target x y = target y x := fun x y => by
      dsimp only [target]
      rw [symAutR5_symm b0 (wR5RawMat sd b0) (hwraw_sym b0) x y]
      congr 1; congr 1
      · congr 1; congr 1; refine List.map_congr_left fun d _ => ?_
        congr 1; congr 1; refine List.map_congr_left fun π _ => ?_; ring
      · congr 1; refine List.map_congr_left fun c _ => ?_
        congr 1; congr 1; refine List.map_congr_left fun π _ => ?_
        rw [valR5CutPN_comm c sd.p1_400 _ _ _]
    have htab_b := List.all_eq_true.mp htab b0.1 (List.mem_range.mpr b0.2)
    have he56_mem : gk.e56 ∈ ([false, true] : List Bool) := by cases gk.e56 <;> simp
    have htab_be := List.all_eq_true.mp htab_b gk.e56 he56_mem
    have hwr5_b := List.all_eq_true.mp hwr5 b0.1 (List.mem_range.mpr b0.2)
    simp only [Bool.and_eq_true] at hwr5_b
    have hchk : ∀ a : Fin 32, ∀ x : Fin 32, x.1 ≤ a.1 → (sd.tab21 b0.1 x.1 a.1 gk.e56).val = target x a := by
      intro a x hxa
      have h1 := List.all_eq_true.mp htab_be a.1 (List.mem_range.mpr a.2)
      have h2 := List.all_eq_true.mp h1 x.1 (List.mem_range.mpr (Nat.lt_succ_of_le hxa))
      rw [PN.val_eq_of_eqb h2, PN.sub_val, PN.add_val]
      have hwin_eq : ((((PN.mk (200 * if gk.e56 = true then 1 else 0) sd.p1_400).mulNat (sd.lam_le b0.1)).add
          ((PN.mk sd.p0_400 (200 * if gk.e56 = true then 1 else 0)).mulNat (sd.lam_ge b0.1))).mulNat
          (2 * ((autR5IdxList b0.1).map perm5P).length)).val = winZ := by
        rw [PN.mulNat_val, PN.add_val, PN.mulNat_val, PN.mulNat_val, autR5List_length_eq b0]
        dsimp only [winZ, e56Z, PN.val]
        cases gk.e56 <;> simp
      rw [hwin_eq, PN.mulNat_val, wR5Sym_val_eq sd b0 hwr5_b.2 a x hxa]
      dsimp only [target]
      have hlin_eq : (pnSumList (((autR5IdxList b0.1).map perm5P).map fun q =>
          let jq := permMask5P q x.1
          let iq := permMask5P q a.1
          let dWt : Nat := ((sd.deg6Cuts.filter fun d => Nat.beq d.b b0.1).map fun d =>
            d.wt * ((if Nat.beq jq d.m0 then 1 else 0) + (if Nat.beq iq d.m0 then 1 else 0))).foldl (· + ·) 0
          let rSum := pnSumList ((sd.r5Cuts.filter fun c => Nat.beq c.b b0.1).map fun c =>
            (valR5CutPN c sd.p1_400 jq iq gk.e56).mulNat (2 * c.wt))
          PN.add ((PN.mk (500 * if gk.e56 = true then 1 else 0) 181).mulNat dWt) rSum)).val =
        (((sd.deg6Cuts.filter fun d => Nat.beq d.b b0.1).map fun d =>
          (d.wt : ℤ) * ((autR5List b0).map fun π =>
            ((if (permMask5 π x).1 = d.m0 then (1 : ℤ) else 0) +
             (if (permMask5 π a).1 = d.m0 then (1 : ℤ) else 0)) * degV).sum).sum) +
        (((sd.r5Cuts.filter fun c => Nat.beq c.b b0.1).map fun c =>
          (2 * (c.wt : ℤ)) * ((autR5List b0).map fun π =>
            (valR5CutPN c sd.p1_400 (permMask5 π x).1 (permMask5 π a).1 gk.e56).val).sum).sum) := by
        rw [pnSumList_val, List.map_map, Function.comp_def]
        have hdegV_eq : (PN.mk (500 * if gk.e56 = true then 1 else 0) 181).val = degV := by
          dsimp only [PN.val, degV, e56Z]; cases gk.e56 <;> simp
        have hsum_add : ∀ (l : List Perm5) (f g : Perm5 → ℤ),
            (l.map fun q => f q + g q).sum = (l.map f).sum + (l.map g).sum := by
          intro l f g; induction l with
          | nil => simp
          | cons q qs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        have hpair_eq : (((autR5IdxList b0.1).map perm5P).map fun q =>
            let jq := permMask5P q x.1
            let iq := permMask5P q a.1
            let dWt : Nat := ((sd.deg6Cuts.filter fun d => Nat.beq d.b b0.1).map fun d =>
              d.wt * ((if Nat.beq jq d.m0 then 1 else 0) + (if Nat.beq iq d.m0 then 1 else 0))).foldl (· + ·) 0
            let rSum := pnSumList ((sd.r5Cuts.filter fun c => Nat.beq c.b b0.1).map fun c =>
              (valR5CutPN c sd.p1_400 jq iq gk.e56).mulNat (2 * c.wt))
            (PN.add ((PN.mk (500 * if gk.e56 = true then 1 else 0) 181).mulNat dWt) rSum).val) =
          (((autR5IdxList b0.1).map perm5P).map fun q =>
            ((((sd.deg6Cuts.filter fun d => Nat.beq d.b b0.1).map fun d =>
              (d.wt : ℤ) * (((if permMask5P q x.1 = d.m0 then (1 : ℤ) else 0) +
                             (if permMask5P q a.1 = d.m0 then (1 : ℤ) else 0)) * degV)).sum) +
             (((sd.r5Cuts.filter fun c => Nat.beq c.b b0.1).map fun c =>
              (2 * (c.wt : ℤ)) * (valR5CutPN c sd.p1_400 (permMask5P q x.1) (permMask5P q a.1) gk.e56).val).sum))) := by
          refine List.map_congr_left fun q _ => ?_
          dsimp only [Function.comp]
          rw [PN.add_val, PN.mulNat_val, hdegV_eq, list_foldl_add_zero_cast, List.map_map,
              pnSumList_val, List.map_map]
          congr 1
          · have hmul_sum : ∀ (l : List ℤ) (C : ℤ), l.sum * C = (l.map (· * C)).sum := by
              intro l C; induction l with
              | nil => simp
              | cons u us ih => simp only [List.sum_cons, List.map_cons]; rw [add_mul, ih]
            rw [hmul_sum, List.map_map]
            congr 1; refine List.map_congr_left fun d _ => ?_
            dsimp only [Function.comp]
            simp only [Nat.beq_eq]
            by_cases h1 : permMask5P q x.1 = d.m0 <;> by_cases h2 : permMask5P q a.1 = d.m0 <;>
              (simp only [h1, h2, ↓reduceIte]; push_cast; ring)
          · congr 1; refine List.map_congr_left fun c _ => ?_
            dsimp only [Function.comp]; rw [PN.mulNat_val]; push_cast; ring
        rw [hpair_eq, hsum_add ((autR5IdxList b0.1).map perm5P)
          (fun q => ((sd.deg6Cuts.filter fun d => Nat.beq d.b b0.1).map fun d =>
            (d.wt : ℤ) * (((if permMask5P q x.1 = d.m0 then (1 : ℤ) else 0) +
                           (if permMask5P q a.1 = d.m0 then (1 : ℤ) else 0)) * degV)).sum)
          (fun q => ((sd.r5Cuts.filter fun c => Nat.beq c.b b0.1).map fun c =>
            (2 * (c.wt : ℤ)) * (valR5CutPN c sd.p1_400 (permMask5P q x.1) (permMask5P q a.1) gk.e56).val).sum)]
        have hpull : ∀ (l : List Perm5) (C : ℤ) (f : Perm5 → ℤ),
            (l.map fun q => C * f q).sum = C * (l.map f).sum := by
          intro l C f; induction l with
          | nil => simp
          | cons u us ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        congr 1
        · rw [list_sum_comm]; congr 1; refine List.map_congr_left fun d _ => ?_
          rw [hpull, autR5_map_eq b0 (fun u v => ((if u = d.m0 then (1 : ℤ) else 0) + (if v = d.m0 then (1 : ℤ) else 0)) * degV) x a]
        · rw [list_sum_comm]; congr 1; refine List.map_congr_left fun c _ => ?_
          rw [hpull, autR5_map_eq b0 (fun u v => (valR5CutPN c sd.p1_400 u v gk.e56).val) x a]
      rw [hlin_eq]; push_cast; ring
    rw [symAt_val_eq_fin (by decide) (fun x y => sd.tab21 b0.1 x y gk.e56) target htarget_sym hchk m5 m6]
    dsimp only [target]
    have hwin_sum : winZ = ∑ b : Fin 14, 2 * (if b = b0 then
        ((autR5List b).length : ℤ) *
          ((sd.lam_le b.1 : ℤ) * (200 * e56Z - (sd.p1_400 : ℤ)) +
           (sd.lam_ge b.1 : ℤ) * ((sd.p0_400 : ℤ) - 200 * e56Z))
      else 0) := by
      rw [← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ b0]
      simp [winZ]; ring
    have hw5_sum : 2 * symAutR5 b0 (wR5RawMat sd b0) m5 m6 =
        ∑ b : Fin 14, 2 * (if b = b0 then symAutR5 b (wR5RawMat sd b) m5 m6 else 0) := by
      rw [← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ b0]; simp
    have hdeg_sum : (((sd.deg6Cuts.filter fun d => Nat.beq d.b b0.1).map fun d =>
        (d.wt : ℤ) * ((autR5List b0).map fun π =>
          ((if (permMask5 π m5).1 = d.m0 then (1 : ℤ) else 0) +
           (if (permMask5 π m6).1 = d.m0 then (1 : ℤ) else 0)) * degV).sum).sum) =
      ((sd.deg6Cuts.map fun d =>
        if hd : d.b < 14 then
          (d.wt : ℤ) * (if (⟨d.b, hd⟩ : Fin 14) = b0 then
            ((autR5List ⟨d.b, hd⟩).map fun π =>
              ((if (permMask5 π m5).1 = d.m0 then (1 : ℤ) else 0) +
               (if (permMask5 π m6).1 = d.m0 then (1 : ℤ) else 0)) * degV).sum
          else 0)
        else 0).sum) := by
      rw [list_sum_filter]; congr 1; refine List.map_congr_left fun d hd_mem => ?_
      have hdb := hdb_lt d hd_mem
      simp only [hdb, ↓reduceDIte, Nat.beq_eq]
      by_cases hbeq : d.b = b0.1
      · have hfin : (⟨d.b, hdb⟩ : Fin 14) = b0 := Fin.ext hbeq
        subst hfin; simp only [eq_self, ↓reduceIte]
      · have hfin : (⟨d.b, hdb⟩ : Fin 14) ≠ b0 := fun h => hbeq (congrArg Fin.val h)
        simp only [hbeq, hfin, ↓reduceIte]; ring
    have hr5_sum : (((sd.r5Cuts.filter fun c => Nat.beq c.b b0.1).map fun c =>
        (2 * (c.wt : ℤ)) * ((autR5List b0).map fun π =>
          (valR5CutPN c sd.p1_400 (permMask5 π m5).1 (permMask5 π m6).1 gk.e56).val).sum).sum) =
      ((sd.r5Cuts.map fun c =>
        if hc : c.b < 14 then
          (c.wt : ℤ) * (2 * (if (⟨c.b, hc⟩ : Fin 14) = b0 then
            ((autR5List ⟨c.b, hc⟩).map fun π =>
              (valR5CutPN c sd.p1_400 (permMask5 π m5).1 (permMask5 π m6).1 gk.e56).val).sum
          else 0))
        else 0).sum) := by
      rw [list_sum_filter]; congr 1; refine List.map_congr_left fun c hc_mem => ?_
      have hcb := hcb_lt c hc_mem
      simp only [hcb, ↓reduceDIte, Nat.beq_eq]
      by_cases hbeq : c.b = b0.1
      · have hfin : (⟨c.b, hcb⟩ : Fin 14) = b0 := Fin.ext hbeq
        subst hfin; simp only [eq_self, ↓reduceIte]; ring
      · have hfin : (⟨c.b, hcb⟩ : Fin 14) ≠ b0 := fun h => hbeq (congrArg Fin.val h)
        simp only [hbeq, hfin, ↓reduceIte]; ring
    rw [hwin_sum, hw5_sum, hdeg_sum, hr5_sum]
  simp_rw [hslot, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · congr 1
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.mul_sum, sym7_rawWin5B_eq b sd.p0_400 sd.p1_400 (sd.lam_le b.1) (sd.lam_ge b.1) g htf]
      · rw [← list_sum_finset_comm]; congr 1; refine List.map_congr_left fun d hd_mem => ?_
        have hdb := hdb_lt d hd_mem
        simp only [hdb, ↓reduceDIte]
        rw [← Finset.mul_sum, sym7_rawDeg6_eq d hdb g htf]
    · rw [← list_sum_finset_comm]; congr 1; refine List.map_congr_left fun c hc_mem => ?_
      have hcb := hcb_lt c hc_mem
      simp only [hcb, ↓reduceDIte]
      rw [← Finset.mul_sum, ← Finset.mul_sum, sym7_rawR5Cut_eq c sd.p1_400 hcb g htf]
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, sym7_rawR5_eq b (wR5RawMat sd b) (hwraw_sym b) g htf]

/-! ### Total Dual Functional (`rawTotal`) & Master Slice Contradiction Theorem (`flag7_slice_contra`) -/

def rawTotal (sd : SliceData7) (g : Graph7) : ℤ :=
  (- rawR1 (wR1Mat sd) g) +
  (((sd.s3Cuts.map fun c => (c.wt : ℤ) * rawS3Cut c g).sum) -
    ∑ b : Fin 3, rawR3 b (wR3RawMat sd b) g) +
  raw210 sd g +
  ((∑ b : Fin 14, rawWin5B b sd.p0_400 sd.p1_400 (sd.lam_le b.1) (sd.lam_ge b.1) g) +
    ((sd.deg6Cuts.map fun d => (d.wt : ℤ) * rawDeg6 d g).sum) +
    ((sd.r5Cuts.map fun c => (c.wt : ℤ) * rawR5Cut c sd.p1_400 g).sum) -
    ∑ b : Fin 14, rawR5 b (wR5RawMat sd b) g)

private lemma sym7_add (f1 f2 : Graph7 → ℤ) (g : Graph7) :
    sym7 (fun x => f1 x + f2 x) g = sym7 f1 g + sym7 f2 g := by
  dsimp only [sym7]; rw [Finset.sum_add_distrib]

private lemma sym7_sub (f1 f2 : Graph7 → ℤ) (g : Graph7) :
    sym7 (fun x => f1 x - f2 x) g = sym7 f1 g - sym7 f2 g := by
  dsimp only [sym7]; rw [Finset.sum_sub_distrib]

private lemma sym7_neg (f : Graph7 → ℤ) (g : Graph7) :
    sym7 (fun x => - f x) g = - sym7 f g := by
  dsimp only [sym7]; rw [Finset.sum_neg_distrib]

private lemma sym7_const_mul (C : ℤ) (f : Graph7 → ℤ) (g : Graph7) :
    sym7 (fun x => C * f x) g = C * sym7 f g := by
  dsimp only [sym7]; rw [← Finset.mul_sum]

private lemma sym7_finset_sum {ι : Type*} [Fintype ι] (F : ι → Graph7 → ℤ) (g : Graph7) :
    sym7 (fun x => ∑ i : ι, F i x) g = ∑ i : ι, sym7 (F i) g := by
  dsimp only [sym7]; rw [Finset.sum_comm]

private lemma sym7_list_sum {α : Type*} (l : List α) (w : α → ℤ) (F : α → Graph7 → ℤ) (g : Graph7) :
    sym7 (fun x => (l.map fun a => w a * F a x).sum) g =
      (l.map fun a => w a * sym7 (F a) g).sum := by
  induction l with
  | nil => simp [sym7]
  | cons a as ih =>
    have hstep : (fun x => ((a :: as).map fun u => w u * F u x).sum) =
        (fun x => w a * F a x + (as.map fun u => w u * F u x).sum) := by
      funext x; rfl
    rw [hstep, sym7_add, sym7_const_mul, ih, List.map_cons, List.sum_cons]

lemma evalSlack7PN_eq_sym7_rawTotal (sd : SliceData7)
    (hwr3 : checkAllWR3 sd = true)
    (hwr5 : checkAllWR5 sd = true)
    (hcmeta : checkCutsMeta sd = true)
    (ht105 : checkAllTab105 sd = true)
    (ht210 : checkTab210 sd = true)
    (ht21 : checkAllTab21 sd = true)
    (g : Graph7) (htf : isTF7 g = true) :
    (evalSlack7PN sd g).val = sym7 (rawTotal sd) g := by
  dsimp only [evalSlack7PN]
  rw [PN.add_val, PN.add_val, PN.add_val,
      sum70DirectPN_eq_sym7 sd g,
      sum105DirectPN_eq_sym7 sd hwr3 hcmeta ht105 g htf,
      sum210DirectPN_val sd g, ← sym7_raw210_eq sd ht210 g,
      sum21DirectPN_eq_sym7 sd hwr5 hcmeta ht21 g htf]
  change _ = sym7 (fun x => rawTotal sd x) g
  dsimp only [rawTotal]
  rw [sym7_add, sym7_add, sym7_add, sym7_neg,
      sym7_sub, sym7_list_sum, sym7_finset_sum,
      sym7_sub, sym7_add, sym7_add, sym7_finset_sum, sym7_list_sum, sym7_list_sum, sym7_finset_sum]
  ring

private lemma list_pull_sum {α Ω : Type*} [Fintype Ω] (l : List α) (w : α → Nat)
    (F : α → Graph7 → ℤ) (gOf : Ω → Graph7) :
    (∑ v : Ω, (l.map fun a => (w a : ℤ) * F a (gOf v)).sum) =
      (l.map fun a => (w a : ℤ) * ∑ v : Ω, F a (gOf v)).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, ← Finset.mul_sum]

private lemma sum_rawTotal_decomp {Ω : Type*} [Fintype Ω] (sd : SliceData7) (gOf : Ω → Graph7) :
    (∑ v : Ω, rawTotal sd (gOf v)) =
      (- ∑ v : Ω, rawR1 (wR1Mat sd) (gOf v)) +
      (((sd.s3Cuts.map fun c => (c.wt : ℤ) * ∑ v : Ω, rawS3Cut c (gOf v)).sum) -
        ∑ b : Fin 3, ∑ v : Ω, rawR3 b (wR3RawMat sd b) (gOf v)) +
      (((sd.ed3Certs.map fun ec => (ec.wt : ℤ) * ∑ v : Ω, rawEd3Ord ec (gOf v)).sum) +
       ((sd.ne3Certs.map fun nc => (nc.wt : ℤ) * ∑ v : Ω, rawNe3Ord nc (gOf v)).sum)) +
      ((∑ b : Fin 14, ∑ v : Ω,
          rawWin5B b sd.p0_400 sd.p1_400 (sd.lam_le b.1) (sd.lam_ge b.1) (gOf v)) +
       ((sd.deg6Cuts.map fun d => (d.wt : ℤ) * ∑ v : Ω, rawDeg6 d (gOf v)).sum) +
       ((sd.r5Cuts.map fun c => (c.wt : ℤ) * ∑ v : Ω, rawR5Cut c sd.p1_400 (gOf v)).sum) -
       ∑ b : Fin 14, ∑ v : Ω, rawR5 b (wR5RawMat sd b) (gOf v)) := by
  dsimp only [rawTotal, raw210]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [list_pull_sum sd.s3Cuts S3Cut.wt rawS3Cut gOf,
      list_pull_sum sd.ed3Certs Ed3Cert.wt rawEd3Ord gOf,
      list_pull_sum sd.ne3Certs Ne3Cert.wt rawNe3Ord gOf,
      list_pull_sum sd.deg6Cuts Deg6Cut.wt rawDeg6 gOf,
      list_pull_sum sd.r5Cuts R5Cut.wt (fun c => rawR5Cut c sd.p1_400) gOf,
      Finset.sum_comm (f := fun v (b : Fin 3) => rawR3 b (wR3RawMat sd b) (gOf v)),
      Finset.sum_comm (f := fun v (b : Fin 14) => rawWin5B b sd.p0_400 sd.p1_400 (sd.lam_le b.1) (sd.lam_ge b.1) (gOf v)),
      Finset.sum_comm (f := fun v (b : Fin 14) => rawR5 b (wR5RawMat sd b) (gOf v))]

private lemma list_sum_nonpos_of_mem {α : Type*} (l : List α) (w : α → Nat) (F : α → ℤ)
    (hF : ∀ a ∈ l, F a ≤ 0) :
    (l.map fun a => (w a : ℤ) * F a).sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : (w a : ℤ) * F a ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hF a (List.mem_cons_self ..))
    have has : (as.map fun u => (w u : ℤ) * F u).sum ≤ 0 :=
      ih fun u hu => hF u (List.mem_cons_of_mem _ hu)
    linarith

lemma checkAllSlack7_pos (sd : SliceData7) (hslk : checkAllSlack7 sd = true) (idx : Fin 107) :
    0 < (evalSlack7PN sd (canonG7 idx)).val := by
  dsimp only [checkAllSlack7, checkSlack7] at hslk
  simp only [Bool.and_eq_true] at hslk
  rcases hslk with ⟨⟨hs0, hs1⟩, hs2⟩
  have hcanon_eq : canonG7 idx = canonG7P idx.1 := rfl
  rw [hcanon_eq]
  by_cases h36 : idx.1 < 36
  · have h := List.all_eq_true.mp hs0 idx.1 (List.mem_range.mpr h36)
    rw [zero_add] at h
    exact PN.val_pos_of_lt (lt_of_blt h)
  · by_cases h72 : idx.1 < 72
    · have hk : idx.1 - 36 < 36 := by omega
      have h := List.all_eq_true.mp hs1 (idx.1 - 36) (List.mem_range.mpr hk)
      rw [show 36 + (idx.1 - 36) = idx.1 by omega] at h
      exact PN.val_pos_of_lt (lt_of_blt h)
    · have hk : idx.1 - 72 < 35 := by omega
      have h := List.all_eq_true.mp hs2 (idx.1 - 72) (List.mem_range.mpr hk)
      rw [show 72 + (idx.1 - 72) = idx.1 by omega] at h
      exact PN.val_pos_of_lt (lt_of_blt h)

/-- Master Slice Contradiction Theorem for 7-vertex Simplicial-Bernstein Flag Algebra Certificates (`C = 40`). -/
theorem flag7_slice_contra {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      (1 / 40 : ℚ) * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (sd : SliceData7)
    (hp_lo : (sd.p0_400 : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤ 400 * (G.edgeSet.ncard : ℤ))
    (hp_hi : 400 * (G.edgeSet.ncard : ℤ) ≤ (sd.p1_400 : ℤ) * (Fintype.card V : ℤ) ^ 2)
    (hcert : checkSliceAll sd = true) :
    False := by
  dsimp only [checkSliceAll] at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hwr1, hwr3⟩, hwr5⟩, hcmeta⟩, hed3⟩, hne3⟩, ht105⟩, ht210⟩, ht21⟩, hslk⟩
  -- Step 1: Strictly positive pointwise slack on every `v : Fin 7 → V`!
  have hpos_pt : ∀ v : Fin 7 → V, 0 < sym7 (rawTotal sd) (graph7Of G v) := fun v => by
    have htf_v := isTF7_graph7Of G hcf v
    obtain ⟨σ, idx, hcan⟩ := exists_canon7 (graph7Of G v) htf_v
    have htf_c : isTF7 (canonG7 idx) = true := by
      rw [← hcan]; exact isTF7_permGraph7 σ (graph7Of G v) htf_v
    rw [← sym7_permGraph7 (rawTotal sd) σ (graph7Of G v), hcan,
        ← evalSlack7PN_eq_sym7_rawTotal sd hwr3 hwr5 hcmeta ht105 ht210 ht21 (canonG7 idx) htf_c]
    exact checkAllSlack7_pos sd hslk idx
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  have hsum_pos : 0 < ∑ v : Fin 7 → V, sym7 (rawTotal sd) (graph7Of G v) :=
    Finset.sum_pos (fun v _ => hpos_pt v) Finset.univ_nonempty
  rw [← sum_graph7Of_mul_5040 G (rawTotal sd)] at hsum_pos
  -- Step 2: `∑ v : Fin 7 → V, rawTotal sd (graph7Of G v) ≤ 0`!
  have hr1_nn : 0 ≤ ∑ v : Fin 7 → V, rawR1 (wR1Mat sd) (graph7Of G v) := by
    rw [wR1Mat_eq_matFromSq sd hwr1]; exact sum_rawR1_nonneg G _
  have hr3_nn : 0 ≤ ∑ b : Fin 3, ∑ v : Fin 7 → V, rawR3 b (wR3RawMat sd b) (graph7Of G v) := by
    refine Finset.sum_nonneg fun b _ => ?_
    have hb := List.all_eq_true.mp hwr3 b.1 (List.mem_range.mpr b.2)
    simp only [Bool.and_eq_true] at hb
    rw [wR3RawMat_eq_matFromSq sd b hb.1]; exact sum_rawR3_nonneg G b _
  have hr5_nn : 0 ≤ ∑ b : Fin 14, ∑ v : Fin 7 → V, rawR5 b (wR5RawMat sd b) (graph7Of G v) := by
    refine Finset.sum_nonneg fun b _ => ?_
    have hb := List.all_eq_true.mp hwr5 b.1 (List.mem_range.mpr b.2)
    simp only [Bool.and_eq_true] at hb
    rw [wR5RawMat_eq_matFromSq sd b hb.1]; exact sum_rawR5_nonneg G b _
  dsimp only [checkCutsMeta] at hcmeta
  simp only [Bool.and_eq_true] at hcmeta
  rcases hcmeta with ⟨⟨hms3, hmd6⟩, hmr5⟩
  have hs3_np : (sd.s3Cuts.map fun c => (c.wt : ℤ) * ∑ v : Fin 7 → V, rawS3Cut c (graph7Of G v)).sum ≤ 0 := by
    refine list_sum_nonpos_of_mem sd.s3Cuts S3Cut.wt _ fun c hc => ?_
    have h := List.all_eq_true.mp hms3 c hc; simp only [Bool.and_eq_true] at h
    exact sum_rawS3Cut_nonpos G hn hmin c (lt_of_blt h.1.1.1) (lt_of_blt h.1.1.2) (lt_of_blt h.1.2) (lt_of_blt h.2)
  have hed_np : (sd.ed3Certs.map fun ec => (ec.wt : ℤ) * ∑ v : Fin 7 → V, rawEd3Ord ec (graph7Of G v)).sum ≤ 0 := by
    refine list_sum_nonpos_of_mem sd.ed3Certs Ed3Cert.wt _ fun ec hec => ?_
    exact sum_rawEd3Ord_nonpos G hcf hn hmin ec (List.all_eq_true.mp hed3 ec hec)
  have hne_np : (sd.ne3Certs.map fun nc => (nc.wt : ℤ) * ∑ v : Fin 7 → V, rawNe3Ord nc (graph7Of G v)).sum ≤ 0 := by
    refine list_sum_nonpos_of_mem sd.ne3Certs Ne3Cert.wt _ fun nc hnc => ?_
    exact sum_rawNe3Ord_nonpos G hcf hn hmin nc (List.all_eq_true.mp hne3 nc hnc)
  have hwin_np : ∑ b : Fin 14, ∑ v : Fin 7 → V,
      rawWin5B b sd.p0_400 sd.p1_400 (sd.lam_le b.1) (sd.lam_ge b.1) (graph7Of G v) ≤ 0 :=
    Finset.sum_nonpos fun b _ => sum_rawWin5B_nonpos G b sd.p0_400 sd.p1_400 _ _ hp_lo hp_hi
  have hd6_np : (sd.deg6Cuts.map fun d => (d.wt : ℤ) * ∑ v : Fin 7 → V, rawDeg6 d (graph7Of G v)).sum ≤ 0 := by
    refine list_sum_nonpos_of_mem sd.deg6Cuts Deg6Cut.wt _ fun d hd => ?_
    have h := List.all_eq_true.mp hmd6 d hd; simp only [Bool.and_eq_true] at h
    exact sum_rawDeg6_nonpos G hcf hn hmin d (lt_of_blt h.1)
  have hr5c_np : (sd.r5Cuts.map fun c => (c.wt : ℤ) * ∑ v : Fin 7 → V, rawR5Cut c sd.p1_400 (graph7Of G v)).sum ≤ 0 := by
    refine list_sum_nonpos_of_mem sd.r5Cuts R5Cut.wt _ fun c hc => ?_
    have h := List.all_eq_true.mp hmr5 c hc; simp only [Bool.and_eq_true] at h
    exact sum_rawR5Cut_nonpos G hcf hn hmin sd.p1_400 hp_hi c
      (lt_of_blt h.1.1.1.1) (le_of_ble h.1.1.1.2) (le_of_ble h.1.1.2) (lt_of_blt h.1.2) (lt_of_blt h.2)
  -- Assemble `∑ v, rawTotal sd (graph7Of G v)`!
  have htot_eq := sum_rawTotal_decomp sd (graph7Of G)
  have hsum_np : ∑ v : Fin 7 → V, rawTotal sd (graph7Of G v) ≤ 0 := by linarith
  linarith

end

end Erdos128Flag7
