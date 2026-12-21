module

public import Erdos128Const40.Erdos128Base
public import Erdos128Const40.Flag7Defs
public import Erdos128Const40.Flag7GraphLemmas
public import Erdos128Const40.Flag7CertEngineInit

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

namespace Erdos128Flag7

open Erdos128

noncomputable section

/-- Extract the 21-Boolean `Graph7` induced by a 7-tuple `v : Fin 7 → V` in `G`. -/
def graph7Of {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (v : Fin 7 → V) : Graph7 :=
  ⟨decide (G.Adj (v 0) (v 1)), decide (G.Adj (v 0) (v 2)), decide (G.Adj (v 0) (v 3)),
   decide (G.Adj (v 0) (v 4)), decide (G.Adj (v 0) (v 5)), decide (G.Adj (v 0) (v 6)),
   decide (G.Adj (v 1) (v 2)), decide (G.Adj (v 1) (v 3)), decide (G.Adj (v 1) (v 4)),
   decide (G.Adj (v 1) (v 5)), decide (G.Adj (v 1) (v 6)),
   decide (G.Adj (v 2) (v 3)), decide (G.Adj (v 2) (v 4)), decide (G.Adj (v 2) (v 5)),
   decide (G.Adj (v 2) (v 6)),
   decide (G.Adj (v 3) (v 4)), decide (G.Adj (v 3) (v 5)), decide (G.Adj (v 3) (v 6)),
   decide (G.Adj (v 4) (v 5)), decide (G.Adj (v 4) (v 6)),
   decide (G.Adj (v 5) (v 6))⟩

lemma adj7_graph7Of {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : Fin 7 → V) (i j : Fin 7) :
    adj7 (graph7Of G v) i j = decide (G.Adj (v i) (v j)) := by
  have hsym : ∀ a b : V, decide (G.Adj a b) = decide (G.Adj b a) := fun a b => by
    by_cases h : G.Adj a b
    · simp [h, h.symm]
    · have h' : ¬ G.Adj b a := fun hb => h hb.symm
      simp [h, h']
  have hirr : ∀ a : V, decide (G.Adj a a) = false := fun a => by simp
  fin_cases i <;> fin_cases j <;> first | rfl | exact hsym _ _ | exact (hirr _).symm

lemma graph7Of_comp {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : Fin 7 → V) (σ : Equiv.Perm (Fin 7)) :
    graph7Of G (v ∘ σ) = permGraph7 σ (graph7Of G v) := by
  apply Graph7.ext <;> exact (adj7_graph7Of G v _ _).symm

lemma isTF7_graph7Of {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : Fin 7 → V) :
    isTF7 (graph7Of G v) = true := by
  rw [isTF7_iff]
  intro i j k ⟨h1, h2, h3⟩
  rw [adj7_graph7Of, decide_eq_true_eq] at h1 h2 h3
  exact false_of_triangle_of_cliqueFree_three hcf h1 h2 h3

/-- `S_7` symmetrization of a `Graph7 → ℤ` functional. -/
def sym7 (f : Graph7 → ℤ) (g : Graph7) : ℤ :=
  ∑ σ : Equiv.Perm (Fin 7), f (permGraph7 σ g)

lemma sym7_permGraph7 (f : Graph7 → ℤ) (τ : Equiv.Perm (Fin 7)) (g : Graph7) :
    sym7 f (permGraph7 τ g) = sym7 f g := by
  dsimp only [sym7]
  have hrew : ∀ σ : Equiv.Perm (Fin 7), f (permGraph7 σ (permGraph7 τ g)) = f (permGraph7 (τ * σ) g) :=
    fun σ => by rw [permGraph7_mul]
  simp_rw [hrew]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl

lemma sum_graph7Of_mul_5040 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Graph7 → ℤ) :
    5040 * ∑ v : Fin 7 → V, f (graph7Of G v) = ∑ v : Fin 7 → V, sym7 f (graph7Of G v) := by
  dsimp only [sym7]
  rw [Finset.sum_comm]
  have hconst : ∀ σ : Equiv.Perm (Fin 7),
      ∑ v : Fin 7 → V, f (permGraph7 σ (graph7Of G v)) = ∑ v : Fin 7 → V, f (graph7Of G v) := by
    intro σ
    have hcomp : ∀ v : Fin 7 → V, f (permGraph7 σ (graph7Of G v)) = f (graph7Of G (v ∘ σ)) :=
      fun v => by rw [graph7Of_comp]
    simp_rw [hcomp]
    exact Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl V))
      (fun v => f (graph7Of G (v ∘ σ))) (fun v => f (graph7Of G v)) (fun _ => rfl)
  simp_rw [hconst]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Equiv.Perm (Fin 7)) : ℤ) = 5040 := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  rw [hcard]

/-! ### Signed-`Nat` (`PN`) Bridge Lemmas -/

def PN.val (a : PN) : ℤ := (a.pos : ℤ) - (a.neg : ℤ)

lemma PN.zero_val : PN.zero.val = 0 := rfl
lemma PN.ofNat_val (n : Nat) : (PN.ofNat n).val = (n : ℤ) := by simp [PN.ofNat, PN.val]
lemma PN.ofNegNat_val (n : Nat) : (PN.ofNegNat n).val = -(n : ℤ) := by simp [PN.ofNegNat, PN.val]
lemma PN.add_val (a b : PN) : (a.add b).val = a.val + b.val := by simp [PN.add, PN.val]; ring
lemma PN.sub_val (a b : PN) : (a.sub b).val = a.val - b.val := by simp [PN.sub, PN.val]; ring
lemma PN.negate_val (a : PN) : a.negate.val = -a.val := by simp [PN.negate, PN.val]
lemma PN.mulNat_val (k : Nat) (a : PN) : (a.mulNat k).val = (k : ℤ) * a.val := by simp [PN.mulNat, PN.val]; ring
lemma PN.mul_val (a b : PN) : (a.mul b).val = a.val * b.val := by simp [PN.mul, PN.val]; ring

lemma PN.val_eq_of_eqb {a b : PN} (h : a.eqb b = true) : a.val = b.val := by
  simp only [PN.eqb, Nat.beq_eq] at h
  have hq : (a.pos : ℤ) + (b.neg : ℤ) = (b.pos : ℤ) + (a.neg : ℤ) := by exact_mod_cast h
  simp only [PN.val]; linarith

lemma PN.val_le_of_leb {a b : PN} (h : a.leb b = true) : a.val ≤ b.val := by
  have hle := le_of_ble h
  have hq : (a.pos : ℤ) + (b.neg : ℤ) ≤ (b.pos : ℤ) + (a.neg : ℤ) := by exact_mod_cast hle
  simp only [PN.val]; linarith

lemma PN.val_pos_of_lt {a : PN} (h : a.neg < a.pos) : 0 < a.val := by
  have hq : (a.neg : ℤ) < (a.pos : ℤ) := by exact_mod_cast h
  simp only [PN.val]; linarith

lemma pnSumList_val (l : List PN) : (pnSumList l).val = (l.map PN.val).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [pnSumList, PN.add_val, ih, List.map_cons, List.sum_cons]

def matFromSq {d : ℕ} (sq : List (Fin d → ℤ)) (i j : Fin d) : ℤ :=
  (sq.map fun v => v i * v j).sum

lemma matFromSq_symm {d : ℕ} (sq : List (Fin d → ℤ)) (i j : Fin d) :
    matFromSq sq i j = matFromSq sq j i := by
  dsimp only [matFromSq]; congr 1
  exact List.map_congr_left fun _ _ => mul_comm _ _

lemma matFromSqPN_val {d : ℕ} (sq : List (Nat → PN)) (i j : Fin d) :
    (matFromSqPN sq i.1 j.1).val = matFromSq (sq.map fun v (k : Fin d) => (v k.1).val) i j := by
  dsimp only [matFromSqPN, matFromSq]
  rw [pnSumList_val, List.map_map, List.map_map]; congr 1
  exact List.map_congr_left fun _ _ => PN.mul_val _ _

lemma sum_list_map_mul_nonneg {α : Type*} [Fintype α] {d : ℕ} (sq : List (Fin d → ℤ))
    (fl : α → Fin d) :
    0 ≤ ∑ x : α, ∑ y : α, matFromSq sq (fl x) (fl y) := by
  induction sq with
  | nil => simp [matFromSq]
  | cons u us ih =>
    have hstep : ∀ x y : α, matFromSq (u :: us) (fl x) (fl y) =
        u (fl x) * u (fl y) + matFromSq us (fl x) (fl y) := fun _ _ => rfl
    simp_rw [hstep, Finset.sum_add_distrib]
    have hsq : ∑ x : α, ∑ y : α, u (fl x) * u (fl y) = (∑ x : α, u (fl x)) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    rw [hsq]; exact add_nonneg (sq_nonneg _) ih

/-! ### Exact Extension Indexers (`fR1`, `fR3Pair`, `mask5`) & Symmetry Lemmas -/

def fR1 (b0 b1 b2 b3 b4 b5 : Bool) : Fin 12 :=
  ⟨fR1N b0 b1 b2 b3 b4 b5,
    lt_of_blt (List.all_eq_true.mp t_fR1_lt (pack6N b0 b1 b2 b3 b4 b5)
      (List.mem_range.mpr (pack6N_lt b0 b1 b2 b3 b4 b5)))⟩

lemma fR1_s1 (b0 b1 b2 b3 b4 b5 : Bool) : fR1 b0 b2 b1 b4 b3 b5 = fR1 b0 b1 b2 b3 b4 b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
lemma fR1_s2 (b0 b1 b2 b3 b4 b5 : Bool) : fR1 b1 b0 b2 b3 b5 b4 = fR1 b0 b1 b2 b3 b4 b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
lemma fR1_s3 (b0 b1 b2 b3 b4 b5 : Bool) : fR1 b1 b2 b0 b5 b3 b4 = fR1 b0 b1 b2 b3 b4 b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
lemma fR1_s4 (b0 b1 b2 b3 b4 b5 : Bool) : fR1 b2 b0 b1 b4 b5 b3 = fR1 b0 b1 b2 b3 b4 b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
lemma fR1_s5 (b0 b1 b2 b3 b4 b5 : Bool) : fR1 b2 b1 b0 b5 b4 b3 = fR1 b0 b1 b2 b3 b4 b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

lemma mask3N_lt' (a0 a1 a2 : Bool) : mask3N a0 a1 a2 < 8 := by
  cases a0 <;> cases a1 <;> cases a2 <;> decide

lemma r3PairOrdN_lt (a b : Nat) (ha : a < 8) (hb : b < 8) (euv : Bool) : r3PairOrdN a b euv < 72 := by
  have h : ∀ (x y : Fin 8) (e : Bool), r3PairOrdN x.1 y.1 e < 72 := by decide
  exact h ⟨a, ha⟩ ⟨b, hb⟩ euv

lemma r3PairOrdN_comm (a b : Nat) (ha : a < 8) (hb : b < 8) (euv : Bool) :
    r3PairOrdN b a euv = r3PairOrdN a b euv := by
  have h : ∀ (x y : Fin 8) (e : Bool), r3PairOrdN y.1 x.1 e = r3PairOrdN x.1 y.1 e := by decide
  exact h ⟨a, ha⟩ ⟨b, hb⟩ euv

def fR3Pair (u0 u1 u2 v0 v1 v2 euv : Bool) : Fin 72 :=
  ⟨fR3PairN u0 u1 u2 v0 v1 v2 euv,
    r3PairOrdN_lt _ _ (mask3N_lt' u0 u1 u2) (mask3N_lt' v0 v1 v2) euv⟩

lemma fR3Pair_swapUV (u0 u1 u2 v0 v1 v2 euv : Bool) :
    fR3Pair v0 v1 v2 u0 u1 u2 euv = fR3Pair u0 u1 u2 v0 v1 v2 euv :=
  Fin.ext (r3PairOrdN_comm _ _ (mask3N_lt' u0 u1 u2) (mask3N_lt' v0 v1 v2) euv)

def permR3Pair (π : Equiv.Perm (Fin 3)) (idx : Fin 72) : Fin 72 :=
  let qi := perm3Equiv.symm π
  ⟨permR3PairP (perm3P qi.1) idx.1, by
    have h1 := List.all_eq_true.mp t_permR3Pair_lt qi.1 (List.mem_range.mpr qi.2)
    exact lt_of_blt (List.all_eq_true.mp h1 idx.1 (List.mem_range.mpr idx.2))⟩

lemma permR3Pair_perm3 (qi : Fin 6) (idx : Fin 72) :
    (permR3Pair (perm3 qi) idx).1 = permR3PairP (perm3P qi.1) idx.1 := by
  have h : perm3Equiv.symm (perm3 qi) = qi := perm3Equiv.symm_apply_apply qi
  dsimp only [permR3Pair]; rw [h]

lemma fR3Pair_perm (π : Equiv.Perm (Fin 3)) (fu fv : Fin 3 → Bool) (euv : Bool) :
    fR3Pair (fu (π 0)) (fu (π 1)) (fu (π 2)) (fv (π 0)) (fv (π 1)) (fv (π 2)) euv =
      permR3Pair π (fR3Pair (fu 0) (fu 1) (fu 2) (fv 0) (fv 1) (fv 2) euv) := by
  obtain ⟨qi, rfl⟩ := perm3Equiv.surjective π
  apply Fin.ext
  change fR3PairN (fu (perm3 qi 0)) (fu (perm3 qi 1)) (fu (perm3 qi 2))
    (fv (perm3 qi 0)) (fv (perm3 qi 1)) (fv (perm3 qi 2)) euv =
    (permR3Pair (perm3 qi) (fR3Pair (fu 0) (fu 1) (fu 2) (fv 0) (fv 1) (fv 2) euv)).1
  rw [permR3Pair_perm3]
  have hfu : ∀ i : Fin 3, fu i = (match i.1 with | 0 => fu 0 | 1 => fu 1 | _ => fu 2) := fun i => by
    fin_cases i <;> rfl
  have hfv : ∀ i : Fin 3, fv i = (match i.1 with | 0 => fv 0 | 1 => fv 1 | _ => fv 2) := fun i => by
    fin_cases i <;> rfl
  rw [hfu (perm3 qi 0), hfu (perm3 qi 1), hfu (perm3 qi 2),
      hfv (perm3 qi 0), hfv (perm3 qi 1), hfv (perm3 qi 2)]
  change fR3PairN
    (match (perm3P qi.1).q0 with | 0 => fu 0 | 1 => fu 1 | _ => fu 2)
    (match (perm3P qi.1).q1 with | 0 => fu 0 | 1 => fu 1 | _ => fu 2)
    (match (perm3P qi.1).q2 with | 0 => fu 0 | 1 => fu 1 | _ => fu 2)
    (match (perm3P qi.1).q0 with | 0 => fv 0 | 1 => fv 1 | _ => fv 2)
    (match (perm3P qi.1).q1 with | 0 => fv 0 | 1 => fv 1 | _ => fv 2)
    (match (perm3P qi.1).q2 with | 0 => fv 0 | 1 => fv 1 | _ => fv 2) euv =
    permR3PairP (perm3P qi.1) (fR3PairN (fu 0) (fu 1) (fu 2) (fv 0) (fv 1) (fv 2) euv)
  generalize fu 0 = u0; generalize fu 1 = u1; generalize fu 2 = u2
  generalize fv 0 = v0; generalize fv 1 = v1; generalize fv 2 = v2
  revert qi u0 u1 u2 v0 v1 v2 euv; decide

lemma permR3Pair_mul (π τ : Equiv.Perm (Fin 3)) (idx : Fin 72) :
    permR3Pair (π * τ) idx = permR3Pair τ (permR3Pair π idx) := by
  obtain ⟨q1, rfl⟩ := perm3Equiv.surjective π
  obtain ⟨q2, rfl⟩ := perm3Equiv.surjective τ
  obtain ⟨q12, h12⟩ := perm3Equiv.surjective (perm3Equiv q1 * perm3Equiv q2)
  have hmul_idx : ∀ (a b c : Fin 6),
      (∀ i : Fin 3, (perm3P a.1).apply ((perm3P b.1).apply i.1) = (perm3P c.1).apply i.1) →
      ∀ x : Fin 72, permR3PairP (perm3P c.1) x.1 = permR3PairP (perm3P b.1) (permR3PairP (perm3P a.1) x.1) := by
    decide
  apply Fin.ext
  change (permR3Pair (perm3Equiv q1 * perm3Equiv q2) idx).1 =
    (permR3Pair (perm3 q2) (permR3Pair (perm3 q1) idx)).1
  rw [← h12]
  change (permR3Pair (perm3 q12) idx).1 = _
  rw [permR3Pair_perm3, permR3Pair_perm3, permR3Pair_perm3]
  refine hmul_idx q1 q2 q12 (fun i => ?_) idx
  have hi := congrArg (fun σ : Equiv.Perm (Fin 3) => (σ i).1) h12
  exact hi.symm

lemma mask5N_lt' (a0 a1 a2 a3 a4 : Bool) : mask5N a0 a1 a2 a3 a4 < 32 := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> decide

def mask5 (a0 a1 a2 a3 a4 : Bool) : Fin 32 :=
  ⟨mask5N a0 a1 a2 a3 a4, mask5N_lt' a0 a1 a2 a3 a4⟩

def permMask5 (π : Equiv.Perm (Fin 5)) (m : Fin 32) : Fin 32 :=
  mask5 (bit5 m.1 (π 0).1) (bit5 m.1 (π 1).1) (bit5 m.1 (π 2).1) (bit5 m.1 (π 3).1) (bit5 m.1 (π 4).1)

lemma permMask5_val (π : Equiv.Perm (Fin 5)) (m : Fin 32) :
    (permMask5 π m).1 = permMask5P (Perm5.ofEquiv π) m.1 := rfl

lemma mask5_perm (π : Equiv.Perm (Fin 5)) (f : Fin 5 → Bool) :
    mask5 (f (π 0)) (f (π 1)) (f (π 2)) (f (π 3)) (f (π 4)) =
      permMask5 π (mask5 (f 0) (f 1) (f 2) (f 3) (f 4)) := by
  have hb : ∀ (a0 a1 a2 a3 a4 : Bool) (i : Fin 5),
      bit5 (mask5N a0 a1 a2 a3 a4) i.1 =
        (match i.1 with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4) := by
    intro a0 a1 a2 a3 a4 i
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> fin_cases i <;> decide
  have hf : ∀ j : Fin 5, f (π j) = bit5 (mask5N (f 0) (f 1) (f 2) (f 3) (f 4)) (π j).1 := fun j => by
    have h1 := hb (f 0) (f 1) (f 2) (f 3) (f 4) (π j)
    generalize π j = u at h1 ⊢
    fin_cases u <;> simpa using h1.symm
  dsimp only [permMask5, mask5]
  rw [hf 0, hf 1, hf 2, hf 3, hf 4]

lemma mask5_bits (m : Fin 32) :
    mask5 (bit5 m.1 0) (bit5 m.1 1) (bit5 m.1 2) (bit5 m.1 3) (bit5 m.1 4) = m := by
  fin_cases m <;> decide

lemma permMask5_mul (π τ : Equiv.Perm (Fin 5)) (m : Fin 32) :
    permMask5 (π * τ) m = permMask5 τ (permMask5 π m) := by
  let f : Fin 5 → Bool := fun i => bit5 m.1 i.1
  have hm : mask5 (f 0) (f 1) (f 2) (f 3) (f 4) = m := mask5_bits m
  conv_lhs => rw [← hm, ← mask5_perm]
  conv_rhs => rw [← hm, ← mask5_perm]
  rw [← mask5_perm τ (fun i => f (π i))]; rfl

/-! ### Sum-of-Squares Non-Negativity & Coset Reductions for All 18 PSD Blocks (`R1`, `R3`, `R5`) -/

def rawR1 (W : Fin 12 → Fin 12 → ℤ) (g : Graph7) : ℤ :=
  W (fR1 g.e01 g.e02 g.e03 g.e12 g.e13 g.e23) (fR1 g.e04 g.e05 g.e06 g.e45 g.e46 g.e56)

def rawR3 (b : Fin 3) (W : Fin 72 → Fin 72 → ℤ) (g : Graph7) : ℤ :=
  if root3Of g = root3Target b then
    W (fR3Pair g.e03 g.e13 g.e23 g.e04 g.e14 g.e24 g.e34)
      (fR3Pair g.e05 g.e15 g.e25 g.e06 g.e16 g.e26 g.e56)
  else 0

def rawR5 (b : Fin 14) (W : Fin 32 → Fin 32 → ℤ) (g : Graph7) : ℤ :=
  if root5Of g = root5Target b then
    W (mask5 g.e05 g.e15 g.e25 g.e35 g.e45) (mask5 g.e06 g.e16 g.e26 g.e36 g.e46)
  else 0

def equivFin7R1 (V : Type*) : (V × (V × V × V) × (V × V × V)) ≃ (Fin 7 → V) where
  toFun x i := match i.1 with
    | 0 => x.1
    | 1 => x.2.1.1 | 2 => x.2.1.2.1 | 3 => x.2.1.2.2
    | 4 => x.2.2.1 | 5 => x.2.2.2.1 | _ => x.2.2.2.2
  invFun v := (v 0, (v 1, v 2, v 3), (v 4, v 5, v 6))
  left_inv := fun ⟨_, ⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl
  right_inv v := by funext i; fin_cases i <;> rfl

def equivFin7R3 (V : Type*) : ((V × V × V) × (V × V) × (V × V)) ≃ (Fin 7 → V) where
  toFun x i := match i.1 with
    | 0 => x.1.1 | 1 => x.1.2.1 | 2 => x.1.2.2
    | 3 => x.2.1.1 | 4 => x.2.1.2 | 5 => x.2.2.1 | _ => x.2.2.2
  invFun v := ((v 0, v 1, v 2), (v 3, v 4), (v 5, v 6))
  left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv v := by funext i; fin_cases i <;> rfl

def equivFin7R5 (V : Type*) : ((V × V × V × V × V) × V × V) ≃ (Fin 7 → V) where
  toFun x i := match i.1 with
    | 0 => x.1.1 | 1 => x.1.2.1 | 2 => x.1.2.2.1 | 3 => x.1.2.2.2.1 | 4 => x.1.2.2.2.2
    | 5 => x.2.1 | _ => x.2.2
  invFun v := ((v 0, v 1, v 2, v 3, v 4), v 5, v 6)
  left_inv := fun ⟨⟨_, _, _, _, _⟩, _, _⟩ => rfl
  right_inv v := by funext i; fin_cases i <;> rfl

lemma sum_rawR1_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (sq : List (Fin 12 → ℤ)) :
    0 ≤ ∑ v : Fin 7 → V, rawR1 (matFromSq sq) (graph7Of G v) := by
  rw [← Fintype.sum_equiv (equivFin7R1 V) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_nonneg fun v0 _ => ?_
  rw [Fintype.sum_prod_type]
  simpa [rawR1, graph7Of, equivFin7R1] using
    sum_list_map_mul_nonneg sq (fun t : V × V × V =>
      fR1 (decide (G.Adj v0 t.1)) (decide (G.Adj v0 t.2.1)) (decide (G.Adj v0 t.2.2))
          (decide (G.Adj t.1 t.2.1)) (decide (G.Adj t.1 t.2.2)) (decide (G.Adj t.2.1 t.2.2)))

lemma sum_rawR3_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : Fin 3) (sq : List (Fin 72 → ℤ)) :
    0 ≤ ∑ v : Fin 7 → V, rawR3 b (matFromSq sq) (graph7Of G v) := by
  rw [← Fintype.sum_equiv (equivFin7R3 V) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_nonneg fun r _ => ?_
  rw [Fintype.sum_prod_type]
  let rt : Root3 := ⟨decide (G.Adj r.1 r.2.1), decide (G.Adj r.1 r.2.2), decide (G.Adj r.2.1 r.2.2)⟩
  by_cases h : rt = root3Target b
  · simpa [rawR3, root3Of, graph7Of, equivFin7R3, rt, h] using
      sum_list_map_mul_nonneg sq (fun p : V × V =>
        fR3Pair (decide (G.Adj r.1 p.1)) (decide (G.Adj r.2.1 p.1)) (decide (G.Adj r.2.2 p.1))
                (decide (G.Adj r.1 p.2)) (decide (G.Adj r.2.1 p.2)) (decide (G.Adj r.2.2 p.2))
                (decide (G.Adj p.1 p.2)))
  · simp [rawR3, root3Of, graph7Of, equivFin7R3, rt, h]

lemma sum_rawR5_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : Fin 14) (sq : List (Fin 32 → ℤ)) :
    0 ≤ ∑ v : Fin 7 → V, rawR5 b (matFromSq sq) (graph7Of G v) := by
  rw [← Fintype.sum_equiv (equivFin7R5 V) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_nonneg fun r _ => ?_
  rw [Fintype.sum_prod_type]
  let rt : Root5 := ⟨decide (G.Adj r.1 r.2.1), decide (G.Adj r.1 r.2.2.1),
    decide (G.Adj r.1 r.2.2.2.1), decide (G.Adj r.1 r.2.2.2.2),
    decide (G.Adj r.2.1 r.2.2.1), decide (G.Adj r.2.1 r.2.2.2.1), decide (G.Adj r.2.1 r.2.2.2.2),
    decide (G.Adj r.2.2.1 r.2.2.2.1), decide (G.Adj r.2.2.1 r.2.2.2.2), decide (G.Adj r.2.2.2.1 r.2.2.2.2)⟩
  by_cases h : rt = root5Target b
  · simpa [rawR5, root5Of, graph7Of, equivFin7R5, rt, h] using
      sum_list_map_mul_nonneg sq (fun x : V =>
        mask5 (decide (G.Adj r.1 x)) (decide (G.Adj r.2.1 x)) (decide (G.Adj r.2.2.1 x))
              (decide (G.Adj r.2.2.2.1 x)) (decide (G.Adj r.2.2.2.2 x)))
  · simp [rawR5, root5Of, graph7Of, equivFin7R5, rt, h]

/-! ### Exact `sym7` Reductions for `R1` (`70`), `R3` & `S3Cut` (`105`), `R5` & `Win5/Deg6/R5Cut` (`21`) -/

private lemma permH72P_decomp (h : Fin 72) :
    let p := permH72P h.1
    p.p0 = 0 ∧
    ((∃ q1 q2 : Fin 6,
        p.p1 = 1 + (perm3P q1.1).q0 ∧ p.p2 = 1 + (perm3P q1.1).q1 ∧ p.p3 = 1 + (perm3P q1.1).q2 ∧
        p.p4 = 4 + (perm3P q2.1).q0 ∧ p.p5 = 4 + (perm3P q2.1).q1 ∧ p.p6 = 4 + (perm3P q2.1).q2) ∨
     (∃ q1 q2 : Fin 6,
        p.p1 = 4 + (perm3P q1.1).q0 ∧ p.p2 = 4 + (perm3P q1.1).q1 ∧ p.p3 = 4 + (perm3P q1.1).q2 ∧
        p.p4 = 1 + (perm3P q2.1).q0 ∧ p.p5 = 1 + (perm3P q2.1).q1 ∧ p.p6 = 1 + (perm3P q2.1).q2)) := by
  revert h; decide

private lemma perm3P_vals :
    perm3P 0 = ⟨0, 1, 2⟩ ∧ perm3P 1 = ⟨0, 2, 1⟩ ∧ perm3P 2 = ⟨1, 0, 2⟩ ∧
    perm3P 3 = ⟨1, 2, 0⟩ ∧ perm3P 4 = ⟨2, 0, 1⟩ ∧ perm3P 5 = ⟨2, 1, 0⟩ := by decide

private lemma fR1_block1 (q : Fin 6) (g : Graph7) :
    let a := 1 + (perm3P q.1).q0; let b := 1 + (perm3P q.1).q1; let c := 1 + (perm3P q.1).q2
    fR1 (adj7N g 0 a) (adj7N g 0 b) (adj7N g 0 c) (adj7N g a b) (adj7N g a c) (adj7N g b c) =
      fR1 g.e01 g.e02 g.e03 g.e12 g.e13 g.e23 := by
  rcases perm3P_vals with ⟨h0, h1, h2, h3, h4, h5⟩
  fin_cases q
  · dsimp only; rw [h0]; rfl
  · dsimp only; rw [h1]; exact fR1_s1 ..
  · dsimp only; rw [h2]; exact fR1_s2 ..
  · dsimp only; rw [h3]; exact fR1_s3 ..
  · dsimp only; rw [h4]; exact fR1_s4 ..
  · dsimp only; rw [h5]; exact fR1_s5 ..

private lemma fR1_block2 (q : Fin 6) (g : Graph7) :
    let a := 4 + (perm3P q.1).q0; let b := 4 + (perm3P q.1).q1; let c := 4 + (perm3P q.1).q2
    fR1 (adj7N g 0 a) (adj7N g 0 b) (adj7N g 0 c) (adj7N g a b) (adj7N g a c) (adj7N g b c) =
      fR1 g.e04 g.e05 g.e06 g.e45 g.e46 g.e56 := by
  rcases perm3P_vals with ⟨h0, h1, h2, h3, h4, h5⟩
  fin_cases q
  · dsimp only; rw [h0]; rfl
  · dsimp only; rw [h1]; exact fR1_s1 ..
  · dsimp only; rw [h2]; exact fR1_s2 ..
  · dsimp only; rw [h3]; exact fR1_s3 ..
  · dsimp only; rw [h4]; exact fR1_s4 ..
  · dsimp only; rw [h5]; exact fR1_s5 ..

lemma rawR1_permH72 (W : Fin 12 → Fin 12 → ℤ) (hsym : ∀ i j, W i j = W j i)
    (h : Fin 72) (g : Graph7) :
    rawR1 W (permGraph7 (permH72 h) g) = rawR1 W g := by
  dsimp only [permH72]; rw [permGraph7_toEquiv]
  rcases permH72P_decomp h with ⟨hp0, ⟨q1, q2, h1, h2, h3, h4, h5, h6⟩ | ⟨q1, q2, h1, h2, h3, h4, h5, h6⟩⟩
  · dsimp only [rawR1, permGraph7P]
    rw [hp0, h1, h2, h3, h4, h5, h6, fR1_block1 q1 g, fR1_block2 q2 g]
  · dsimp only [rawR1, permGraph7P]
    rw [hp0, h1, h2, h3, h4, h5, h6, fR1_block2 q1 g, fR1_block1 q2 g, hsym]

lemma sym7_rawR1_eq (W : Fin 12 → Fin 12 → ℤ) (hsym : ∀ i j, W i j = W j i) (g : Graph7) :
    sym7 (rawR1 W) g = 72 * ∑ k : Fin 70, rawR1 W (permGraph7 (perm70 k) g) := by
  dsimp only [sym7]
  rw [sum_perm7_eq_sum70, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hinner : ∀ h : Fin 72, rawR1 W (permGraph7 (perm70 k * permH72 h) g) =
      rawR1 W (permGraph7 (perm70 k) g) := fun h => by
    rw [← permGraph7_mul, rawR1_permH72 W hsym h]
  simp_rw [hinner]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

def symAutR3 (b : Fin 3) (W : Fin 72 → Fin 72 → ℤ) (i j : Fin 72) : ℤ :=
  ((autR3List b).map fun π => W (permR3Pair π i) (permR3Pair π j)).sum

lemma symAutR3_symm (b : Fin 3) (W : Fin 72 → Fin 72 → ℤ) (hsym : ∀ i j, W i j = W j i) (i j : Fin 72) :
    symAutR3 b W i j = symAutR3 b W j i := by
  dsimp only [symAutR3]; congr 1
  exact List.map_congr_left fun _ _ => hsym _ _

private lemma permH8P_vals :
    permH8P 0 = ⟨0, 1, 2, 3, 4, 5, 6⟩ ∧
    permH8P 1 = ⟨0, 1, 2, 5, 6, 3, 4⟩ ∧
    permH8P 2 = ⟨0, 1, 2, 3, 4, 6, 5⟩ ∧
    permH8P 3 = ⟨0, 1, 2, 6, 5, 3, 4⟩ ∧
    permH8P 4 = ⟨0, 1, 2, 4, 3, 5, 6⟩ ∧
    permH8P 5 = ⟨0, 1, 2, 5, 6, 4, 3⟩ ∧
    permH8P 6 = ⟨0, 1, 2, 4, 3, 6, 5⟩ ∧
    permH8P 7 = ⟨0, 1, 2, 6, 5, 4, 3⟩ := by decide

lemma rawR3_permH8 (b : Fin 3) (W : Fin 72 → Fin 72 → ℤ) (hsym : ∀ i j, W i j = W j i)
    (h : Fin 8) (g : Graph7) :
    rawR3 b W (permGraph7 (permH8 h) g) = rawR3 b W g := by
  dsimp only [permH8]; rw [permGraph7_toEquiv]
  rcases permH8P_vals with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have hsw34 := fR3Pair_swapUV g.e03 g.e13 g.e23 g.e04 g.e14 g.e24 g.e34
  have hsw56 := fR3Pair_swapUV g.e05 g.e15 g.e25 g.e06 g.e16 g.e26 g.e56
  let i34 := fR3Pair g.e03 g.e13 g.e23 g.e04 g.e14 g.e24 g.e34
  let i43 := fR3Pair g.e04 g.e14 g.e24 g.e03 g.e13 g.e23 g.e34
  let i56 := fR3Pair g.e05 g.e15 g.e25 g.e06 g.e16 g.e26 g.e56
  let i65 := fR3Pair g.e06 g.e16 g.e26 g.e05 g.e15 g.e25 g.e56
  have hite : ∀ (x y : Fin 72),
      (if (Root3.mk g.e01 g.e02 g.e12) = root3Target b then W y x else 0) =
      (if (Root3.mk g.e01 g.e02 g.e12) = root3Target b then W x y else 0) := fun x y => by
    by_cases hr : (Root3.mk g.e01 g.e02 g.e12) = root3Target b <;> simp [hr, hsym]
  fin_cases h
  · dsimp only; rw [h0]; rfl
  · dsimp only; rw [h1]; exact hite i34 i56
  · dsimp only; rw [h2]
    change (if Root3.mk g.e01 g.e02 g.e12 = root3Target b then W i34 i65 else 0) =
           (if Root3.mk g.e01 g.e02 g.e12 = root3Target b then W i34 i56 else 0)
    dsimp only [i65, i56]; rw [hsw56]
  · dsimp only; rw [h3]
    change (if Root3.mk g.e01 g.e02 g.e12 = root3Target b then W i65 i34 else 0) =
           (if Root3.mk g.e01 g.e02 g.e12 = root3Target b then W i34 i56 else 0)
    dsimp only [i65]; rw [hsw56]; exact hite i34 i56
  · dsimp only; rw [h4]
    change (if Root3.mk g.e01 g.e02 g.e12 = root3Target b then W i43 i56 else 0) =
           (if Root3.mk g.e01 g.e02 g.e12 = root3Target b then W i34 i56 else 0)
    dsimp only [i43, i34]; rw [hsw34]
  · dsimp only; rw [h5]
    change (if Root3.mk g.e01 g.e02 g.e12 = root3Target b then W i56 i43 else 0) =
           (if Root3.mk g.e01 g.e02 g.e12 = root3Target b then W i34 i56 else 0)
    dsimp only [i43]; rw [hsw34]; exact hite i34 i56
  · dsimp only; rw [h6]
    change (if Root3.mk g.e01 g.e02 g.e12 = root3Target b then W i43 i65 else 0) =
           (if Root3.mk g.e01 g.e02 g.e12 = root3Target b then W i34 i56 else 0)
    dsimp only [i43, i65, i34, i56]; rw [hsw34, hsw56]
  · dsimp only; rw [h7]
    change (if Root3.mk g.e01 g.e02 g.e12 = root3Target b then W i65 i43 else 0) =
           (if Root3.mk g.e01 g.e02 g.e12 = root3Target b then W i34 i56 else 0)
    dsimp only [i43, i65]; rw [hsw34, hsw56]; exact hite i34 i56

lemma fR3Pair_liftPerm3_34 (q : Equiv.Perm (Fin 3)) (g : Graph7) :
    let gq := permGraph7 (liftPerm3 q) g
    fR3Pair gq.e03 gq.e13 gq.e23 gq.e04 gq.e14 gq.e24 gq.e34 =
      permR3Pair q (fR3Pair g.e03 g.e13 g.e23 g.e04 g.e14 g.e24 g.e34) := by
  let fu : Fin 3 → Bool := fun i => adj7 g ⟨i.1, by omega⟩ 3
  let fv : Fin 3 → Bool := fun i => adj7 g ⟨i.1, by omega⟩ 4
  change fR3Pair (adj7 g (liftPerm3 q 0) (liftPerm3 q 3)) (adj7 g (liftPerm3 q 1) (liftPerm3 q 3))
    (adj7 g (liftPerm3 q 2) (liftPerm3 q 3)) (adj7 g (liftPerm3 q 0) (liftPerm3 q 4))
    (adj7 g (liftPerm3 q 1) (liftPerm3 q 4)) (adj7 g (liftPerm3 q 2) (liftPerm3 q 4))
    (adj7 g (liftPerm3 q 3) (liftPerm3 q 4)) = _
  have hfix3 : liftPerm3 q 3 = 3 := rfl
  have hfix4 : liftPerm3 q 4 = 4 := rfl
  rw [hfix3, hfix4]
  simpa [fu, fv, liftPerm3, adj7, adj7N] using fR3Pair_perm q fu fv g.e34

lemma fR3Pair_liftPerm3_56 (q : Equiv.Perm (Fin 3)) (g : Graph7) :
    let gq := permGraph7 (liftPerm3 q) g
    fR3Pair gq.e05 gq.e15 gq.e25 gq.e06 gq.e16 gq.e26 gq.e56 =
      permR3Pair q (fR3Pair g.e05 g.e15 g.e25 g.e06 g.e16 g.e26 g.e56) := by
  let fu : Fin 3 → Bool := fun i => adj7 g ⟨i.1, by omega⟩ 5
  let fv : Fin 3 → Bool := fun i => adj7 g ⟨i.1, by omega⟩ 6
  have hfix5 : liftPerm3 q 5 = 5 := rfl
  have hfix6 : liftPerm3 q 6 = 6 := rfl
  change fR3Pair (adj7 g (liftPerm3 q 0) (liftPerm3 q 5)) (adj7 g (liftPerm3 q 1) (liftPerm3 q 5))
    (adj7 g (liftPerm3 q 2) (liftPerm3 q 5)) (adj7 g (liftPerm3 q 0) (liftPerm3 q 6))
    (adj7 g (liftPerm3 q 1) (liftPerm3 q 6)) (adj7 g (liftPerm3 q 2) (liftPerm3 q 6))
    (adj7 g (liftPerm3 q 5) (liftPerm3 q 6)) = _
  rw [hfix5, hfix6]
  simpa [fu, fv, liftPerm3, adj7, adj7N] using fR3Pair_perm q fu fv g.e56

lemma sum_perm3_rawR3_eq (b : Fin 3) (W : Fin 72 → Fin 72 → ℤ) (g : Graph7)
    (hr : isTFR3 (root3Of g) = true) :
    ∑ q : Equiv.Perm (Fin 3), rawR3 b W (permGraph7 (liftPerm3 q) g) =
      if b = canonR3Type (root3Of g) then
        let g0 := permGraph7 (liftPerm3 (canonR3Perm (root3Of g))) g
        symAutR3 b W
          (fR3Pair g0.e03 g0.e13 g0.e23 g0.e04 g0.e14 g0.e24 g0.e34)
          (fR3Pair g0.e05 g0.e15 g0.e25 g0.e06 g0.e16 g0.e26 g0.e56)
      else 0 := by
  have hrew : ∀ q : Equiv.Perm (Fin 3), rawR3 b W (permGraph7 (liftPerm3 q) g) =
      if permRoot3 q (root3Of g) = root3Target b then
        W (permR3Pair q (fR3Pair g.e03 g.e13 g.e23 g.e04 g.e14 g.e24 g.e34))
          (permR3Pair q (fR3Pair g.e05 g.e15 g.e25 g.e06 g.e16 g.e26 g.e56))
      else 0 := fun q => by
    dsimp only [rawR3]
    rw [root3Of_permGraph7_lift3, fR3Pair_liftPerm3_34, fR3Pair_liftPerm3_56]
  simp_rw [hrew, ← Finset.sum_filter, filter_permRoot3_eq (root3Of g) hr b]
  by_cases hb : b = canonR3Type (root3Of g)
  · subst hb
    simp only [↓reduceIte]
    have hnd : ((autR3List (canonR3Type (root3Of g))).map fun π => canonR3Perm (root3Of g) * π).Nodup :=
      (autR3List_nodup _).map fun _ _ h => mul_left_cancel h
    rw [List.sum_toFinset _ hnd, List.map_map]
    dsimp only [symAutR3]
    rw [fR3Pair_liftPerm3_34, fR3Pair_liftPerm3_56]
    congr 1
    exact List.map_congr_left fun π _ => by
      dsimp only [Function.comp]; rw [permR3Pair_mul, permR3Pair_mul]
  · simp [hb]

lemma sym7_rawR3_eq (b : Fin 3) (W : Fin 72 → Fin 72 → ℤ) (hsym : ∀ i j, W i j = W j i)
    (g : Graph7) (htf : isTF7 g = true) :
    sym7 (rawR3 b W) g = 8 * ∑ k : Fin 105,
      let gk := permGraph7 (perm105 k) g
      if b = canonR3Type (root3Of gk) then
        let g0 := permGraph7 (liftPerm3 (canonR3Perm (root3Of gk))) gk
        symAutR3 b W
          (fR3Pair g0.e03 g0.e13 g0.e23 g0.e04 g0.e14 g0.e24 g0.e34)
          (fR3Pair g0.e05 g0.e15 g0.e25 g0.e06 g0.e16 g0.e26 g0.e56)
      else 0 := by
  dsimp only [sym7]
  rw [sum_perm7_eq_sum105, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have htf_k : isTF7 (permGraph7 (perm105 k) g) = true := by
    rw [isTF7_iff] at htf ⊢
    intro i j l ⟨h1, h2, h3⟩
    rw [adj7_permGraph7] at h1 h2 h3
    exact htf _ _ _ ⟨h1, h2, h3⟩
  have hh : ∀ (q : Equiv.Perm (Fin 3)) (h : Fin 8),
      rawR3 b W (permGraph7 (perm105 k * liftPerm3 q * permH8 h) g) =
        rawR3 b W (permGraph7 (liftPerm3 q) (permGraph7 (perm105 k) g)) := fun q h => by
    rw [← permGraph7_mul, rawR3_permH8 b W hsym h, ← permGraph7_mul]
  simp_rw [hh, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Nat.cast_ofNat, sum_perm3_rawR3_eq b W _ (isTFR3_of_isTF7 _ htf_k)]

def symAutR5 (b : Fin 14) (W : Fin 32 → Fin 32 → ℤ) (i j : Fin 32) : ℤ :=
  ((autR5List b).map fun π => W (permMask5 π i) (permMask5 π j)).sum

lemma symAutR5_symm (b : Fin 14) (W : Fin 32 → Fin 32 → ℤ) (hsym : ∀ i j, W i j = W j i) (i j : Fin 32) :
    symAutR5 b W i j = symAutR5 b W j i := by
  dsimp only [symAutR5]; congr 1
  exact List.map_congr_left fun _ _ => hsym _ _

lemma permGraph7_swap56 (g : Graph7) :
    permGraph7 (Equiv.swap (5 : Fin 7) 6) g =
      ⟨g.e01, g.e02, g.e03, g.e04, g.e06, g.e05,
       g.e12, g.e13, g.e14, g.e16, g.e15,
       g.e23, g.e24, g.e26, g.e25,
       g.e34, g.e36, g.e35,
       g.e46, g.e45,
       g.e56⟩ := by
  have h0 : Equiv.swap (5 : Fin 7) 6 0 = 0 := by decide
  have h1 : Equiv.swap (5 : Fin 7) 6 1 = 1 := by decide
  have h2 : Equiv.swap (5 : Fin 7) 6 2 = 2 := by decide
  have h3 : Equiv.swap (5 : Fin 7) 6 3 = 3 := by decide
  have h4 : Equiv.swap (5 : Fin 7) 6 4 = 4 := by decide
  have h5 : Equiv.swap (5 : Fin 7) 6 5 = 6 := by decide
  have h6 : Equiv.swap (5 : Fin 7) 6 6 = 5 := by decide
  dsimp only [permGraph7]
  rw [h0, h1, h2, h3, h4, h5, h6]
  rfl

lemma rawR5_swap56 (b : Fin 14) (W : Fin 32 → Fin 32 → ℤ) (hsym : ∀ i j, W i j = W j i)
    (sw : Bool) (g : Graph7) :
    rawR5 b W (permGraph7 (swap56 sw) g) = rawR5 b W g := by
  cases sw
  · simp [swap56, permGraph7_one]
  · change rawR5 b W (permGraph7 (Equiv.swap (5 : Fin 7) 6) g) = rawR5 b W g
    rw [permGraph7_swap56]; dsimp only [rawR5, root5Of]
    by_cases hr : (Root5.mk g.e01 g.e02 g.e03 g.e04 g.e12 g.e13 g.e14 g.e23 g.e24 g.e34) = root5Target b <;>
      simp [hr, hsym]

lemma mask5_liftPerm5_5 (q : Equiv.Perm (Fin 5)) (g : Graph7) :
    let gq := permGraph7 (liftPerm5 q) g
    mask5 gq.e05 gq.e15 gq.e25 gq.e35 gq.e45 = permMask5 q (mask5 g.e05 g.e15 g.e25 g.e35 g.e45) := by
  let f : Fin 5 → Bool := fun i => adj7 g ⟨i.1, by omega⟩ 5
  have hfix : liftPerm5 q 5 = 5 := rfl
  change mask5 (adj7 g (liftPerm5 q 0) (liftPerm5 q 5)) (adj7 g (liftPerm5 q 1) (liftPerm5 q 5))
    (adj7 g (liftPerm5 q 2) (liftPerm5 q 5)) (adj7 g (liftPerm5 q 3) (liftPerm5 q 5))
    (adj7 g (liftPerm5 q 4) (liftPerm5 q 5)) = _
  rw [hfix]; simpa [f, liftPerm5, adj7, adj7N] using mask5_perm q f

lemma mask5_liftPerm5_6 (q : Equiv.Perm (Fin 5)) (g : Graph7) :
    let gq := permGraph7 (liftPerm5 q) g
    mask5 gq.e06 gq.e16 gq.e26 gq.e36 gq.e46 = permMask5 q (mask5 g.e06 g.e16 g.e26 g.e36 g.e46) := by
  let f : Fin 5 → Bool := fun i => adj7 g ⟨i.1, by omega⟩ 6
  have hfix : liftPerm5 q 6 = 6 := rfl
  change mask5 (adj7 g (liftPerm5 q 0) (liftPerm5 q 6)) (adj7 g (liftPerm5 q 1) (liftPerm5 q 6))
    (adj7 g (liftPerm5 q 2) (liftPerm5 q 6)) (adj7 g (liftPerm5 q 3) (liftPerm5 q 6))
    (adj7 g (liftPerm5 q 4) (liftPerm5 q 6)) = _
  rw [hfix]; simpa [f, liftPerm5, adj7, adj7N] using mask5_perm q f

lemma sum_perm5_rawR5_eq (b : Fin 14) (W : Fin 32 → Fin 32 → ℤ) (g : Graph7)
    (hr : isTFR5 (root5Of g) = true) :
    ∑ q : Equiv.Perm (Fin 5), rawR5 b W (permGraph7 (liftPerm5 q) g) =
      if b = canonR5Type (root5Of g) then
        let g0 := permGraph7 (liftPerm5 (canonR5Perm (root5Of g))) g
        symAutR5 b W (mask5 g0.e05 g0.e15 g0.e25 g0.e35 g0.e45) (mask5 g0.e06 g0.e16 g0.e26 g0.e36 g0.e46)
      else 0 := by
  have hrew : ∀ q : Equiv.Perm (Fin 5), rawR5 b W (permGraph7 (liftPerm5 q) g) =
      if permRoot5 q (root5Of g) = root5Target b then
        W (permMask5 q (mask5 g.e05 g.e15 g.e25 g.e35 g.e45))
          (permMask5 q (mask5 g.e06 g.e16 g.e26 g.e36 g.e46))
      else 0 := fun q => by
    dsimp only [rawR5]
    rw [root5Of_permGraph7_lift5, mask5_liftPerm5_5, mask5_liftPerm5_6]
  simp_rw [hrew, ← Finset.sum_filter, filter_permRoot5_eq (root5Of g) hr b]
  by_cases hb : b = canonR5Type (root5Of g)
  · subst hb
    simp only [↓reduceIte]
    have hnd : ((autR5List (canonR5Type (root5Of g))).map fun π => canonR5Perm (root5Of g) * π).Nodup :=
      (autR5List_nodup _).map fun _ _ h => mul_left_cancel h
    rw [List.sum_toFinset _ hnd, List.map_map]
    dsimp only [symAutR5]
    rw [mask5_liftPerm5_5, mask5_liftPerm5_6]
    congr 1
    exact List.map_congr_left fun π _ => by
      dsimp only [Function.comp]; rw [permMask5_mul, permMask5_mul]
  · simp [hb]

lemma sym7_rawR5_eq (b : Fin 14) (W : Fin 32 → Fin 32 → ℤ) (hsym : ∀ i j, W i j = W j i)
    (g : Graph7) (htf : isTF7 g = true) :
    sym7 (rawR5 b W) g = 2 * ∑ k : Fin 21,
      let gk := permGraph7 (perm21 k) g
      if b = canonR5Type (root5Of gk) then
        let g0 := permGraph7 (liftPerm5 (canonR5Perm (root5Of gk))) gk
        symAutR5 b W (mask5 g0.e05 g0.e15 g0.e25 g0.e35 g0.e45) (mask5 g0.e06 g0.e16 g0.e26 g0.e36 g0.e46)
      else 0 := by
  dsimp only [sym7]
  rw [sum_perm7_eq_sum21, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have htf_k : isTF7 (permGraph7 (perm21 k) g) = true := by
    rw [isTF7_iff] at htf ⊢
    intro i j l ⟨h1, h2, h3⟩
    rw [adj7_permGraph7] at h1 h2 h3
    exact htf _ _ _ ⟨h1, h2, h3⟩
  have hsw : ∀ (q : Equiv.Perm (Fin 5)) (sw : Bool),
      rawR5 b W (permGraph7 (perm21 k * liftPerm5 q * swap56 sw) g) =
        rawR5 b W (permGraph7 (liftPerm5 q) (permGraph7 (perm21 k) g)) := fun q sw => by
    rw [← permGraph7_mul, rawR5_swap56 b W hsym sw, ← permGraph7_mul]
  simp_rw [hsw, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Nat.cast_ofNat, sum_perm5_rawR5_eq b W _ (isTFR5_of_isTF7 _ htf_k)]

/-! ### Reusable 2-Vertex Subset Expectation Lemmas on `V × V` -/

section SubsetPairSums

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma sum_univ_ind (U : Finset V) :
    (∑ x : V, if x ∈ U then (1 : ℚ) else 0) = (U.card : ℚ) := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp

lemma sum_pair_e56 :
    (∑ x : V, ∑ y : V, if G.Adj x y then (1 : ℚ) else 0) = 2 * (G.edgeSet.ncard : ℚ) := by
  have h1 := (twice_edgeSet_ncard G).symm
  have h2 : ∑ x : V, ((Finset.univ.filter (G.Adj x)).card : ℚ) =
      ∑ x : V, ∑ y : V, if G.Adj x y then (1 : ℚ) else 0 := by
    refine Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]; push_cast; rfl
  rw [← h2]; exact_mod_cast h1

private lemma sum_univ_adj_mem (S : Finset V) (x : V) :
    (∑ y : V, if (G.Adj x y ∧ y ∈ S) then (1 : ℚ) else 0) = ((S.filter (G.Adj x)).card : ℚ) := by
  rw [← Finset.sum_filter]
  have hfeq : Finset.univ.filter (fun y => G.Adj x y ∧ y ∈ S) = S.filter (G.Adj x) := by
    ext y; simp [and_comm]
  rw [hfeq]; simp

lemma sum_pair_eU (U : Finset V) :
    (∑ x : V, ∑ y : V, if (G.Adj x y ∧ x ∈ U ∧ y ∈ U) then (1 : ℚ) else 0) =
      ((∑ x ∈ U, (U.filter (G.Adj x)).card : ℕ) : ℚ) := by
  push_cast
  have h1 : ∀ x : V, (∑ y : V, if (G.Adj x y ∧ x ∈ U ∧ y ∈ U) then (1 : ℚ) else 0) =
      if x ∈ U then ((U.filter (G.Adj x)).card : ℚ) else 0 := fun x => by
    by_cases hx : x ∈ U
    · simp only [hx, true_and, ↓reduceIte]; exact sum_univ_adj_mem G U x
    · simp [hx]
  simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma sum_pair_eUW (U : Finset V) :
    (∑ x : V, ∑ y : V, if (G.Adj x y ∧ ((x ∈ U ∧ y ∉ U) ∨ (x ∉ U ∧ y ∈ U))) then (1 : ℚ) else 0) =
      2 * ((∑ x ∈ U, ((Finset.univ \ U).filter (G.Adj x)).card : ℕ) : ℚ) := by
  set W := Finset.univ \ U
  have hsplit : ∀ x y : V,
      (if (G.Adj x y ∧ ((x ∈ U ∧ y ∉ U) ∨ (x ∉ U ∧ y ∈ U))) then (1 : ℚ) else 0) =
        (if (G.Adj x y ∧ x ∈ U ∧ y ∈ W) then (1 : ℚ) else 0) +
        (if (G.Adj x y ∧ x ∈ W ∧ y ∈ U) then (1 : ℚ) else 0) := fun x y => by
    by_cases ha : G.Adj x y <;> by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [W, ha, hx, hy]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hL : (∑ x : V, ∑ y : V, if (G.Adj x y ∧ x ∈ U ∧ y ∈ W) then (1 : ℚ) else 0) =
      ((∑ x ∈ U, (W.filter (G.Adj x)).card : ℕ) : ℚ) := by
    push_cast
    have h1 : ∀ x : V, (∑ y : V, if (G.Adj x y ∧ x ∈ U ∧ y ∈ W) then (1 : ℚ) else 0) =
        if x ∈ U then ((W.filter (G.Adj x)).card : ℚ) else 0 := fun x => by
      by_cases hx : x ∈ U
      · simp only [hx, true_and, ↓reduceIte]; exact sum_univ_adj_mem G W x
      · simp [hx]
    simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hR : (∑ x : V, ∑ y : V, if (G.Adj x y ∧ x ∈ W ∧ y ∈ U) then (1 : ℚ) else 0) =
      ((∑ x ∈ W, (U.filter (G.Adj x)).card : ℕ) : ℚ) := by
    push_cast
    have h1 : ∀ x : V, (∑ y : V, if (G.Adj x y ∧ x ∈ W ∧ y ∈ U) then (1 : ℚ) else 0) =
        if x ∈ W then ((U.filter (G.Adj x)).card : ℚ) else 0 := fun x => by
      by_cases hx : x ∈ W
      · simp only [hx, true_and, ↓reduceIte]; exact sum_univ_adj_mem G U x
      · simp [hx]
    simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hL, hR, sum_filter_adj_comm G W U]; ring

lemma sum_pair_eW (U : Finset V) :
    (∑ x : V, ∑ y : V, if (G.Adj x y ∧ x ∉ U ∧ y ∉ U) then (1 : ℚ) else 0) =
      ((∑ x ∈ Finset.univ \ U, ((Finset.univ \ U).filter (G.Adj x)).card : ℕ) : ℚ) := by
  have h := sum_pair_eU G (Finset.univ \ U)
  simpa using h

end SubsetPairSums

/-! ### `105`-Coset Linear Constraints (`rawS3Cut`: `ex3_cut`, `s3_3A`, `s3_3B`) -/

def rawS3Cut (c : S3Cut) (g : Graph7) : ℤ :=
  if h : c.b < 3 then
    if root3Of g = root3Target ⟨c.b, h⟩ then
      (valS3CutPN c (fR3PairN g.e03 g.e13 g.e23 g.e04 g.e14 g.e24 g.e34)
                    (fR3PairN g.e05 g.e15 g.e25 g.e06 g.e16 g.e26 g.e56)).val
    else 0
  else 0

lemma sym7_rawS3Cut_eq (c : S3Cut) (hb : c.b < 3) (g : Graph7) (htf : isTF7 g = true) :
    sym7 (rawS3Cut c) g = 4 * ∑ k : Fin 105,
      let gk := permGraph7 (perm105 k) g
      if (⟨c.b, hb⟩ : Fin 3) = canonR3Type (root3Of gk) then
        let g0 := permGraph7 (liftPerm3 (canonR3Perm (root3Of gk))) gk
        let i0 := fR3Pair g0.e03 g0.e13 g0.e23 g0.e04 g0.e14 g0.e24 g0.e34
        let j0 := fR3Pair g0.e05 g0.e15 g0.e25 g0.e06 g0.e16 g0.e26 g0.e56
        ((autR3List ⟨c.b, hb⟩).map fun π =>
          (valS3CutPN c (permR3Pair π i0).1 (permR3Pair π j0).1).val +
          (valS3CutPN c (permR3Pair π j0).1 (permR3Pair π i0).1).val).sum
      else 0 := by
  let Wsym : Fin 72 → Fin 72 → ℤ := fun i j => (valS3CutPN c i.1 j.1).val + (valS3CutPN c j.1 i.1).val
  have hWsym : ∀ i j, Wsym i j = Wsym j i := fun i j => add_comm _ _
  have h2 : 2 * sym7 (rawS3Cut c) g = sym7 (rawR3 ⟨c.b, hb⟩ Wsym) g := by
    dsimp only [sym7]
    rw [sum_perm7_eq_sum105, sum_perm7_eq_sum105, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h8 : 2 * ∑ h : Fin 8, rawS3Cut c (permGraph7 (perm105 k * liftPerm3 q * permH8 h) g) =
        ∑ h : Fin 8, rawR3 ⟨c.b, hb⟩ Wsym (permGraph7 (perm105 k * liftPerm3 q * permH8 h) g) := by
      set gq := permGraph7 (perm105 k * liftPerm3 q) g
      have hrew : ∀ h : Fin 8, permGraph7 (perm105 k * liftPerm3 q * permH8 h) g =
          permGraph7P (permH8P h.1) gq := fun h => by
        rw [← permGraph7_mul]; dsimp only [permH8]; exact permGraph7_toEquiv _ _ gq
      simp_rw [hrew, Fin.sum_univ_eight]
      rcases permH8P_vals with ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩
      change 2 * (rawS3Cut c (permGraph7P (permH8P 0) gq) + rawS3Cut c (permGraph7P (permH8P 1) gq) +
          rawS3Cut c (permGraph7P (permH8P 2) gq) + rawS3Cut c (permGraph7P (permH8P 3) gq) +
          rawS3Cut c (permGraph7P (permH8P 4) gq) + rawS3Cut c (permGraph7P (permH8P 5) gq) +
          rawS3Cut c (permGraph7P (permH8P 6) gq) + rawS3Cut c (permGraph7P (permH8P 7) gq)) =
        rawR3 ⟨c.b, hb⟩ Wsym (permGraph7P (permH8P 0) gq) + rawR3 ⟨c.b, hb⟩ Wsym (permGraph7P (permH8P 1) gq) +
          rawR3 ⟨c.b, hb⟩ Wsym (permGraph7P (permH8P 2) gq) + rawR3 ⟨c.b, hb⟩ Wsym (permGraph7P (permH8P 3) gq) +
          rawR3 ⟨c.b, hb⟩ Wsym (permGraph7P (permH8P 4) gq) + rawR3 ⟨c.b, hb⟩ Wsym (permGraph7P (permH8P 5) gq) +
          rawR3 ⟨c.b, hb⟩ Wsym (permGraph7P (permH8P 6) gq) + rawR3 ⟨c.b, hb⟩ Wsym (permGraph7P (permH8P 7) gq)
      rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7]
      dsimp only [rawS3Cut, rawR3, Wsym, permGraph7P, adj7N, root3Of]
      simp only [hb, ↓reduceDIte]
      have hsw34 := congrArg Fin.val (fR3Pair_swapUV gq.e03 gq.e13 gq.e23 gq.e04 gq.e14 gq.e24 gq.e34)
      have hsw56 := congrArg Fin.val (fR3Pair_swapUV gq.e05 gq.e15 gq.e25 gq.e06 gq.e16 gq.e26 gq.e56)
      dsimp only [fR3Pair] at hsw34 hsw56
      by_cases hr : (Root3.mk gq.e01 gq.e02 gq.e12) = root3Target ⟨c.b, hb⟩
      · simp only [hr, ↓reduceIte]; dsimp only [fR3Pair]; rw [hsw34, hsw56]; ring
      · simp only [hr, ↓reduceIte]; ring
    exact h8
  rw [sym7_rawR3_eq ⟨c.b, hb⟩ Wsym hWsym g htf] at h2
  have h8eq : 8 * ∑ k : Fin 105,
      (let gk := permGraph7 (perm105 k) g
       if (⟨c.b, hb⟩ : Fin 3) = canonR3Type (root3Of gk) then
         let g0 := permGraph7 (liftPerm3 (canonR3Perm (root3Of gk))) gk
         symAutR3 ⟨c.b, hb⟩ Wsym
           (fR3Pair g0.e03 g0.e13 g0.e23 g0.e04 g0.e14 g0.e24 g0.e34)
           (fR3Pair g0.e05 g0.e15 g0.e25 g0.e06 g0.e16 g0.e26 g0.e56)
       else 0) =
      2 * (4 * ∑ k : Fin 105,
        let gk := permGraph7 (perm105 k) g
        if (⟨c.b, hb⟩ : Fin 3) = canonR3Type (root3Of gk) then
          let g0 := permGraph7 (liftPerm3 (canonR3Perm (root3Of gk))) gk
          let i0 := fR3Pair g0.e03 g0.e13 g0.e23 g0.e04 g0.e14 g0.e24 g0.e34
          let j0 := fR3Pair g0.e05 g0.e15 g0.e25 g0.e06 g0.e16 g0.e26 g0.e56
          ((autR3List ⟨c.b, hb⟩).map fun π =>
            (valS3CutPN c (permR3Pair π i0).1 (permR3Pair π j0).1).val +
            (valS3CutPN c (permR3Pair π j0).1 (permR3Pair π i0).1).val).sum
        else 0) := by
    dsimp only [symAutR3, Wsym]; ring
  linarith

private lemma r3PairOrd_lo_hi_sym (m1 m2 : Fin 8) (euv : Bool) (cellMask : Nat) :
    let idx := r3PairOrdN m1.1 m2.1 euv
    let inA := bit cellMask (r3PairLo idx)
    let inB := bit cellMask (r3PairHi idx)
    let in1 := bit cellMask m1.1
    let in2 := bit cellMask m2.1
    ((if inA then 1 else 0) + (if inB then 1 else 0) = (if in1 then 1 else 0) + (if in2 then 1 else 0)) ∧
    ((if inA then 1 else 0) * (if inB then 1 else 0) = (if in1 then 1 else 0) * (if in2 then 1 else 0)) ∧
    ((1 - (if inA then 1 else 0)) * (1 - (if inB then 1 else 0)) =
      (1 - (if in1 then 1 else 0)) * (1 - (if in2 then 1 else 0))) ∧
    (beqB inA inB = beqB in1 in2) ∧
    ((inA && inB) = (in1 && in2)) ∧
    ((!inA && !inB) = (!in1 && !in2)) ∧
    (Nat.ble 36 idx = euv) := by
  have hord : ∀ (x y : Fin 8) (e : Bool),
      ((r3PairLo (r3PairOrdN x.1 y.1 e) = x.1 ∧ r3PairHi (r3PairOrdN x.1 y.1 e) = y.1) ∨
       (r3PairLo (r3PairOrdN x.1 y.1 e) = y.1 ∧ r3PairHi (r3PairOrdN x.1 y.1 e) = x.1)) ∧
      Nat.ble 36 (r3PairOrdN x.1 y.1 e) = e := by decide
  rcases hord m1 m2 euv with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, he⟩
  · dsimp only; rw [h1, h2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, he⟩
  · dsimp only; rw [h1, h2]
    generalize bit cellMask m1.1 = b1; generalize bit cellMask m2.1 = b2
    cases b1 <;> cases b2 <;> exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, he⟩

private lemma arith_s3_kind0 {an ad u p eUW : ℚ} (han : 0 < an) (had : 0 < ad)
    (hcut : (1 / 40 : ℚ) * ((2 + 2 * (an / ad)) + (2 + 2 / (an / ad)) * (2 * u - 1) ^ 2) ≤
      (1 + (an / ad) / 2 + (2 * u - 1) ^ 2 / (2 * (an / ad))) * p - eUW) :
    an * (ad + an) + ad * (an + ad) * (2 * u - 1) ^ 2 -
      (10 * an * ad + 5 * an ^ 2) * (2 * p) - 5 * ad ^ 2 * (2 * u - 1) ^ 2 * (2 * p) +
      10 * an * ad * (2 * eUW) ≤ 0 := by
  have hm := mul_le_mul_of_nonneg_left hcut (show (0 : ℚ) ≤ 20 * an * ad by positivity)
  have hid : 20 * an * ad * ((1 / 40 : ℚ) * ((2 + 2 * (an / ad)) + (2 + 2 / (an / ad)) * (2 * u - 1) ^ 2) -
      ((1 + (an / ad) / 2 + (2 * u - 1) ^ 2 / (2 * (an / ad))) * p - eUW)) =
      an * (ad + an) + ad * (an + ad) * (2 * u - 1) ^ 2 -
        (10 * an * ad + 5 * an ^ 2) * (2 * p) - 5 * ad ^ 2 * (2 * u - 1) ^ 2 * (2 * p) +
        10 * an * ad * (2 * eUW) := by
    field_simp [ne_of_gt han, ne_of_gt had]; ring
  linarith

private lemma arith_s3_kind1 {an ad u eU eUW eW : ℚ} (han : 0 < an) (had : 0 < ad)
    (h3A : 4 * u ^ 2 * (1 / 40 : ℚ) ≤
      eU + ((1 / 2 - u + an / ad) ^ 2 / (2 * (an / ad))) * eUW + 4 * (1 / 2 - u) ^ 2 * eW) :
    8 * an * ad * u ^ 2 - 40 * an * ad * (2 * eU) -
      5 * ((ad + 2 * an) ^ 2 - 2 * ad * (ad + 2 * an) * (2 * u) + 4 * ad ^ 2 * u ^ 2) * (2 * eUW) -
      40 * an * ad * (2 * u - 1) ^ 2 * (2 * eW) ≤ 0 := by
  have hm := mul_le_mul_of_nonneg_left h3A (show (0 : ℚ) ≤ 80 * an * ad by positivity)
  have hid : 80 * an * ad * (4 * u ^ 2 * (1 / 40 : ℚ) -
      (eU + ((1 / 2 - u + an / ad) ^ 2 / (2 * (an / ad))) * eUW + 4 * (1 / 2 - u) ^ 2 * eW)) =
      8 * an * ad * u ^ 2 - 40 * an * ad * (2 * eU) -
        5 * ((ad + 2 * an) ^ 2 - 2 * ad * (ad + 2 * an) * (2 * u) + 4 * ad ^ 2 * u ^ 2) * (2 * eUW) -
        40 * an * ad * (2 * u - 1) ^ 2 * (2 * eW) := by
    field_simp [ne_of_gt han, ne_of_gt had]; ring
  linarith

private lemma arith_s3_kind2 {an ad u eU eUW eW : ℚ} (han : 0 < an) (had : 0 < ad)
    (h3B : (1 - u) ^ 2 * (1 / 40 : ℚ) ≤
      (1 - u) ^ 2 * eU + ((1 / 2 - u + an / ad) ^ 2 / (8 * (an / ad)) + (1 / 2 - u) ^ 2) * eUW +
        (1 / 2 - u) ^ 2 * eW) :
    8 * an * ad * (1 - u) ^ 2 - 160 * an * ad * (1 - u) ^ 2 * (2 * eU) -
      5 * ((ad + 2 * an) ^ 2 - 2 * ad * (ad + 2 * an) * (2 * u) + 4 * ad ^ 2 * u ^ 2) * (2 * eUW) -
      40 * an * ad * (2 * u - 1) ^ 2 * (2 * eUW + 2 * eW) ≤ 0 := by
  have hm := mul_le_mul_of_nonneg_left h3B (show (0 : ℚ) ≤ 320 * an * ad by positivity)
  have hid : 320 * an * ad * ((1 - u) ^ 2 * (1 / 40 : ℚ) -
      ((1 - u) ^ 2 * eU + ((1 / 2 - u + an / ad) ^ 2 / (8 * (an / ad)) + (1 / 2 - u) ^ 2) * eUW +
        (1 / 2 - u) ^ 2 * eW)) =
      8 * an * ad * (1 - u) ^ 2 - 160 * an * ad * (1 - u) ^ 2 * (2 * eU) -
        5 * ((ad + 2 * an) ^ 2 - 2 * ad * (ad + 2 * an) * (2 * u) + 4 * ad ^ 2 * u ^ 2) * (2 * eUW) -
        40 * an * ad * (2 * u - 1) ^ 2 * (2 * eUW + 2 * eW) := by
    field_simp [ne_of_gt han, ne_of_gt had]; ring
  linarith

private lemma valS3Cut_bool_eq_Q (kind an ad : Nat) (b3 b4 b5 b6 e56 : Bool) :
    let in3N := if b3 then 1 else 0
    let in4N := if b4 then 1 else 0
    let uSum := in3N + in4N
    let u2 := in3N * in4N
    let omu2 := (1 - in3N) * (1 - in4N)
    let eq34 := beqB b3 b4
    let e56N := if e56 then 1 else 0
    let euN := if e56 && b5 && b6 then 1 else 0
    let euwN := if e56 && !beqB b5 b6 then 1 else 0
    let ewN := if e56 && !b5 && !b6 then 1 else 0
    let ha2 := ad + 2 * an
    let qu4PN : PN := ⟨ha2 * ha2 + 4 * ad * ad * u2, 2 * ad * ha2 * uSum⟩
    let pn : PN := match kind with
      | 0 =>
        let t1 : PN := ⟨an * (ad + an), (10 * an * ad + 5 * an * an) * e56N⟩
        let tS2Base : PN := ⟨ad * (an + ad), 5 * ad * ad * e56N⟩
        let tS2 : PN := if eq34 then tS2Base else tS2Base.negate
        PN.add (PN.add t1 tS2) ⟨10 * an * ad * euwN, 0⟩
      | 1 =>
        let tBase : PN := ⟨8 * an * ad * u2, 40 * an * ad * euN⟩
        let tQu : PN := (qu4PN.mulNat (5 * euwN)).negate
        let tEw : PN := if eq34 then ⟨0, 40 * an * ad * ewN⟩ else ⟨40 * an * ad * ewN, 0⟩
        PN.add (PN.add tBase tQu) tEw
      | _ =>
        let tBase : PN := ⟨8 * an * ad * omu2, 160 * an * ad * omu2 * euN⟩
        let tQu : PN := (qu4PN.mulNat (5 * euwN)).negate
        let tRest : PN := if eq34 then ⟨0, 40 * an * ad * (euwN + ewN)⟩ else ⟨40 * an * ad * (euwN + ewN), 0⟩
        PN.add (PN.add tBase tQu) tRest
    let i3 : ℚ := if b3 then 1 else 0
    let i4 : ℚ := if b4 then 1 else 0
    let uS : ℚ := i3 + i4
    let u2Q : ℚ := i3 * i4
    let omu2Q : ℚ := (1 - i3) * (1 - i4)
    let s2 : ℚ := (2 * i3 - 1) * (2 * i4 - 1)
    let ha2Q : ℚ := (ad : ℚ) + 2 * (an : ℚ)
    let qu4Q : ℚ := ha2Q ^ 2 - 2 * (ad : ℚ) * ha2Q * uS + 4 * (ad : ℚ) ^ 2 * u2Q
    let e56Q : ℚ := if e56 then 1 else 0
    let euQ : ℚ := if (e56 = true ∧ b5 = true ∧ b6 = true) then 1 else 0
    let euwQ : ℚ := if (e56 = true ∧ ((b5 = true ∧ ¬ b6 = true) ∨ (¬ b5 = true ∧ b6 = true))) then 1 else 0
    let ewQ : ℚ := if (e56 = true ∧ ¬ b5 = true ∧ ¬ b6 = true) then 1 else 0
    kind < 3 →
    (pn.val : ℚ) = match kind with
      | 0 => (an : ℚ) * (ad + an) + (ad : ℚ) * (an + ad) * s2 -
               (10 * (an : ℚ) * ad + 5 * (an : ℚ) ^ 2) * e56Q -
               5 * (ad : ℚ) ^ 2 * s2 * e56Q + 10 * (an : ℚ) * ad * euwQ
      | 1 => 8 * (an : ℚ) * ad * u2Q - 40 * (an : ℚ) * ad * euQ -
               5 * qu4Q * euwQ - 40 * (an : ℚ) * ad * s2 * ewQ
      | _ => 8 * (an : ℚ) * ad * omu2Q - 160 * (an : ℚ) * ad * omu2Q * euQ -
               5 * qu4Q * euwQ - 40 * (an : ℚ) * ad * s2 * (euwQ + ewQ) := by
  dsimp only; intro hk
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;>
  cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases e56 <;>
  (simp [beqB, PN.add, PN.negate, PN.mulNat, PN.val]; try ring)

lemma sum_rawS3Cut_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      (1 / 40 : ℚ) * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (c : S3Cut) (hb : c.b < 3) (hkind : c.kind < 3) (han : 0 < c.an) (had : 0 < c.ad) :
    ∑ v : Fin 7 → V, rawS3Cut c (graph7Of G v) ≤ 0 := by
  rw [← Fintype.sum_equiv (equivFin7R3 V) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_nonpos fun r _ => ?_
  rw [Fintype.sum_prod_type]
  let rt : Root3 := ⟨decide (G.Adj r.1 r.2.1), decide (G.Adj r.1 r.2.2), decide (G.Adj r.2.1 r.2.2)⟩
  by_cases hrt : rt = root3Target ⟨c.b, hb⟩
  · -- Cast the `ℤ` double sum over `(p34, p56) ∈ (V×V) × (V×V)` to `ℚ`!
    suffices hq : ((∑ p34 : V × V, ∑ p56 : V × V,
        rawS3Cut c (graph7Of G (equivFin7R3 V (r, p34, p56))) : ℤ) : ℚ) ≤ 0 by exact_mod_cast hq
    push_cast
    let U : Finset V := Finset.univ.filter fun x =>
      bit c.cellMask (mask3N (decide (G.Adj r.1 x)) (decide (G.Adj r.2.1 x)) (decide (G.Adj r.2.2 x)))
    set n : ℚ := (Fintype.card V : ℚ)
    have hn_pos : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
    set u : ℚ := (U.card : ℚ) / n
    set p : ℚ := (G.edgeSet.ncard : ℚ) / n ^ 2
    set W := Finset.univ \ U
    set eU : ℚ := ((∑ x ∈ U, (U.filter (G.Adj x)).card : ℕ) : ℚ) / (2 * n ^ 2)
    set eUW : ℚ := ((∑ x ∈ U, (W.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    set eW : ℚ := ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ) / (2 * n ^ 2)
    have han_q : (0 : ℚ) < (c.an : ℚ) := by exact_mod_cast han
    have had_q : (0 : ℚ) < (c.ad : ℚ) := by exact_mod_cast had
    have ha_pos : (0 : ℚ) < (c.an : ℚ) / (c.ad : ℚ) := div_pos han_q had_q
    let inQ : V → ℚ := fun x => if x ∈ U then 1 else 0
    have hsum_in : ∑ x : V, inQ x = n * u := by
      dsimp only [inQ, u]; rw [sum_univ_ind]; field_simp [ne_of_gt hn_pos]
    have hsum_1 : (∑ _x : V, (1 : ℚ)) = n := by simp [n]
    have hs_uSum : (∑ p34 : V × V, (inQ p34.1 + inQ p34.2)) = n ^ 2 * (2 * u) := by
      rw [Fintype.sum_prod_type]; simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum, hsum_in]; dsimp only [n]; ring
    have hs_u2 : (∑ p34 : V × V, (inQ p34.1 * inQ p34.2)) = n ^ 2 * u ^ 2 := by
      rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_in]; ring
    have hs_omu2 : (∑ p34 : V × V, ((1 - inQ p34.1) * (1 - inQ p34.2))) = n ^ 2 * (1 - u) ^ 2 := by
      have h1 : ∑ x : V, (1 - inQ x) = n * (1 - u) := by
        rw [Finset.sum_sub_distrib, hsum_1, hsum_in]; ring
      rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul, h1]; ring
    have hs_s2 : (∑ p34 : V × V, ((2 * inQ p34.1 - 1) * (2 * inQ p34.2 - 1))) = n ^ 2 * (2 * u - 1) ^ 2 := by
      have h1 : ∑ x : V, (2 * inQ x - 1) = n * (2 * u - 1) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_in, hsum_1]; ring
      rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul, h1]; ring
    have hs_1_pair : (∑ _p : V × V, (1 : ℚ)) = n ^ 2 := by
      rw [Fintype.sum_prod_type]; simp [n, sq]
    let e56Q : V × V → ℚ := fun p56 => if G.Adj p56.1 p56.2 then 1 else 0
    let euQ : V × V → ℚ := fun p56 => if (G.Adj p56.1 p56.2 ∧ p56.1 ∈ U ∧ p56.2 ∈ U) then 1 else 0
    let euwQ : V × V → ℚ := fun p56 => if (G.Adj p56.1 p56.2 ∧ ((p56.1 ∈ U ∧ p56.2 ∉ U) ∨ (p56.1 ∉ U ∧ p56.2 ∈ U))) then 1 else 0
    let ewQ : V × V → ℚ := fun p56 => if (G.Adj p56.1 p56.2 ∧ p56.1 ∉ U ∧ p56.2 ∉ U) then 1 else 0
    have hdiv1 : ∀ X : ℚ, n ^ 2 * (X / n ^ 2) = X :=
      fun X => mul_div_cancel₀ X (pow_ne_zero 2 (ne_of_gt hn_pos))
    have hdiv2 : ∀ X : ℚ, n ^ 2 * (2 * (X / (2 * n ^ 2))) = X := fun X => by
      rw [← mul_assoc, mul_comm (n ^ 2) 2]
      exact mul_div_cancel₀ X (ne_of_gt (by positivity : (0 : ℚ) < 2 * n ^ 2))
    have hs_e56 : ∑ p56 : V × V, e56Q p56 = n ^ 2 * (2 * p) := by
      rw [Fintype.sum_prod_type]; dsimp only [e56Q, p]; rw [sum_pair_e56, ← mul_assoc, mul_comm (n ^ 2) 2, mul_assoc, hdiv1]
    have hs_eu : ∑ p56 : V × V, euQ p56 = n ^ 2 * (2 * eU) := by
      rw [Fintype.sum_prod_type]; dsimp only [euQ, eU]; rw [sum_pair_eU, hdiv2]
    have hs_euw : ∑ p56 : V × V, euwQ p56 = n ^ 2 * (2 * eUW) := by
      rw [Fintype.sum_prod_type]; dsimp only [euwQ, eUW, W]; rw [sum_pair_eUW, ← mul_assoc, mul_comm (n ^ 2) 2, mul_assoc, hdiv1]
    have hs_ew : ∑ p56 : V × V, ewQ p56 = n ^ 2 * (2 * eW) := by
      rw [Fintype.sum_prod_type]; dsimp only [ewQ, eW, W]; rw [sum_pair_eW, hdiv2]
    -- Pointwise rewrite of `(rawS3Cut c ... : ℚ)` in terms of `inQ` and `e56Q/euQ/euwQ/ewQ`!
    have hpt : ∀ (p34 p56 : V × V),
        (rawS3Cut c (graph7Of G (equivFin7R3 V (r, p34, p56))) : ℚ) =
          let uS := inQ p34.1 + inQ p34.2
          let u2 := inQ p34.1 * inQ p34.2
          let omu2 := (1 - inQ p34.1) * (1 - inQ p34.2)
          let s2 := (2 * inQ p34.1 - 1) * (2 * inQ p34.2 - 1)
          let ha2 : ℚ := (c.ad : ℚ) + 2 * (c.an : ℚ)
          let qu4 : ℚ := ha2 ^ 2 - 2 * (c.ad : ℚ) * ha2 * uS + 4 * (c.ad : ℚ) ^ 2 * u2
          match c.kind with
          | 0 => (c.an : ℚ) * (c.ad + c.an) + (c.ad : ℚ) * (c.an + c.ad) * s2 -
                   (10 * (c.an : ℚ) * c.ad + 5 * (c.an : ℚ) ^ 2) * e56Q p56 -
                   5 * (c.ad : ℚ) ^ 2 * s2 * e56Q p56 + 10 * (c.an : ℚ) * c.ad * euwQ p56
          | 1 => 8 * (c.an : ℚ) * c.ad * u2 - 40 * (c.an : ℚ) * c.ad * euQ p56 -
                   5 * qu4 * euwQ p56 - 40 * (c.an : ℚ) * c.ad * s2 * ewQ p56
          | _ => 8 * (c.an : ℚ) * c.ad * omu2 - 160 * (c.an : ℚ) * c.ad * omu2 * euQ p56 -
                   5 * qu4 * euwQ p56 - 40 * (c.an : ℚ) * c.ad * s2 * (euwQ p56 + ewQ p56) := by
      intro p34 p56
      have hroot : root3Of (graph7Of G (equivFin7R3 V (r, p34, p56))) = rt := rfl
      dsimp only [rawS3Cut]
      simp only [hb, ↓reduceDIte, hroot, hrt, ↓reduceIte]
      let m3 : Fin 8 := ⟨mask3N (decide (G.Adj r.1 p34.1)) (decide (G.Adj r.2.1 p34.1)) (decide (G.Adj r.2.2 p34.1)), mask3N_lt' _ _ _⟩
      let m4 : Fin 8 := ⟨mask3N (decide (G.Adj r.1 p34.2)) (decide (G.Adj r.2.1 p34.2)) (decide (G.Adj r.2.2 p34.2)), mask3N_lt' _ _ _⟩
      let m5 : Fin 8 := ⟨mask3N (decide (G.Adj r.1 p56.1)) (decide (G.Adj r.2.1 p56.1)) (decide (G.Adj r.2.2 p56.1)), mask3N_lt' _ _ _⟩
      let m6 : Fin 8 := ⟨mask3N (decide (G.Adj r.1 p56.2)) (decide (G.Adj r.2.1 p56.2)) (decide (G.Adj r.2.2 p56.2)), mask3N_lt' _ _ _⟩
      have hsym34 := r3PairOrd_lo_hi_sym m3 m4 (decide (G.Adj p34.1 p34.2)) c.cellMask
      have hsym56 := r3PairOrd_lo_hi_sym m5 m6 (decide (G.Adj p56.1 p56.2)) c.cellMask
      change ((valS3CutPN c (r3PairOrdN m3.1 m4.1 (decide (G.Adj p34.1 p34.2)))
                            (r3PairOrdN m5.1 m6.1 (decide (G.Adj p56.1 p56.2)))).val : ℚ) = _
      dsimp only [valS3CutPN]
      rcases hsym34 with ⟨huS, hu2, homu2, heq34, _, _, _⟩
      rcases hsym56 with ⟨_, _, _, heq56, hand56, hnor56, he56⟩
      simp only [Bool.and_assoc]
      rw [huS, hu2, homu2, heq34, heq56, hand56, hnor56, he56]
      simp only [← Bool.and_assoc]
      have hmem : ∀ x : V, bit c.cellMask (mask3N (decide (G.Adj r.1 x)) (decide (G.Adj r.2.1 x)) (decide (G.Adj r.2.2 x))) = decide (x ∈ U) :=
        fun x => by simp [U]
      dsimp only [m3, m4, m5, m6]
      rw [hmem p34.1, hmem p34.2, hmem p56.1, hmem p56.2]
      have hval := valS3Cut_bool_eq_Q c.kind c.an c.ad
        (decide (p34.1 ∈ U)) (decide (p34.2 ∈ U)) (decide (p56.1 ∈ U)) (decide (p56.2 ∈ U)) (decide (G.Adj p56.1 p56.2)) hkind
      rcases (show c.kind = 0 ∨ c.kind = 1 ∨ c.kind = 2 by omega) with hk | hk | hk <;>
        rw [hk] at hval ⊢ <;> simpa only [inQ, e56Q, euQ, euwQ, ewQ, decide_eq_true_eq] using hval
    simp_rw [hpt]
    have hs_const : ∀ C : ℚ, (∑ _p : V × V, C) = n ^ 2 * C := fun C => by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]; push_cast; dsimp only [n]; ring
    have hqu : (∑ x : V × V, (((c.ad : ℚ) + 2 * (c.an : ℚ)) ^ 2 -
        2 * (c.ad : ℚ) * ((c.ad : ℚ) + 2 * (c.an : ℚ)) * (inQ x.1 + inQ x.2) +
        4 * (c.ad : ℚ) ^ 2 * (inQ x.1 * inQ x.2))) =
        n ^ 2 * (((c.ad : ℚ) + 2 * (c.an : ℚ)) ^ 2 -
          2 * (c.ad : ℚ) * ((c.ad : ℚ) + 2 * (c.an : ℚ)) * (2 * u) + 4 * (c.ad : ℚ) ^ 2 * u ^ 2) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hs_const, hs_uSum, hs_u2]; ring
    rcases (show c.kind = 0 ∨ c.kind = 1 ∨ c.kind = 2 by omega) with hk | hk | hk <;> rw [hk]
    · -- kind = 0 (`cut_poly_exact_p_of_subset`)
      have hinner0 : ∀ p34 : V × V,
          (∑ p56 : V × V, ((c.an : ℚ) * (c.ad + c.an) +
            (c.ad : ℚ) * (c.an + c.ad) * ((2 * inQ p34.1 - 1) * (2 * inQ p34.2 - 1)) -
            (10 * (c.an : ℚ) * c.ad + 5 * (c.an : ℚ) ^ 2) * e56Q p56 -
            5 * (c.ad : ℚ) ^ 2 * ((2 * inQ p34.1 - 1) * (2 * inQ p34.2 - 1)) * e56Q p56 +
            10 * (c.an : ℚ) * c.ad * euwQ p56)) =
          n ^ 2 * ((c.an : ℚ) * (c.ad + c.an)) +
            (n ^ 2 * ((c.ad : ℚ) * (c.an + c.ad))) * ((2 * inQ p34.1 - 1) * (2 * inQ p34.2 - 1)) -
            (10 * (c.an : ℚ) * c.ad + 5 * (c.an : ℚ) ^ 2) * (n ^ 2 * (2 * p)) -
            (5 * (c.ad : ℚ) ^ 2 * (n ^ 2 * (2 * p))) * ((2 * inQ p34.1 - 1) * (2 * inQ p34.2 - 1)) +
            10 * (c.an : ℚ) * c.ad * (n ^ 2 * (2 * eUW)) := fun p34 => by
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hs_const, hs_e56, hs_euw]; ring
      refine le_of_eq_of_le (Finset.sum_congr rfl fun p34 _ => hinner0 p34) ?_
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs_const, hs_s2]
      have h0 := arith_s3_kind0 han_q had_q (cut_poly_exact_p_of_subset G hn ha_pos hmin U)
      have hm := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℚ) ≤ n ^ 4 by positivity) h0
      dsimp only [u, p, eUW, W, n] at hm ⊢
      nlinarith [hm]
    · -- kind = 1 (`subset_internal_bound_3A`)
      have hinner1 : ∀ p34 : V × V,
          (∑ p56 : V × V, (8 * (c.an : ℚ) * c.ad * (inQ p34.1 * inQ p34.2) -
            40 * (c.an : ℚ) * c.ad * euQ p56 -
            5 * (((c.ad : ℚ) + 2 * (c.an : ℚ)) ^ 2 -
              2 * (c.ad : ℚ) * ((c.ad : ℚ) + 2 * (c.an : ℚ)) * (inQ p34.1 + inQ p34.2) +
              4 * (c.ad : ℚ) ^ 2 * (inQ p34.1 * inQ p34.2)) * euwQ p56 -
            40 * (c.an : ℚ) * c.ad * ((2 * inQ p34.1 - 1) * (2 * inQ p34.2 - 1)) * ewQ p56)) =
          (n ^ 2 * (8 * (c.an : ℚ) * c.ad)) * (inQ p34.1 * inQ p34.2) -
            40 * (c.an : ℚ) * c.ad * (n ^ 2 * (2 * eU)) -
            (5 * (n ^ 2 * (2 * eUW))) * (((c.ad : ℚ) + 2 * (c.an : ℚ)) ^ 2 -
              2 * (c.ad : ℚ) * ((c.ad : ℚ) + 2 * (c.an : ℚ)) * (inQ p34.1 + inQ p34.2) +
              4 * (c.ad : ℚ) ^ 2 * (inQ p34.1 * inQ p34.2)) -
            (40 * (c.an : ℚ) * c.ad * (n ^ 2 * (2 * eW))) * ((2 * inQ p34.1 - 1) * (2 * inQ p34.2 - 1)) := fun p34 => by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hs_const, hs_eu, hs_euw, hs_ew]; ring
      refine le_of_eq_of_le (Finset.sum_congr rfl fun p34 _ => hinner1 p34) ?_
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hs_u2, hs_const, hqu, hs_s2]
      have h3A := arith_s3_kind1 han_q had_q (subset_internal_bound_3A G hn (by norm_num) ha_pos hmin U)
      have hm := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℚ) ≤ n ^ 4 by positivity) h3A
      have hfac : (n ^ 2 * (8 * (c.an : ℚ) * c.ad)) * (n ^ 2 * u ^ 2) -
          40 * (c.an : ℚ) * c.ad * (n ^ 2 * (2 * (n ^ 2 * eU))) -
          (5 * (n ^ 2 * (2 * eUW))) * (n ^ 2 * (((c.ad : ℚ) + 2 * (c.an : ℚ)) ^ 2 -
            2 * (c.ad : ℚ) * ((c.ad : ℚ) + 2 * (c.an : ℚ)) * (2 * u) + 4 * (c.ad : ℚ) ^ 2 * u ^ 2)) -
          (40 * (c.an : ℚ) * c.ad * (n ^ 2 * (2 * eW))) * (n ^ 2 * (2 * u - 1) ^ 2) =
          n ^ 4 * (8 * (c.an : ℚ) * c.ad * u ^ 2 - 40 * (c.an : ℚ) * c.ad * (2 * eU) -
            5 * (((c.ad : ℚ) + 2 * (c.an : ℚ)) ^ 2 -
              2 * (c.ad : ℚ) * ((c.ad : ℚ) + 2 * (c.an : ℚ)) * (2 * u) + 4 * (c.ad : ℚ) ^ 2 * u ^ 2) * (2 * eUW) -
            40 * (c.an : ℚ) * c.ad * (2 * u - 1) ^ 2 * (2 * eW)) := by ring
      have hgoal : (n ^ 2 * (8 * (c.an : ℚ) * c.ad)) * (n ^ 2 * u ^ 2) -
          40 * (c.an : ℚ) * c.ad * (n ^ 2 * (2 * (n ^ 2 * eU))) -
          (5 * (n ^ 2 * (2 * eUW))) * (n ^ 2 * (((c.ad : ℚ) + 2 * (c.an : ℚ)) ^ 2 -
            2 * (c.ad : ℚ) * ((c.ad : ℚ) + 2 * (c.an : ℚ)) * (2 * u) + 4 * (c.ad : ℚ) ^ 2 * u ^ 2)) -
          (40 * (c.an : ℚ) * c.ad * (n ^ 2 * (2 * eW))) * (n ^ 2 * (2 * u - 1) ^ 2) ≤ 0 := by
        rw [hfac]; simpa only [u, eU, eUW, eW, W, n] using hm
      linarith [hgoal]
    · -- kind = 2 (`subset_internal_bound_3B`)
      have hs_ew2 : ∑ p56 : V × V, (euwQ p56 + ewQ p56) = n ^ 2 * (2 * eUW + 2 * eW) := by
        rw [Finset.sum_add_distrib, hs_euw, hs_ew]; ring
      have hinner2 : ∀ p34 : V × V,
          (∑ p56 : V × V, (8 * (c.an : ℚ) * c.ad * ((1 - inQ p34.1) * (1 - inQ p34.2)) -
            160 * (c.an : ℚ) * c.ad * ((1 - inQ p34.1) * (1 - inQ p34.2)) * euQ p56 -
            5 * (((c.ad : ℚ) + 2 * (c.an : ℚ)) ^ 2 -
              2 * (c.ad : ℚ) * ((c.ad : ℚ) + 2 * (c.an : ℚ)) * (inQ p34.1 + inQ p34.2) +
              4 * (c.ad : ℚ) ^ 2 * (inQ p34.1 * inQ p34.2)) * euwQ p56 -
            40 * (c.an : ℚ) * c.ad * ((2 * inQ p34.1 - 1) * (2 * inQ p34.2 - 1)) * (euwQ p56 + ewQ p56))) =
          (n ^ 2 * (8 * (c.an : ℚ) * c.ad)) * ((1 - inQ p34.1) * (1 - inQ p34.2)) -
            (160 * (c.an : ℚ) * c.ad * (n ^ 2 * (2 * eU))) * ((1 - inQ p34.1) * (1 - inQ p34.2)) -
            (5 * (n ^ 2 * (2 * eUW))) * (((c.ad : ℚ) + 2 * (c.an : ℚ)) ^ 2 -
              2 * (c.ad : ℚ) * ((c.ad : ℚ) + 2 * (c.an : ℚ)) * (inQ p34.1 + inQ p34.2) +
              4 * (c.ad : ℚ) ^ 2 * (inQ p34.1 * inQ p34.2)) -
            (40 * (c.an : ℚ) * c.ad * (n ^ 2 * (2 * eUW + 2 * eW))) * ((2 * inQ p34.1 - 1) * (2 * inQ p34.2 - 1)) := fun p34 => by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hs_const, hs_eu, hs_euw, hs_ew2]; ring
      refine le_of_eq_of_le (Finset.sum_congr rfl fun p34 _ => hinner2 p34) ?_
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hs_omu2, hqu, hs_s2]
      have h3B := arith_s3_kind2 han_q had_q (subset_internal_bound_3B G hn (by norm_num) ha_pos hmin U)
      have hm := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℚ) ≤ n ^ 4 by positivity) h3B
      have hfac : (n ^ 2 * (8 * (c.an : ℚ) * c.ad)) * (n ^ 2 * (1 - u) ^ 2) -
          (160 * (c.an : ℚ) * c.ad * (n ^ 2 * (2 * eU))) * (n ^ 2 * (1 - u) ^ 2) -
          (5 * (n ^ 2 * (2 * eUW))) * (n ^ 2 * (((c.ad : ℚ) + 2 * (c.an : ℚ)) ^ 2 -
            2 * (c.ad : ℚ) * ((c.ad : ℚ) + 2 * (c.an : ℚ)) * (2 * u) + 4 * (c.ad : ℚ) ^ 2 * u ^ 2)) -
          (40 * (c.an : ℚ) * c.ad * (n ^ 2 * (2 * eUW + 2 * eW))) * (n ^ 2 * (2 * u - 1) ^ 2) =
          n ^ 4 * (8 * (c.an : ℚ) * c.ad * (1 - u) ^ 2 - 160 * (c.an : ℚ) * c.ad * (1 - u) ^ 2 * (2 * eU) -
            5 * (((c.ad : ℚ) + 2 * (c.an : ℚ)) ^ 2 -
              2 * (c.ad : ℚ) * ((c.ad : ℚ) + 2 * (c.an : ℚ)) * (2 * u) + 4 * (c.ad : ℚ) ^ 2 * u ^ 2) * (2 * eUW) -
            40 * (c.an : ℚ) * c.ad * (2 * u - 1) ^ 2 * (2 * eUW + 2 * eW)) := by ring
      have hgoal : (n ^ 2 * (8 * (c.an : ℚ) * c.ad)) * (n ^ 2 * (1 - u) ^ 2) -
          (160 * (c.an : ℚ) * c.ad * (n ^ 2 * (2 * eU))) * (n ^ 2 * (1 - u) ^ 2) -
          (5 * (n ^ 2 * (2 * eUW))) * (n ^ 2 * (((c.ad : ℚ) + 2 * (c.an : ℚ)) ^ 2 -
            2 * (c.ad : ℚ) * ((c.ad : ℚ) + 2 * (c.an : ℚ)) * (2 * u) + 4 * (c.ad : ℚ) ^ 2 * u ^ 2)) -
          (40 * (c.an : ℚ) * c.ad * (n ^ 2 * (2 * eUW + 2 * eW))) * (n ^ 2 * (2 * u - 1) ^ 2) ≤ 0 := by
        rw [hfac]; simpa only [u, eU, eUW, eW, W, n] using hm
      linarith [hgoal]
  · simp [rawS3Cut, hb, root3Of, graph7Of, equivFin7R3, rt, hrt]

/-! ### `21`-Coset Linear Constraints (`rawWin5`, `rawDeg6`, `rawR5Cut`) -/

def rawWin5 (p0_400 p1_400 : Nat) (lam_le lam_ge : Nat → Nat) (g : Graph7) : ℤ :=
  let b := canonR5Type (root5Of g)
  let e56Z : ℤ := if g.e56 then 1 else 0
  (lam_le b.1 : ℤ) * (200 * e56Z - (p1_400 : ℤ)) +
  (lam_ge b.1 : ℤ) * ((p0_400 : ℤ) - 200 * e56Z)

-- Wait: check `R5_ONE` in `bench_v7_fast.py`!!
-- STOP AND CHECK `R5_ONE` IN `bench_v7_fast.py` LINE 196 RIGHT NOW!!
-- `R5_ONE = [sym7_tf((m_root5 == rep5).astype(np.float64)) for rep5 in canon5_reps]`!!
-- WHOA!! `m_root5 == rep5` checks `root5Of g == root5Target b` (WHICH HAS `|autR5List b|` MULTIPLICITY UNDER `S_5`),
-- NOT `canonR5Type (root5Of g) == b` (WHICH WOULD HAVE `120` MULTIPLICITY FOR EVERY `b`!!)!!
-- WHAT A CATCH RIGHT AS WE WERE TYPING `rawWin5`!!
-- Look at `checkTab21B` in `Flag7CertEngineInit.lean`:
-- `winPN := (...).mulNat (2 * nAut)` — IT USED `2 * |autR5List b|`!!
-- That matches `if root5Of g = root5Target b` (`2 * |autR5List b|`), NOT `canonR5Type (root5Of g) = b` (`2 * 120`)!!
-- Thank goodness we caught that! Let's define `rawWin5B (b : Fin 14)` with `if root5Of g = root5Target b`!

def rawWin5B (b : Fin 14) (p0_400 p1_400 : Nat) (w_le w_ge : Nat) (g : Graph7) : ℤ :=
  if root5Of g = root5Target b then
    let e56Z : ℤ := if g.e56 then 1 else 0
    (w_le : ℤ) * (200 * e56Z - (p1_400 : ℤ)) + (w_ge : ℤ) * ((p0_400 : ℤ) - 200 * e56Z)
  else 0

def rawDeg6 (d : Deg6Cut) (g : Graph7) : ℤ :=
  if hb : d.b < 14 then
    if root5Of g = root5Target ⟨d.b, hb⟩ ∧ mask5N g.e05 g.e15 g.e25 g.e35 g.e45 = d.m0 then
      (500 : ℤ) * (if g.e56 then 1 else 0) - 181
    else 0
  else 0

def rawR5Cut (c : R5Cut) (p1_400 : Nat) (g : Graph7) : ℤ :=
  if hb : c.b < 14 then
    if root5Of g = root5Target ⟨c.b, hb⟩ then
      (valR5CutPN c p1_400 (mask5N g.e05 g.e15 g.e25 g.e35 g.e45)
                           (mask5N g.e06 g.e16 g.e26 g.e36 g.e46) g.e56).val
    else 0
  else 0

lemma sym7_rawWin5B_eq (b : Fin 14) (p0_400 p1_400 w_le w_ge : Nat) (g : Graph7) (htf : isTF7 g = true) :
    sym7 (rawWin5B b p0_400 p1_400 w_le w_ge) g = 2 * ∑ k : Fin 21,
      let gk := permGraph7 (perm21 k) g
      if b = canonR5Type (root5Of gk) then
        let e56Z : ℤ := if gk.e56 then 1 else 0
        ((autR5List b).length : ℤ) * ((w_le : ℤ) * (200 * e56Z - (p1_400 : ℤ)) + (w_ge : ℤ) * ((p0_400 : ℤ) - 200 * e56Z))
      else 0 := by
  dsimp only [sym7]
  rw [sum_perm7_eq_sum21, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  set gk := permGraph7 (perm21 k) g
  have htf_k : isTF7 gk = true := by
    rw [isTF7_iff] at htf ⊢
    intro i j l ⟨h1, h2, h3⟩; rw [adj7_permGraph7] at h1 h2 h3; exact htf _ _ _ ⟨h1, h2, h3⟩
  let valE : ℤ := (w_le : ℤ) * (200 * (if gk.e56 then 1 else 0) - (p1_400 : ℤ)) +
                  (w_ge : ℤ) * ((p0_400 : ℤ) - 200 * (if gk.e56 then 1 else 0))
  have hrew : ∀ (q : Equiv.Perm (Fin 5)) (sw : Bool),
      rawWin5B b p0_400 p1_400 w_le w_ge (permGraph7 (perm21 k * liftPerm5 q * swap56 sw) g) =
        rawR5 b (fun _ _ => valE) (permGraph7 (liftPerm5 q) gk) := fun q sw => by
    rw [← permGraph7_mul, ← permGraph7_mul]
    change rawWin5B b p0_400 p1_400 w_le w_ge (permGraph7 (swap56 sw) (permGraph7 (liftPerm5 q) gk)) = _
    generalize hgq : permGraph7 (liftPerm5 q) gk = gq
    have he56_q : gq.e56 = gk.e56 := by rw [← hgq]; rfl
    cases sw
    · dsimp only [swap56, rawWin5B, rawR5]; simp only [Bool.false_eq_true, ↓reduceIte, permGraph7_one, he56_q]; rfl
    · change rawWin5B b p0_400 p1_400 w_le w_ge (permGraph7 (Equiv.swap (5 : Fin 7) 6) gq) = _
      rw [permGraph7_swap56]; dsimp only [rawWin5B, rawR5, root5Of]; rw [he56_q]; rfl
  simp_rw [hrew, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Nat.cast_ofNat, sum_perm5_rawR5_eq b (fun _ _ => valE) gk (isTFR5_of_isTF7 gk htf_k)]
  by_cases hb : b = canonR5Type (root5Of gk)
  · simp [hb, symAutR5, valE]
  · simp [hb]

lemma sym7_rawDeg6_eq (d : Deg6Cut) (hb : d.b < 14) (g : Graph7) (htf : isTF7 g = true) :
    sym7 (rawDeg6 d) g = ∑ k : Fin 21,
      let gk := permGraph7 (perm21 k) g
      if (⟨d.b, hb⟩ : Fin 14) = canonR5Type (root5Of gk) then
        let g0 := permGraph7 (liftPerm5 (canonR5Perm (root5Of gk))) gk
        let m5 := mask5 g0.e05 g0.e15 g0.e25 g0.e35 g0.e45
        let m6 := mask5 g0.e06 g0.e16 g0.e26 g0.e36 g0.e46
        let degV : ℤ := 500 * (if gk.e56 then 1 else 0) - 181
        ((autR5List ⟨d.b, hb⟩).map fun π =>
          ((if (permMask5 π m5).1 = d.m0 then (1 : ℤ) else 0) +
           (if (permMask5 π m6).1 = d.m0 then (1 : ℤ) else 0)) * degV).sum
      else 0 := by
  dsimp only [sym7]
  rw [sum_perm7_eq_sum21]
  refine Finset.sum_congr rfl fun k _ => ?_
  set gk := permGraph7 (perm21 k) g
  have htf_k : isTF7 gk = true := by
    rw [isTF7_iff] at htf ⊢
    intro i j l ⟨h1, h2, h3⟩; rw [adj7_permGraph7] at h1 h2 h3; exact htf _ _ _ ⟨h1, h2, h3⟩
  let degV : ℤ := 500 * (if gk.e56 then 1 else 0) - 181
  let Wdeg : Fin 32 → Fin 32 → ℤ := fun i j =>
    ((if i.1 = d.m0 then (1 : ℤ) else 0) + (if j.1 = d.m0 then (1 : ℤ) else 0)) * degV
  have hpair : ∀ q : Equiv.Perm (Fin 5),
      ∑ sw : Bool, rawDeg6 d (permGraph7 (perm21 k * liftPerm5 q * swap56 sw) g) =
        rawR5 ⟨d.b, hb⟩ Wdeg (permGraph7 (liftPerm5 q) gk) := fun q => by
    rw [Fintype.sum_bool]
    simp_rw [← permGraph7_mul]
    change rawDeg6 d (permGraph7 (swap56 true) (permGraph7 (liftPerm5 q) gk)) +
           rawDeg6 d (permGraph7 (swap56 false) (permGraph7 (liftPerm5 q) gk)) = _
    generalize hgq : permGraph7 (liftPerm5 q) gk = gq
    have he56_q : gq.e56 = gk.e56 := by rw [← hgq]; rfl
    change rawDeg6 d (permGraph7 (Equiv.swap (5 : Fin 7) 6) gq) + rawDeg6 d (permGraph7 1 gq) = _
    rw [permGraph7_swap56, permGraph7_one]
    dsimp only [rawDeg6, rawR5, Wdeg, root5Of]
    simp only [hb, ↓reduceDIte, he56_q]
    by_cases hr : (Root5.mk gq.e01 gq.e02 gq.e03 gq.e04 gq.e12 gq.e13 gq.e14 gq.e23 gq.e24 gq.e34) = root5Target ⟨d.b, hb⟩
    · simp only [hr, true_and, ↓reduceIte]
      by_cases h6 : mask5N gq.e06 gq.e16 gq.e26 gq.e36 gq.e46 = d.m0 <;>
      by_cases h5 : mask5N gq.e05 gq.e15 gq.e25 gq.e35 gq.e45 = d.m0 <;>
      (simp [mask5, degV, h5, h6]; try ring)
    · simp [hr]
  simp_rw [hpair]
  rw [sum_perm5_rawR5_eq ⟨d.b, hb⟩ Wdeg gk (isTFR5_of_isTF7 gk htf_k)]
  rfl

lemma valR5CutPN_comm (c : R5Cut) (p1_400 m5 m6 : Nat) (e56 : Bool) :
    (valR5CutPN c p1_400 m6 m5 e56).val = (valR5CutPN c p1_400 m5 m6 e56).val := by
  dsimp only [valR5CutPN]
  generalize bit c.cellMask m5 = b5; generalize bit c.cellMask m6 = b6
  cases b5 <;> cases b6 <;> simp [beqB, Nat.add_comm, Nat.mul_comm]

lemma sym7_rawR5Cut_eq (c : R5Cut) (p1_400 : Nat) (hb : c.b < 14) (g : Graph7) (htf : isTF7 g = true) :
    sym7 (rawR5Cut c p1_400) g = 2 * ∑ k : Fin 21,
      let gk := permGraph7 (perm21 k) g
      if (⟨c.b, hb⟩ : Fin 14) = canonR5Type (root5Of gk) then
        let g0 := permGraph7 (liftPerm5 (canonR5Perm (root5Of gk))) gk
        let m5 := mask5 g0.e05 g0.e15 g0.e25 g0.e35 g0.e45
        let m6 := mask5 g0.e06 g0.e16 g0.e26 g0.e36 g0.e46
        ((autR5List ⟨c.b, hb⟩).map fun π =>
          (valR5CutPN c p1_400 (permMask5 π m5).1 (permMask5 π m6).1 gk.e56).val).sum
      else 0 := by
  dsimp only [sym7]
  rw [sum_perm7_eq_sum21, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  set gk := permGraph7 (perm21 k) g
  have htf_k : isTF7 gk = true := by
    rw [isTF7_iff] at htf ⊢
    intro i j l ⟨h1, h2, h3⟩; rw [adj7_permGraph7] at h1 h2 h3; exact htf _ _ _ ⟨h1, h2, h3⟩
  let Wcut : Fin 32 → Fin 32 → ℤ := fun i j => (valR5CutPN c p1_400 i.1 j.1 gk.e56).val
  have hsw : ∀ (q : Equiv.Perm (Fin 5)) (sw : Bool),
      rawR5Cut c p1_400 (permGraph7 (perm21 k * liftPerm5 q * swap56 sw) g) =
        rawR5 ⟨c.b, hb⟩ Wcut (permGraph7 (liftPerm5 q) gk) := fun q sw => by
    simp_rw [← permGraph7_mul]
    change rawR5Cut c p1_400 (permGraph7 (swap56 sw) (permGraph7 (liftPerm5 q) gk)) = _
    generalize hgq : permGraph7 (liftPerm5 q) gk = gq
    have he56_q : gq.e56 = gk.e56 := by rw [← hgq]; rfl
    cases sw
    · dsimp only [swap56, rawR5Cut, rawR5, Wcut]
      simp only [Bool.false_eq_true, ↓reduceIte, permGraph7_one, hb, ↓reduceDIte, mask5, he56_q]
    · change rawR5Cut c p1_400 (permGraph7 (Equiv.swap (5 : Fin 7) 6) gq) = _
      rw [permGraph7_swap56]
      dsimp only [rawR5Cut, rawR5, Wcut, root5Of, mask5]
      simp only [hb, ↓reduceDIte, he56_q]
      by_cases hr : (Root5.mk gq.e01 gq.e02 gq.e03 gq.e04 gq.e12 gq.e13 gq.e14 gq.e23 gq.e24 gq.e34) = root5Target ⟨c.b, hb⟩
      · simp only [hr, ↓reduceIte]; exact valR5CutPN_comm c p1_400 _ _ _
      · simp only [hr, ↓reduceIte]
  simp_rw [hsw, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Nat.cast_ofNat, sum_perm5_rawR5_eq ⟨c.b, hb⟩ Wcut gk (isTFR5_of_isTF7 gk htf_k)]
  rfl

/-! ### `V^7` Non-Positivity Proofs for `rawWin5B`, `rawDeg6`, `rawR5Cut` -/

lemma sum_rawWin5B_nonpos {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : Fin 14) (p0_400 p1_400 w_le w_ge : Nat)
    (hp_lo : (p0_400 : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤ 400 * (G.edgeSet.ncard : ℤ))
    (hp_hi : 400 * (G.edgeSet.ncard : ℤ) ≤ (p1_400 : ℤ) * (Fintype.card V : ℤ) ^ 2) :
    ∑ v : Fin 7 → V, rawWin5B b p0_400 p1_400 w_le w_ge (graph7Of G v) ≤ 0 := by
  classical
  rw [← Fintype.sum_equiv (equivFin7R5 V) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_nonpos fun r _ => ?_
  rw [Fintype.sum_prod_type]
  let rt : Root5 := ⟨decide (G.Adj r.1 r.2.1), decide (G.Adj r.1 r.2.2.1),
    decide (G.Adj r.1 r.2.2.2.1), decide (G.Adj r.1 r.2.2.2.2),
    decide (G.Adj r.2.1 r.2.2.1), decide (G.Adj r.2.1 r.2.2.2.1), decide (G.Adj r.2.1 r.2.2.2.2),
    decide (G.Adj r.2.2.1 r.2.2.2.1), decide (G.Adj r.2.2.1 r.2.2.2.2), decide (G.Adj r.2.2.2.1 r.2.2.2.2)⟩
  by_cases hrt : rt = root5Target b
  · have hrew : ∀ x y : V, rawWin5B b p0_400 p1_400 w_le w_ge (graph7Of G (equivFin7R5 V (r, x, y))) =
        (w_le : ℤ) * (200 * (if G.Adj x y then (1 : ℤ) else 0) - (p1_400 : ℤ)) +
        (w_ge : ℤ) * ((p0_400 : ℤ) - 200 * (if G.Adj x y then (1 : ℤ) else 0)) := fun x y => by
      dsimp only [rawWin5B]
      have hr0 : root5Of (graph7Of G (equivFin7R5 V (r, x, y))) = rt := rfl
      simp only [hr0, hrt, ↓reduceIte]
      by_cases ha : G.Adj x y <;> simp [graph7Of, equivFin7R5, ha]
    simp_rw [hrew]
    have h2E : (∑ x : V, ∑ y : V, if G.Adj x y then (1 : ℤ) else 0) = 2 * (G.edgeSet.ncard : ℤ) := by
      have hq := sum_pair_e56 G
      exact_mod_cast hq
    have h1 : (∑ _x : V, ∑ _y : V, (1 : ℤ)) = (Fintype.card V : ℤ) ^ 2 := by simp [sq]
    have heval : (∑ x : V, ∑ y : V,
        ((w_le : ℤ) * (200 * (if G.Adj x y then (1 : ℤ) else 0) - (p1_400 : ℤ)) +
         (w_ge : ℤ) * ((p0_400 : ℤ) - 200 * (if G.Adj x y then (1 : ℤ) else 0)))) =
        (w_le : ℤ) * (400 * (G.edgeSet.ncard : ℤ) - (p1_400 : ℤ) * (Fintype.card V : ℤ) ^ 2) +
        (w_ge : ℤ) * ((p0_400 : ℤ) * (Fintype.card V : ℤ) ^ 2 - 400 * (G.edgeSet.ncard : ℤ)) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, h2E]
      simp [sq]; ring
    rw [heval]
    have hw1 : (0 : ℤ) ≤ (w_le : ℤ) := Nat.cast_nonneg _
    have hw2 : (0 : ℤ) ≤ (w_ge : ℤ) := Nat.cast_nonneg _
    nlinarith
  · simp [rawWin5B, root5Of, graph7Of, equivFin7R5, rt, hrt]

lemma sum_rawDeg6_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      (1 / 40 : ℚ) * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (d : Deg6Cut) (hb : d.b < 14) :
    ∑ v : Fin 7 → V, rawDeg6 d (graph7Of G v) ≤ 0 := by
  rw [← Fintype.sum_equiv (equivFin7R5 V) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_nonpos fun r _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_nonpos fun v5 _ => ?_
  let rt : Root5 := ⟨decide (G.Adj r.1 r.2.1), decide (G.Adj r.1 r.2.2.1),
    decide (G.Adj r.1 r.2.2.2.1), decide (G.Adj r.1 r.2.2.2.2),
    decide (G.Adj r.2.1 r.2.2.1), decide (G.Adj r.2.1 r.2.2.2.1), decide (G.Adj r.2.1 r.2.2.2.2),
    decide (G.Adj r.2.2.1 r.2.2.2.1), decide (G.Adj r.2.2.1 r.2.2.2.2), decide (G.Adj r.2.2.2.1 r.2.2.2.2)⟩
  let m5 := mask5N (decide (G.Adj r.1 v5)) (decide (G.Adj r.2.1 v5)) (decide (G.Adj r.2.2.1 v5))
                   (decide (G.Adj r.2.2.2.1 v5)) (decide (G.Adj r.2.2.2.2 v5))
  by_cases hcnd : rt = root5Target ⟨d.b, hb⟩ ∧ m5 = d.m0
  · have hrew : ∀ v6 : V, rawDeg6 d (graph7Of G (equivFin7R5 V (r, v5, v6))) =
        500 * (if G.Adj v5 v6 then (1 : ℤ) else 0) - 181 := fun v6 => by
      dsimp only [rawDeg6]; simp only [hb, ↓reduceDIte]
      have h1 : root5Of (graph7Of G (equivFin7R5 V (r, v5, v6))) = rt := rfl
      have h2 : mask5N (graph7Of G (equivFin7R5 V (r, v5, v6))).e05
        (graph7Of G (equivFin7R5 V (r, v5, v6))).e15 (graph7Of G (equivFin7R5 V (r, v5, v6))).e25
        (graph7Of G (equivFin7R5 V (r, v5, v6))).e35 (graph7Of G (equivFin7R5 V (r, v5, v6))).e45 = m5 := rfl
      rw [h1, h2]; simp only [hcnd, and_self, ↓reduceIte]
      by_cases ha : G.Adj v5 v6 <;> simp [graph7Of, equivFin7R5, ha]
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdeg : (∑ v6 : V, if G.Adj v5 v6 then (1 : ℤ) else 0) =
        ((Finset.univ.filter (G.Adj v5)).card : ℤ) := by
      rw [← Finset.sum_filter]; simp
    rw [hdeg]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcap := deg_le_181_div_500_of_min_40 G hcf hn hmin v5
    have hcap_z : 500 * ((Finset.univ.filter (G.Adj v5)).card : ℤ) ≤ 181 * (Fintype.card V : ℤ) := by
      exact_mod_cast hcap
    linarith
  · have h0 : ∀ v6 : V, rawDeg6 d (graph7Of G (equivFin7R5 V (r, v5, v6))) = 0 := fun v6 => by
      dsimp only [rawDeg6]; simp only [hb, ↓reduceDIte]
      have h1 : root5Of (graph7Of G (equivFin7R5 V (r, v5, v6))) = rt := rfl
      have h2 : mask5N (graph7Of G (equivFin7R5 V (r, v5, v6))).e05
        (graph7Of G (equivFin7R5 V (r, v5, v6))).e15 (graph7Of G (equivFin7R5 V (r, v5, v6))).e25
        (graph7Of G (equivFin7R5 V (r, v5, v6))).e35 (graph7Of G (equivFin7R5 V (r, v5, v6))).e45 = m5 := rfl
      rw [h1, h2]; simp only [hcnd, ↓reduceIte]
    simp [h0]

private lemma arith_r5_kind1 {an ad u eU : ℚ} (han : 0 < an) (had : 0 < ad)
    (hf1 : (1 / 40 : ℚ) ≤ eU + ((181 / 500 : ℚ) / (4 * (an / ad))) * (1 / 2 - u + an / ad) ^ 2) :
    200 * an * ad - 4000 * an * ad * (2 * eU) -
      181 * ((ad + 2 * an) ^ 2 - 2 * ad * (ad + 2 * an) * (2 * u) + 4 * ad ^ 2 * u ^ 2) ≤ 0 := by
  have hm := mul_le_mul_of_nonneg_left hf1 (show (0 : ℚ) ≤ 8000 * an * ad by positivity)
  have hid : 8000 * an * ad * ((1 / 40 : ℚ) -
      (eU + ((181 / 500 : ℚ) / (4 * (an / ad))) * (1 / 2 - u + an / ad) ^ 2)) =
      200 * an * ad - 4000 * an * ad * (2 * eU) -
        181 * ((ad + 2 * an) ^ 2 - 2 * ad * (ad + 2 * an) * (2 * u) + 4 * ad ^ 2 * u ^ 2) := by
    field_simp [ne_of_gt han, ne_of_gt had]; ring
  linarith

private lemma arith_r5_kind2 {an ad u eU : ℚ} (han : 0 < an) (had : 0 < ad)
    (hf2 : 4 * u ^ 2 * (1 / 40 : ℚ) ≤ eU + ((181 / 500 : ℚ) / (4 * (an / ad))) * (1 / 2 - u + an / ad) ^ 2) :
    800 * an * ad * u ^ 2 - 4000 * an * ad * (2 * eU) -
      181 * ((ad + 2 * an) ^ 2 - 2 * ad * (ad + 2 * an) * (2 * u) + 4 * ad ^ 2 * u ^ 2) ≤ 0 := by
  have hm := mul_le_mul_of_nonneg_left hf2 (show (0 : ℚ) ≤ 8000 * an * ad by positivity)
  have hid : 8000 * an * ad * (4 * u ^ 2 * (1 / 40 : ℚ) -
      (eU + ((181 / 500 : ℚ) / (4 * (an / ad))) * (1 / 2 - u + an / ad) ^ 2)) =
      800 * an * ad * u ^ 2 - 4000 * an * ad * (2 * eU) -
        181 * ((ad + 2 * an) ^ 2 - 2 * ad * (ad + 2 * an) * (2 * u) + 4 * ad ^ 2 * u ^ 2) := by
    field_simp [ne_of_gt han, ne_of_gt had]; ring
  linarith

private lemma arith_r5_kind3 {an ad kink200 u eU : ℚ} (han : 0 < an) (had : 0 < ad)
    (hf3 : (4 * u - 1) * (1 / 40 : ℚ) ≤ eU + ((kink200 / 200) / (4 * (an / ad))) * (1 / 2 - u + an / ad) ^ 2) :
    80 * an * ad * (2 * (2 * u) - 1) - 1600 * an * ad * (2 * eU) -
      kink200 * ((ad + 2 * an) ^ 2 - 2 * ad * (ad + 2 * an) * (2 * u) + 4 * ad ^ 2 * u ^ 2) ≤ 0 := by
  have hm := mul_le_mul_of_nonneg_left hf3 (show (0 : ℚ) ≤ 3200 * an * ad by positivity)
  have hid : 3200 * an * ad * ((4 * u - 1) * (1 / 40 : ℚ) -
      (eU + ((kink200 / 200) / (4 * (an / ad))) * (1 / 2 - u + an / ad) ^ 2)) =
      80 * an * ad * (2 * (2 * u) - 1) - 1600 * an * ad * (2 * eU) -
        kink200 * ((ad + 2 * an) ^ 2 - 2 * ad * (ad + 2 * an) * (2 * u) + 4 * ad ^ 2 * u ^ 2) := by
    field_simp [ne_of_gt han, ne_of_gt had]; ring
  linarith

private lemma arith_r5_kind4 {an ad p1_400 u p eUW : ℚ} (han : 0 < an) (had : 0 < ad)
    (hcp : (1 / 40 : ℚ) * ((2 + 2 * (an / ad)) + (2 + 2 / (an / ad)) * (2 * u - 1) ^ 2) ≤
      p - eUW + ((an / ad) / 2 + (2 * u - 1) ^ 2 / (2 * (an / ad))) * (p1_400 / 400)) :
    (40 * an * (ad + an) - p1_400 * an ^ 2) +
      (40 * ad * (an + ad) - p1_400 * ad ^ 2) * (2 * u - 1) ^ 2 -
      400 * an * ad * (2 * p - 2 * eUW) ≤ 0 := by
  have hm := mul_le_mul_of_nonneg_left hcp (show (0 : ℚ) ≤ 800 * an * ad by positivity)
  have hid : 800 * an * ad * ((1 / 40 : ℚ) * ((2 + 2 * (an / ad)) + (2 + 2 / (an / ad)) * (2 * u - 1) ^ 2) -
      (p - eUW + ((an / ad) / 2 + (2 * u - 1) ^ 2 / (2 * (an / ad))) * (p1_400 / 400))) =
      (40 * an * (ad + an) - p1_400 * an ^ 2) +
        (40 * ad * (an + ad) - p1_400 * ad ^ 2) * (2 * u - 1) ^ 2 -
        400 * an * ad * (2 * p - 2 * eUW) := by
    field_simp [ne_of_gt han, ne_of_gt had]; ring
  linarith

private lemma valR5Cut_bool_eq_Q (kind an ad p1_400 : Nat) (b5 b6 e56 : Bool) :
    let in5N := if b5 then 1 else 0
    let in6N := if b6 then 1 else 0
    let uSum := in5N + in6N
    let u2 := in5N * in6N
    let eq56 := beqB b5 b6
    let euN := if e56 && b5 && b6 then 1 else 0
    let ha2 := ad + 2 * an
    let qu4PN : PN := ⟨ha2 * ha2 + 4 * ad * ad * u2, 2 * ad * ha2 * uSum⟩
    let pn : PN := match kind with
      | 1 => PN.sub ⟨200 * an * ad, 4000 * an * ad * euN⟩ (qu4PN.mulNat 181)
      | 2 => PN.sub ⟨800 * an * ad * u2, 4000 * an * ad * euN⟩ (qu4PN.mulNat 181)
      | 3 => PN.sub ⟨80 * an * ad * (2 * uSum), 80 * an * ad + 1600 * an * ad * euN⟩ (qu4PN.mulNat (p1_400 - 30))
      | _ =>
        let k1PN : PN := ⟨40 * an * (ad + an), p1_400 * an * an⟩
        let ks2Base : PN := ⟨40 * ad * (an + ad), p1_400 * ad * ad⟩
        let ks2PN : PN := if eq56 then ks2Base else ks2Base.negate
        let cutPN : PN := if e56 && eq56 then ⟨0, 400 * an * ad⟩ else PN.zero
        PN.add (PN.add k1PN ks2PN) cutPN
    let i5 : ℚ := if b5 then 1 else 0
    let i6 : ℚ := if b6 then 1 else 0
    let uS : ℚ := i5 + i6
    let u2Q : ℚ := i5 * i6
    let s2 : ℚ := (2 * i5 - 1) * (2 * i6 - 1)
    let ha2Q : ℚ := (ad : ℚ) + 2 * (an : ℚ)
    let qu4Q : ℚ := ha2Q ^ 2 - 2 * (ad : ℚ) * ha2Q * uS + 4 * (ad : ℚ) ^ 2 * u2Q
    let e56Q : ℚ := if e56 then 1 else 0
    let euQ : ℚ := if (e56 = true ∧ b5 = true ∧ b6 = true) then 1 else 0
    let euwQ : ℚ := if (e56 = true ∧ ((b5 = true ∧ ¬ b6 = true) ∨ (¬ b5 = true ∧ b6 = true))) then 1 else 0
    1 ≤ kind → kind ≤ 4 →
    (pn.val : ℚ) = match kind with
      | 1 => 200 * (an : ℚ) * ad - 4000 * (an : ℚ) * ad * euQ - 181 * qu4Q
      | 2 => 800 * (an : ℚ) * ad * u2Q - 4000 * (an : ℚ) * ad * euQ - 181 * qu4Q
      | 3 => 80 * (an : ℚ) * ad * (2 * uS - 1) - 1600 * (an : ℚ) * ad * euQ - ((p1_400 - 30 : Nat) : ℚ) * qu4Q
      | _ => (40 * (an : ℚ) * (ad + an) - (p1_400 : ℚ) * (an : ℚ) ^ 2) +
               (40 * (ad : ℚ) * (an + ad) - (p1_400 : ℚ) * (ad : ℚ) ^ 2) * s2 -
               400 * (an : ℚ) * ad * (e56Q - euwQ) := by
  dsimp only; intro hk1 hk4
  rcases (show kind = 1 ∨ kind = 2 ∨ kind = 3 ∨ kind = 4 by omega) with rfl | rfl | rfl | rfl <;>
  cases b5 <;> cases b6 <;> cases e56 <;>
  (simp [beqB, PN.sub, PN.add, PN.negate, PN.mulNat, PN.zero, PN.val]; try ring)

lemma sum_rawR5Cut_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      (1 / 40 : ℚ) * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (p1_400 : Nat)
    (hp_hi : 400 * (G.edgeSet.ncard : ℤ) ≤ (p1_400 : ℤ) * (Fintype.card V : ℤ) ^ 2)
    (c : R5Cut) (hb : c.b < 14) (hk1 : 1 ≤ c.kind) (hk4 : c.kind ≤ 4)
    (han : 0 < c.an) (had : 0 < c.ad) :
    ∑ v : Fin 7 → V, rawR5Cut c p1_400 (graph7Of G v) ≤ 0 := by
  rw [← Fintype.sum_equiv (equivFin7R5 V) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_nonpos fun r _ => ?_
  let rt : Root5 := ⟨decide (G.Adj r.1 r.2.1), decide (G.Adj r.1 r.2.2.1),
    decide (G.Adj r.1 r.2.2.2.1), decide (G.Adj r.1 r.2.2.2.2),
    decide (G.Adj r.2.1 r.2.2.1), decide (G.Adj r.2.1 r.2.2.2.1), decide (G.Adj r.2.1 r.2.2.2.2),
    decide (G.Adj r.2.2.1 r.2.2.2.1), decide (G.Adj r.2.2.1 r.2.2.2.2), decide (G.Adj r.2.2.2.1 r.2.2.2.2)⟩
  by_cases hrt : rt = root5Target ⟨c.b, hb⟩
  · suffices hq : ((∑ p56 : V × V, rawR5Cut c p1_400 (graph7Of G (equivFin7R5 V (r, p56))) : ℤ) : ℚ) ≤ 0 by
      exact_mod_cast hq
    push_cast
    let U : Finset V := Finset.univ.filter fun x =>
      bit c.cellMask (mask5N (decide (G.Adj r.1 x)) (decide (G.Adj r.2.1 x)) (decide (G.Adj r.2.2.1 x))
                             (decide (G.Adj r.2.2.2.1 x)) (decide (G.Adj r.2.2.2.2 x)))
    set n : ℚ := (Fintype.card V : ℚ)
    have hn_pos : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
    set u : ℚ := (U.card : ℚ) / n
    set p : ℚ := (G.edgeSet.ncard : ℚ) / n ^ 2
    set W := Finset.univ \ U
    set eU : ℚ := ((∑ x ∈ U, (U.filter (G.Adj x)).card : ℕ) : ℚ) / (2 * n ^ 2)
    set eUW : ℚ := ((∑ x ∈ U, (W.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    have han_q : (0 : ℚ) < (c.an : ℚ) := by exact_mod_cast han
    have had_q : (0 : ℚ) < (c.ad : ℚ) := by exact_mod_cast had
    have ha_pos : (0 : ℚ) < (c.an : ℚ) / (c.ad : ℚ) := div_pos han_q had_q
    have hdeg_all : ∀ v : V, ((Finset.univ.filter (G.Adj v)).card : ℚ) ≤ (181 / 500 : ℚ) * (Fintype.card V : ℚ) := by
      intro v
      have hcap : 500 * ((Finset.univ.filter (G.Adj v)).card : ℚ) ≤ 181 * (Fintype.card V : ℚ) := by
        exact_mod_cast deg_le_181_div_500_of_min_40 G hcf hn hmin v
      linarith
    have hpmax_q : (G.edgeSet.ncard : ℚ) ≤ ((p1_400 : ℚ) / 400) * (Fintype.card V : ℚ) ^ 2 := by
      have hq : 400 * (G.edgeSet.ncard : ℚ) ≤ (p1_400 : ℚ) * (Fintype.card V : ℚ) ^ 2 := by exact_mod_cast hp_hi
      linarith
    let inQ : V → ℚ := fun x => if x ∈ U then 1 else 0
    have hsum_in : ∑ x : V, inQ x = n * u := by
      dsimp only [inQ, u]; rw [sum_univ_ind]; field_simp [ne_of_gt hn_pos]
    have hsum_1 : (∑ _x : V, (1 : ℚ)) = n := by simp [n]
    have hs_1_pair : (∑ _p : V × V, (1 : ℚ)) = n ^ 2 := by rw [Fintype.sum_prod_type]; simp [n, sq]
    have hs_uSum : (∑ p56 : V × V, (inQ p56.1 + inQ p56.2)) = n ^ 2 * (2 * u) := by
      rw [Fintype.sum_prod_type]; simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum, hsum_in]; dsimp only [n]; ring
    have hs_u2 : (∑ p56 : V × V, (inQ p56.1 * inQ p56.2)) = n ^ 2 * u ^ 2 := by
      rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_in]; ring
    have hs_s2 : (∑ p56 : V × V, ((2 * inQ p56.1 - 1) * (2 * inQ p56.2 - 1))) = n ^ 2 * (2 * u - 1) ^ 2 := by
      have h1 : ∑ x : V, (2 * inQ x - 1) = n * (2 * u - 1) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_in, hsum_1]; ring
      rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul, h1]; ring
    let e56Q : V × V → ℚ := fun p56 => if G.Adj p56.1 p56.2 then 1 else 0
    let euQ : V × V → ℚ := fun p56 => if (G.Adj p56.1 p56.2 ∧ p56.1 ∈ U ∧ p56.2 ∈ U) then 1 else 0
    let euwQ : V × V → ℚ := fun p56 => if (G.Adj p56.1 p56.2 ∧ ((p56.1 ∈ U ∧ p56.2 ∉ U) ∨ (p56.1 ∉ U ∧ p56.2 ∈ U))) then 1 else 0
    have hdiv1 : ∀ X : ℚ, n ^ 2 * (X / n ^ 2) = X :=
      fun X => mul_div_cancel₀ X (pow_ne_zero 2 (ne_of_gt hn_pos))
    have hdiv2 : ∀ X : ℚ, n ^ 2 * (2 * (X / (2 * n ^ 2))) = X := fun X => by
      rw [← mul_assoc, mul_comm (n ^ 2) 2]
      exact mul_div_cancel₀ X (ne_of_gt (by positivity : (0 : ℚ) < 2 * n ^ 2))
    have hs_e56 : ∑ p56 : V × V, e56Q p56 = n ^ 2 * (2 * p) := by
      rw [Fintype.sum_prod_type]; dsimp only [e56Q, p]; rw [sum_pair_e56, ← mul_assoc, mul_comm (n ^ 2) 2, mul_assoc, hdiv1]
    have hs_eu : ∑ p56 : V × V, euQ p56 = n ^ 2 * (2 * eU) := by
      rw [Fintype.sum_prod_type]; dsimp only [euQ, eU]; rw [sum_pair_eU, hdiv2]
    have hs_euw : ∑ p56 : V × V, euwQ p56 = n ^ 2 * (2 * eUW) := by
      rw [Fintype.sum_prod_type]; dsimp only [euwQ, eUW, W]; rw [sum_pair_eUW, ← mul_assoc, mul_comm (n ^ 2) 2, mul_assoc, hdiv1]
    have hpt : ∀ p56 : V × V, (rawR5Cut c p1_400 (graph7Of G (equivFin7R5 V (r, p56))) : ℚ) =
        let uS := inQ p56.1 + inQ p56.2
        let u2 := inQ p56.1 * inQ p56.2
        let s2 := (2 * inQ p56.1 - 1) * (2 * inQ p56.2 - 1)
        let ha2 : ℚ := (c.ad : ℚ) + 2 * (c.an : ℚ)
        let qu4 : ℚ := ha2 ^ 2 - 2 * (c.ad : ℚ) * ha2 * uS + 4 * (c.ad : ℚ) ^ 2 * u2
        match c.kind with
        | 1 => 200 * (c.an : ℚ) * c.ad - 4000 * (c.an : ℚ) * c.ad * euQ p56 - 181 * qu4
        | 2 => 800 * (c.an : ℚ) * c.ad * u2 - 4000 * (c.an : ℚ) * c.ad * euQ p56 - 181 * qu4
        | 3 => 80 * (c.an : ℚ) * c.ad * (2 * uS - 1) - 1600 * (c.an : ℚ) * c.ad * euQ p56 -
                 ((p1_400 - 30 : Nat) : ℚ) * qu4
        | _ => (40 * (c.an : ℚ) * (c.ad + c.an) - (p1_400 : ℚ) * (c.an : ℚ) ^ 2) +
                 (40 * (c.ad : ℚ) * (c.an + c.ad) - (p1_400 : ℚ) * (c.ad : ℚ) ^ 2) * s2 -
                 400 * (c.an : ℚ) * c.ad * (e56Q p56 - euwQ p56) := by
      intro p56
      dsimp only [rawR5Cut]; simp only [hb, ↓reduceDIte]
      have hroot : root5Of (graph7Of G (equivFin7R5 V (r, p56))) = rt := rfl
      rw [hroot]; simp only [hrt, ↓reduceIte]
      have hmem : ∀ x : V, bit c.cellMask (mask5N (decide (G.Adj r.1 x)) (decide (G.Adj r.2.1 x))
        (decide (G.Adj r.2.2.1 x)) (decide (G.Adj r.2.2.2.1 x)) (decide (G.Adj r.2.2.2.2 x))) = decide (x ∈ U) :=
        fun x => by simp [U]
      change ((valR5CutPN c p1_400
        (mask5N (decide (G.Adj r.1 p56.1)) (decide (G.Adj r.2.1 p56.1))
          (decide (G.Adj r.2.2.1 p56.1)) (decide (G.Adj r.2.2.2.1 p56.1)) (decide (G.Adj r.2.2.2.2 p56.1)))
        (mask5N (decide (G.Adj r.1 p56.2)) (decide (G.Adj r.2.1 p56.2))
          (decide (G.Adj r.2.2.1 p56.2)) (decide (G.Adj r.2.2.2.1 p56.2)) (decide (G.Adj r.2.2.2.2 p56.2)))
        (decide (G.Adj p56.1 p56.2))).val : ℚ) = _
      dsimp only [valR5CutPN]
      rw [hmem p56.1, hmem p56.2]
      have hval := valR5Cut_bool_eq_Q c.kind c.an c.ad p1_400
        (decide (p56.1 ∈ U)) (decide (p56.2 ∈ U)) (decide (G.Adj p56.1 p56.2)) hk1 hk4
      rcases (show c.kind = 1 ∨ c.kind = 2 ∨ c.kind = 3 ∨ c.kind = 4 by omega) with hk | hk | hk | hk <;>
        rw [hk] at hval ⊢ <;> simpa only [inQ, e56Q, euQ, euwQ, decide_eq_true_eq] using hval
    simp_rw [hpt]
    have hs_const : ∀ C : ℚ, (∑ _p : V × V, C) = n ^ 2 * C := fun C => by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]; push_cast; dsimp only [n]; ring
    have hqu : (∑ x : V × V, (((c.ad : ℚ) + 2 * (c.an : ℚ)) ^ 2 -
        2 * (c.ad : ℚ) * ((c.ad : ℚ) + 2 * (c.an : ℚ)) * (inQ x.1 + inQ x.2) +
        4 * (c.ad : ℚ) ^ 2 * (inQ x.1 * inQ x.2))) =
        n ^ 2 * (((c.ad : ℚ) + 2 * (c.an : ℚ)) ^ 2 -
          2 * (c.ad : ℚ) * ((c.ad : ℚ) + 2 * (c.an : ℚ)) * (2 * u) + 4 * (c.ad : ℚ) ^ 2 * u ^ 2) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs_const, hs_uSum, hs_u2]; ring
    rcases (show c.kind = 1 ∨ c.kind = 2 ∨ c.kind = 3 ∨ c.kind = 4 by omega) with hk | hk | hk | hk <;> rw [hk]
    · simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs_const, hs_eu, hqu]
      have hf1 := (subset_internal_bound_5_deg G hn (c := 1 / 40) (D := 181 / 500) (by norm_num) (by norm_num) ha_pos hdeg_all hmin U).1
      have hm := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℚ) ≤ n ^ 2 by positivity) (arith_r5_kind1 han_q had_q hf1)
      linarith
    · simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs_u2, hs_eu, hqu]
      have hf2 := (subset_internal_bound_5_deg G hn (c := 1 / 40) (D := 181 / 500) (by norm_num) (by norm_num) ha_pos hdeg_all hmin U).2
      have hm := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℚ) ≤ n ^ 2 by positivity) (arith_r5_kind2 han_q had_q hf2)
      linarith
    · have huS2 : (∑ x : V × V, (2 * (inQ x.1 + inQ x.2) - 1)) = n ^ 2 * (2 * (2 * u) - 1) := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs_uSum, hs_1_pair]; ring
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, huS2, hs_eu, hqu]
      have hkink_le : 2 * ((G.edgeSet.ncard : ℚ) / n ^ 2) - 6 * (1 / 40 : ℚ) ≤ ((p1_400 - 30 : Nat) : ℚ) / 200 := by
        have hp_le : (G.edgeSet.ncard : ℚ) / n ^ 2 ≤ (p1_400 : ℚ) / 400 :=
          (div_le_iff₀ (show (0 : ℚ) < n ^ 2 by positivity)).mpr (by linarith [hpmax_q])
        by_cases h30 : 30 ≤ p1_400
        · rw [Nat.cast_sub h30]; push_cast; linarith
        · have hlt : (p1_400 : ℚ) ≤ 30 := by exact_mod_cast (by omega : p1_400 ≤ 30)
          have h0 : ((p1_400 - 30 : Nat) : ℚ) = 0 := by rw [show p1_400 - 30 = 0 by omega]; norm_num
          rw [h0]; linarith
      have hf3 := subset_internal_bound_5_kink G hn (c := 1 / 40) (kink := ((p1_400 - 30 : Nat) : ℚ) / 200)
        (by norm_num) (by positivity) ha_pos hkink_le hmin U
      have hm := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℚ) ≤ n ^ 2 by positivity) (arith_r5_kind3 han_q had_q hf3)
      linarith
    · have hpm : (∑ x : V × V, (e56Q x - euwQ x)) = n ^ 2 * (2 * p - 2 * eUW) := by
        rw [Finset.sum_sub_distrib, hs_e56, hs_euw]; ring
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hs_const, hs_s2, hpm]
      have hcp := cut_poly_of_subset G hn ha_pos hpmax_q hmin U
      have hm := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℚ) ≤ n ^ 2 by positivity) (arith_r5_kind4 han_q had_q hcp)
      linarith
  · simp [rawR5Cut, hb, root5Of, graph7Of, equivFin7R5, rt, hrt]

end

end Erdos128Flag7
