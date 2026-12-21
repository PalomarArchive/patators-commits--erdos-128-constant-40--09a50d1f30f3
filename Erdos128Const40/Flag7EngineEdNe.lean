module

public import Erdos128Const40.Flag7EngineA

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

namespace Erdos128Flag7

open Erdos128

noncomputable section

/-! ### `210`-Coset Functional & Exact Folded-Table Reduction (`sym7_raw210_eq`) -/

def rawEd3Ord (ec : Ed3Cert) (g : Graph7) : ℤ := (rawEd3OrdPN ec g).val
def rawNe3Ord (nc : Ne3Cert) (g : Graph7) : ℤ := (rawNe3OrdPN nc g).val

def raw210 (sd : SliceData7) (g : Graph7) : ℤ :=
  ((sd.ed3Certs.map fun ec => (ec.wt : ℤ) * rawEd3Ord ec g).sum) +
  ((sd.ne3Certs.map fun nc => (nc.wt : ℤ) * rawNe3Ord nc g).sum)

def raw210PN (sd : SliceData7) (g : Graph7) : PN :=
  if g.e01 then
    pnSumList (sd.ed3Certs.map fun ec => (rawEd3OrdPN ec g).mulNat ec.wt)
  else
    pnSumList (sd.ne3Certs.map fun nc => (rawNe3OrdPN nc g).mulNat nc.wt)

private lemma list_sum_int_eq_zero {α : Type*} (l : List α) (f : α → ℤ) (h : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a as_ ih =>
    simp [h a (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem a hx)]

private lemma dvd_of_mod_beq_zero {n m : ℕ} (h : Nat.beq (n % m) 0 = true) : m ∣ n :=
  Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h)

private lemma ble_of_le {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true :=
  Nat.ble_eq.mpr h

private lemma blt_of_lt {a b : ℕ} (h : a < b) : Nat.blt a b = true :=
  Nat.blt_eq.mpr h

private lemma pn_bnd_of_leb {x : PN} {M : Nat}
    (hlo : PN.zero.leb x = true) (hhi : x.leb (PN.ofNat M) = true) :
    0 ≤ (x.val : ℚ) ∧ (x.val : ℚ) ≤ (M : ℚ) := by
  have h1 := PN.val_le_of_leb hlo; rw [PN.zero_val] at h1
  have h2 := PN.val_le_of_leb hhi; rw [PN.ofNat_val] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma raw210PN_val (sd : SliceData7) (g : Graph7) :
    (raw210PN sd g).val = raw210 sd g := by
  dsimp only [raw210PN, raw210, rawEd3Ord, rawNe3Ord]
  cases he : g.e01
  · simp only [Bool.false_eq_true, ↓reduceIte, pnSumList_val, List.map_map]
    have hed0 : (sd.ed3Certs.map fun ec => (ec.wt : ℤ) * (rawEd3OrdPN ec g).val).sum = 0 :=
      list_sum_int_eq_zero _ _ fun ec _ => by dsimp only [rawEd3OrdPN]; rw [he]; rfl
    rw [hed0, zero_add]; congr 1
    exact List.map_congr_left fun nc _ => PN.mulNat_val _ _
  · simp only [↓reduceIte, pnSumList_val, List.map_map]
    have hne0 : (sd.ne3Certs.map fun nc => (nc.wt : ℤ) * (rawNe3OrdPN nc g).val).sum = 0 :=
      list_sum_int_eq_zero _ _ fun nc _ => by dsimp only [rawNe3OrdPN]; rw [he]; rfl
    rw [hne0, add_zero]; congr 1
    exact List.map_congr_left fun ec _ => PN.mulNat_val _ _

/-- Equivalence of two `Graph7`s on all edges inspected by `rawEd3OrdPN` and `rawNe3OrdPN`. -/
def eq210Rel (g1 g2 : Graph7) : Prop :=
  g1.e01 = g2.e01 ∧
  g1.e02 = g2.e02 ∧ g1.e12 = g2.e12 ∧
  g1.e03 = g2.e03 ∧ g1.e13 = g2.e13 ∧
  g1.e06 = g2.e06 ∧ g1.e16 = g2.e16 ∧
  g1.e45 = g2.e45 ∧
  (g1.e45 = true → g1.e04 = g2.e04 ∧ g1.e14 = g2.e14 ∧ g1.e05 = g2.e05 ∧ g1.e15 = g2.e15)

lemma eq210Rel_trans {a b c : Graph7} (h1 : eq210Rel a b) (h2 : eq210Rel b c) : eq210Rel a c := by
  rcases h1 with ⟨e01, e02, e12, e03, e13, e06, e16, e45, h45⟩
  rcases h2 with ⟨f01, f02, f12, f03, f13, f06, f16, f45, k45⟩
  refine ⟨e01.trans f01, e02.trans f02, e12.trans f12, e03.trans f03, e13.trans f13,
    e06.trans f06, e16.trans f16, e45.trans f45, fun ha => ?_⟩
  rcases h45 ha with ⟨x1, x2, x3, x4⟩
  rcases k45 (e45 ▸ ha) with ⟨y1, y2, y3, y4⟩
  exact ⟨x1.trans y1, x2.trans y2, x3.trans y3, x4.trans y4⟩

lemma edMonOrdBool_congr (m : Nat) {g1 g2 : Graph7} (h : eq210Rel g1 g2) :
    edMonOrdBool m g1 = edMonOrdBool m g2 := by
  rcases h with ⟨_, e02, e12, e03, e13, e06, e16, _, _⟩
  dsimp only [edMonOrdBool]
  rw [e02, e12, e03, e13, e06, e16]

lemma rawEd3OrdPN_congr (ec : Ed3Cert) {g1 g2 : Graph7} (h : eq210Rel g1 g2) :
    rawEd3OrdPN ec g1 = rawEd3OrdPN ec g2 := by
  have hm : ∀ m : Nat, edMonOrdBool m g1 = edMonOrdBool m g2 := fun m => edMonOrdBool_congr m h
  rcases h with ⟨e01, _, _, _, _, _, _, e45, h45⟩
  dsimp only [rawEd3OrdPN]
  rw [e01]
  cases he : g1.e45
  · rw [← e45, he]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    congr 2; refine List.map_congr_left fun m _ => by rw [hm m]
  · rcases h45 he with ⟨x04, x14, x05, x15⟩
    rw [← e45, he, x04, x14, x05, x15]
    congr 2; refine List.map_congr_left fun m _ => by rw [hm m]

lemma rawNe3OrdPN_congr (nc : Ne3Cert) {g1 g2 : Graph7} (h : eq210Rel g1 g2) :
    rawNe3OrdPN nc g1 = rawNe3OrdPN nc g2 := by
  rcases h with ⟨e01, e02, e12, e03, e13, e06, e16, e45, h45⟩
  dsimp only [rawNe3OrdPN]
  rw [e01, e02, e12, e03, e13, e06, e16]
  cases he : g1.e45
  · rw [← e45, he]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · rcases h45 he with ⟨x04, x14, x05, x15⟩
    rw [← e45, he, x04, x14, x05, x15]

lemma raw210PN_congr (sd : SliceData7) {g1 g2 : Graph7} (h : eq210Rel g1 g2) :
    raw210PN sd g1 = raw210PN sd g2 := by
  dsimp only [raw210PN]
  rw [h.1]
  cases g2.e01
  · simp only [Bool.false_eq_true, ↓reduceIte]; congr 1
    exact List.map_congr_left fun nc _ => by rw [rawNe3OrdPN_congr nc h]
  · simp only [↓reduceIte]; congr 1
    exact List.map_congr_left fun ec _ => by rw [rawEd3OrdPN_congr ec h]

private lemma permH24P_blocks (h : Fin 24) :
    let p := permH24P h.1
    ((p.p0 = 0 ∧ p.p1 = 1) ∨ (p.p0 = 1 ∧ p.p1 = 0)) ∧
    (p.p2 = 2 ∨ p.p2 = 3 ∨ p.p2 = 6) ∧
    (p.p3 = 2 ∨ p.p3 = 3 ∨ p.p3 = 6) ∧
    (p.p6 = 2 ∨ p.p6 = 3 ∨ p.p6 = 6) ∧
    ((p.p4 = 4 ∧ p.p5 = 5) ∨ (p.p4 = 5 ∧ p.p5 = 4)) := by
  revert h; decide

lemma eq210Rel_permH24P (h : Fin 24) {g1 g2 : Graph7} (he : eq210Rel g1 g2) :
    eq210Rel (permGraph7P (permH24P h.1) g1) (permGraph7P (permH24P h.1) g2) := by
  rcases permH24P_blocks h with ⟨h01, h2, h3, h6, h45p⟩
  rcases he with ⟨e01, e02, e12, e03, e13, e06, e16, e45, h45⟩
  have hadj236 : ∀ (u : Nat), (u = 0 ∨ u = 1) → ∀ (v : Nat), (v = 2 ∨ v = 3 ∨ v = 6) →
      adj7N g1 u v = adj7N g2 u v := by
    intro u hu v hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      dsimp only [adj7N] <;> assumption
  have he01' : (permGraph7P (permH24P h.1) g1).e01 = (permGraph7P (permH24P h.1) g2).e01 := by
    dsimp only [permGraph7P]
    rcases h01 with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩ <;> rw [hp0, hp1] <;> exact e01
  have he45_1 : (permGraph7P (permH24P h.1) g1).e45 = g1.e45 := by
    dsimp only [permGraph7P]
    rcases h45p with ⟨hp4, hp5⟩ | ⟨hp4, hp5⟩ <;> rw [hp4, hp5] <;> rfl
  have he45_2 : (permGraph7P (permH24P h.1) g2).e45 = g2.e45 := by
    dsimp only [permGraph7P]
    rcases h45p with ⟨hp4, hp5⟩ | ⟨hp4, hp5⟩ <;> rw [hp4, hp5] <;> rfl
  have hp0_01 : (permH24P h.1).p0 = 0 ∨ (permH24P h.1).p0 = 1 := by
    rcases h01 with ⟨hp0, _⟩ | ⟨hp0, _⟩ <;> [exact Or.inl hp0; exact Or.inr hp0]
  have hp1_01 : (permH24P h.1).p1 = 0 ∨ (permH24P h.1).p1 = 1 := by
    rcases h01 with ⟨_, hp1⟩ | ⟨_, hp1⟩ <;> [exact Or.inr hp1; exact Or.inl hp1]
  refine ⟨he01',
    hadj236 _ hp0_01 _ h2, hadj236 _ hp1_01 _ h2,
    hadj236 _ hp0_01 _ h3, hadj236 _ hp1_01 _ h3,
    hadj236 _ hp0_01 _ h6, hadj236 _ hp1_01 _ h6,
    by rw [he45_1, he45_2, e45], fun hh45 => ?_⟩
  rw [he45_1] at hh45
  rcases h45 hh45 with ⟨x04, x14, x05, x15⟩
  have hadj45 : ∀ (u : Nat), (u = 0 ∨ u = 1) → ∀ (v : Nat), (v = 4 ∨ v = 5) →
      adj7N g1 u v = adj7N g2 u v := by
    intro u hu v hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      dsimp only [adj7N] <;> assumption
  have hp4_45 : (permH24P h.1).p4 = 4 ∨ (permH24P h.1).p4 = 5 := by
    rcases h45p with ⟨hp4, _⟩ | ⟨hp4, _⟩ <;> [exact Or.inl hp4; exact Or.inr hp4]
  have hp5_45 : (permH24P h.1).p5 = 4 ∨ (permH24P h.1).p5 = 5 := by
    rcases h45p with ⟨_, hp5⟩ | ⟨_, hp5⟩ <;> [exact Or.inr hp5; exact Or.inl hp5]
  exact ⟨hadj45 _ hp0_01 _ hp4_45, hadj45 _ hp1_01 _ hp4_45,
         hadj45 _ hp0_01 _ hp5_45, hadj45 _ hp1_01 _ hp5_45⟩

lemma mulH24_spec (a b : Fin 24) :
    mulH24N a.1 b.1 < 24 ∧ (permH24P a.1).comp (permH24P b.1) = permH24P (mulH24N a.1 b.1) := by
  have h1 := List.all_eq_true.mp t_H24_closed a.1 (List.mem_range.mpr a.2)
  have h2 := List.all_eq_true.mp h1 b.1 (List.mem_range.mpr b.2)
  simp only [Bool.and_eq_true] at h2
  refine ⟨lt_of_blt h2.1, ?_⟩
  have heq : ∀ p q : Perm7, perm7Eqb p q = true → p = q := by
    rintro ⟨a0,a1,a2,a3,a4,a5,a6⟩ ⟨b0,b1,b2,b3,b4,b5,b6⟩ h
    simp only [perm7Eqb, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
  exact heq _ _ h2.2

def mulH24 (a b : Fin 24) : Fin 24 := ⟨mulH24N a.1 b.1, (mulH24_spec a b).1⟩

lemma permGraph7P_mulH24 (a b : Fin 24) (g : Graph7) :
    permGraph7P (permH24P (mulH24 a b).1) g =
      permGraph7P (permH24P b.1) (permGraph7P (permH24P a.1) g) := by
  have hc : permH24P (mulH24 a b).1 = (permH24P a.1).comp (permH24P b.1) :=
    (mulH24_spec a b).2.symm
  rw [hc]
  have ha : (permH24P a.1).isBij = true :=
    List.all_eq_true.mp permH24P_bij a.1 (List.mem_range.mpr a.2)
  have hb : (permH24P b.1).isBij = true :=
    List.all_eq_true.mp permH24P_bij b.1 (List.mem_range.mpr b.2)
  have hcomp : ((permH24P a.1).comp (permH24P b.1)).isBij = true := by
    rw [(mulH24_spec a b).2]
    exact List.all_eq_true.mp permH24P_bij (mulH24 a b).1 (List.mem_range.mpr (mulH24 a b).2)
  rw [← permGraph7_toEquiv _ hcomp, ← permGraph7_toEquiv _ ha, ← permGraph7_toEquiv _ hb]
  have hmul_eq : ((permH24P a.1).comp (permH24P b.1)).toEquiv hcomp =
      (permH24P a.1).toEquiv ha * (permH24P b.1).toEquiv hb := by
    have h1 : Perm7.ofEquiv (((permH24P a.1).comp (permH24P b.1)).toEquiv hcomp) =
        Perm7.ofEquiv ((permH24P a.1).toEquiv ha * (permH24P b.1).toEquiv hb) := by
      rw [Perm7.ofEquiv_toEquiv, Perm7.ofEquiv_mul, Perm7.ofEquiv_toEquiv, Perm7.ofEquiv_toEquiv]
    rcases Perm7.mk.inj h1 with ⟨h0, h1', h2, h3, h4, h5, h6⟩
    ext i; fin_cases i <;> assumption
  rw [hmul_eq, ← permGraph7_mul]

lemma mulH24_left_bijective (a : Fin 24) : Function.Bijective (mulH24 a) := by
  refine Finite.injective_iff_bijective.mp fun b1 b2 h => ?_
  have hdec : ∀ (x y1 y2 : Fin 24), mulH24N x.1 y1.1 = mulH24N x.1 y2.1 → y1 = y2 := by decide
  exact hdec a b1 b2 (congrArg Fin.val h)

lemma rep210_norm_spec (g : Graph7) :
    st236Of g < 20 ∧ st45Of g < 11 ∧
    ∃ h0 : Fin 24, eq210Rel (permGraph7P (permH24P h0.1) g) (repGraph210 g.e01 (st236Of g) (st45Of g)) := by
  have hp01_lt : ∀ a b : Bool, part01N a b < 4 := by intro a b; cases a <;> cases b <;> decide
  have hp_bit : ∀ a b : Bool, partBit0 (part01N a b) = a ∧ partBit1 (part01N a b) = b := by
    intro a b; cases a <;> cases b <;> decide
  let p2 := part01N g.e02 g.e12
  let p3 := part01N g.e03 g.e13
  let p6 := part01N g.e06 g.e16
  let p4 := part01N g.e04 g.e14
  let p5 := part01N g.e05 g.e15
  let m236 := p2 * 16 + p3 * 4 + p6
  let m45 := p4 * 4 + p5
  have hm236 : m236 < 64 := by
    have := hp01_lt g.e02 g.e12; have := hp01_lt g.e03 g.e13; have := hp01_lt g.e06 g.e16
    dsimp only [m236, p2, p3, p6]; omega
  have hm45 : m45 < 16 := by
    have := hp01_lt g.e04 g.e14; have := hp01_lt g.e05 g.e15
    dsimp only [m45, p4, p5]; omega
  have ht1 := List.all_eq_true.mp t_rep210_norm m236 (List.mem_range.mpr hm236)
  simp only [Bool.and_eq_true] at ht1
  rcases ht1 with ⟨⟨hs236_b, _⟩, ht2⟩
  have ht3 := List.all_eq_true.mp ht2 m45 (List.mem_range.mpr hm45)
  simp only [Bool.and_eq_true] at ht3
  rcases ht3 with ⟨⟨hs45_b, hh_b⟩, ht4⟩
  have hs236_lt : st236Of g < 20 := lt_of_blt hs236_b
  have hs45_lt : st45Of g < 11 := by
    dsimp only [st45Of]; cases g.e45
    · simp
    · exact lt_of_blt hs45_b
  have he01_mem : g.e01 ∈ ([false, true] : List Bool) := by cases g.e01 <;> simp
  have he45_mem : g.e45 ∈ ([false, true] : List Bool) := by cases g.e45 <;> simp
  have ht5 := List.all_eq_true.mp (List.all_eq_true.mp ht4 g.e01 he01_mem) g.e45 he45_mem
  have hdiv : (m236 / 16) % 4 = p2 ∧ (m236 / 4) % 4 = p3 ∧ m236 % 4 = p6 ∧
      (m45 / 4) % 4 = p4 ∧ m45 % 4 = p5 := by
    have := hp01_lt g.e02 g.e12; have := hp01_lt g.e03 g.e13; have := hp01_lt g.e06 g.e16
    have := hp01_lt g.e04 g.e14; have := hp01_lt g.e05 g.e15
    dsimp only [m236, m45]; omega
  rcases hdiv with ⟨hd2, hd3, hd6, hd4, hd5⟩
  rw [hd4, hd5] at hh_b
  rw [hd2, hd3, hd6, hd4, hd5] at ht5
  let h0 : Fin 24 := ⟨mulH24N (witSort236H m236) (if Nat.ble p4 p5 then 0 else 6), lt_of_blt hh_b⟩
  let g_proj : Graph7 := ⟨g.e01, partBit0 p2, partBit0 p3, partBit0 p4, partBit0 p5, partBit0 p6,
    partBit1 p2, partBit1 p3, partBit1 p4, partBit1 p5, partBit1 p6,
    false, false, false, false, false, false, false, g.e45, false, false⟩
  have h_g_proj : eq210Rel g g_proj := by
    refine ⟨rfl, (hp_bit _ _).1.symm, (hp_bit _ _).2.symm, (hp_bit _ _).1.symm, (hp_bit _ _).2.symm,
      (hp_bit _ _).1.symm, (hp_bit _ _).2.symm, rfl, fun _ =>
      ⟨(hp_bit _ _).1.symm, (hp_bit _ _).2.symm, (hp_bit _ _).1.symm, (hp_bit _ _).2.symm⟩⟩
  have hbeq_eq : ∀ a b : Bool, beqB a b = true → a = b := by
    intro a b h; cases a <;> cases b <;> first | rfl | cases h
  simp only [Bool.and_eq_true] at ht5
  rcases ht5 with ⟨⟨⟨⟨⟨⟨⟨⟨b01, b02⟩, b12⟩, b03⟩, b13⟩, b06⟩, b16⟩, b45⟩, b_rest⟩
  have hst45_eq : (if g.e45 then 1 + pair4Of16 m45 else 0) = st45Of g := rfl
  have h_proj_rep : eq210Rel (permGraph7P (permH24P h0.1) g_proj) (repGraph210 g.e01 (st236Of g) (st45Of g)) := by
    rw [hst45_eq] at b01 b02 b12 b03 b13 b06 b16 b45 b_rest
    refine ⟨hbeq_eq _ _ b01, hbeq_eq _ _ b02, hbeq_eq _ _ b12, hbeq_eq _ _ b03, hbeq_eq _ _ b13,
      hbeq_eq _ _ b06, hbeq_eq _ _ b16, hbeq_eq _ _ b45, fun hh => ?_⟩
    have he45_t : g.e45 = true := by
      have : (permGraph7P (permH24P h0.1) g_proj).e45 = g.e45 := by
        rcases (permH24P_blocks h0).2.2.2.2 with ⟨hp4, hp5⟩ | ⟨hp4, hp5⟩ <;>
          dsimp only [permGraph7P] <;> rw [hp4, hp5] <;> rfl
      rwa [← this]
    rw [he45_t] at b_rest
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at b_rest
    rcases b_rest with ⟨⟨⟨c04, c14⟩, c05⟩, c15⟩
    dsimp only [g_proj, st236Of]; rw [he45_t]
    exact ⟨hbeq_eq _ _ c04, hbeq_eq _ _ c14, hbeq_eq _ _ c05, hbeq_eq _ _ c15⟩
  exact ⟨hs236_lt, hs45_lt, h0, eq210Rel_trans (eq210Rel_permH24P h0 h_g_proj) h_proj_rep⟩

lemma sum_range_eq_fin_sum {n : ℕ} (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton, List.sum_singleton,
      Fin.sum_univ_castSucc]
    rfl

lemma sym7_raw210_eq (sd : SliceData7) (htab : checkTab210 sd = true) (g : Graph7) :
    sym7 (raw210 sd) g = ∑ k : Fin 210, (evalSlot210PN sd (permGraph7 (perm210 k) g)).val := by
  dsimp only [sym7]
  rw [sum_perm7_eq_sum210]
  refine Finset.sum_congr rfl fun k _ => ?_
  set gk := permGraph7 (perm210 k) g
  rcases rep210_norm_spec gk with ⟨hs236, hs45, h0, hrel0⟩
  have hrew1 : ∀ h : Fin 24,
      raw210 sd (permGraph7 (perm210 k * permH24 h) g) =
        (raw210PN sd (permGraph7P (permH24P h.1) gk)).val := fun h => by
    rw [← permGraph7_mul, ← raw210PN_val]
    dsimp only [permH24]; rw [permGraph7_toEquiv]
  simp_rw [hrew1]
  let bij : Fin 24 ≃ Fin 24 := Equiv.ofBijective (mulH24 h0) (mulH24_left_bijective h0)
  rw [← Fintype.sum_equiv bij _ _ (fun _ => rfl)]
  have hrew2 : ∀ b : Fin 24,
      (raw210PN sd (permGraph7P (permH24P (bij b).1) gk)).val =
        (raw210PN sd (permGraph7P (permH24P b.1) (repGraph210 gk.e01 (st236Of gk) (st45Of gk)))).val := fun b => by
    change (raw210PN sd (permGraph7P (permH24P (mulH24 h0 b).1) gk)).val = _
    rw [permGraph7P_mulH24 h0 b gk, raw210PN_congr sd (eq210Rel_permH24P b hrel0)]
  simp_rw [hrew2]
  rw [← sum_range_eq_fin_sum (fun b =>
    (raw210PN sd (permGraph7P (permH24P b) (repGraph210 gk.e01 (st236Of gk) (st45Of gk)))).val)]
  have ht1 := List.all_eq_true.mp htab (st236Of gk) (List.mem_range.mpr hs236)
  have ht2 := List.all_eq_true.mp ht1 (st45Of gk) (List.mem_range.mpr hs45)
  simp only [Bool.and_eq_true] at ht2
  dsimp only [evalSlot210PN]
  cases gk.e01
  · rw [PN.val_eq_of_eqb ht2.2, pnSumList_val, List.map_map]; rfl
  · rw [PN.val_eq_of_eqb ht2.1, pnSumList_val, List.map_map]; rfl

/-! ### Exact Polar-Blossom Simplicial Bernstein Polynomial Identities (`10`-Term Triangle & `20`-Term Tetrahedron) -/

def evalEdHomQ (p : Nat → ℚ) (x y z : ℚ) : ℚ :=
  p 0 * z ^ 3 +
  p 1 * (y * z ^ 2) + p 2 * (x * z ^ 2) +
  p 3 * (y ^ 2 * z) + p 4 * (x * y * z) + p 5 * (x ^ 2 * z) +
  p 6 * y ^ 3 + p 7 * (x * y ^ 2) + p 8 * (x ^ 2 * y) + p 9 * x ^ 3

lemma evalEdHomPN_val_Q (p : Nat → PN) (x y z : PN) :
    ((evalEdHomPN p x y z).val : ℚ) =
      evalEdHomQ (fun m => ((p m).val : ℚ)) (x.val : ℚ) (y.val : ℚ) (z.val : ℚ) := by
  dsimp only [evalEdHomPN, evalEdHomQ]
  simp only [pnSumList, PN.add_val, PN.mul_val, PN.zero_val]
  push_cast; ring

def bernTriWeights (l0 l1 l2 : ℚ) : List ℚ :=
  [l0 ^ 3, 3 * l0 ^ 2 * l1, 3 * l0 ^ 2 * l2, 3 * l0 * l1 ^ 2, 6 * l0 * l1 * l2,
   3 * l0 * l2 ^ 2, l1 ^ 3, 3 * l1 ^ 2 * l2, 3 * l1 * l2 ^ 2, l2 ^ 3]

def dotListPNQ : List PN → List ℚ → ℚ
  | [], _ => 0
  | _, [] => 0
  | a :: as_, w :: ws => (a.val : ℚ) * w + dotListPNQ as_ ws

lemma bernTriWeights_nonneg {l0 l1 l2 : ℚ} (h0 : 0 ≤ l0) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) :
    ∀ w ∈ bernTriWeights l0 l1 l2, 0 ≤ w := by
  intro w hw
  simp only [bernTriWeights, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> positivity

lemma bernTriWeights_sum (l0 l1 l2 : ℚ) :
    (bernTriWeights l0 l1 l2).sum = (l0 + l1 + l2) ^ 3 := by
  dsimp only [bernTriWeights]; simp only [List.sum_cons, List.sum_nil]; ring

lemma dotListPNQ_le_of_zipLe {as_ bs : List PN} {ws : List ℚ}
    (hle : listZipLePN as_ bs = true) (hnn : ∀ w ∈ ws, 0 ≤ w) :
    dotListPNQ as_ ws ≤ dotListPNQ bs ws := by
  induction as_ generalizing bs ws with
  | nil =>
    cases bs with
    | nil => simp [dotListPNQ]
    | cons _ _ => cases hle
  | cons a at_ ih =>
    cases bs with
    | nil => cases hle
    | cons b bt =>
      simp only [listZipLePN, Bool.and_eq_true] at hle
      cases ws with
      | nil => simp [dotListPNQ]
      | cons w wt =>
        dsimp only [dotListPNQ]
        have hab : (a.val : ℚ) ≤ (b.val : ℚ) := by exact_mod_cast PN.val_le_of_leb hle.1
        have hw0 : 0 ≤ w := hnn w (List.mem_cons_self ..)
        have htail := ih hle.2 (fun u hu => hnn u (List.mem_cons_of_mem w hu))
        nlinarith

lemma dotListPNQ_le_cap {as_ : List PN} {cap : PN} {ws : List ℚ}
    (hall : as_.all (fun v => v.leb cap) = true) (hnn : ∀ w ∈ ws, 0 ≤ w) :
    dotListPNQ as_ ws ≤ (cap.val : ℚ) * (ws.take as_.length).sum := by
  induction as_ generalizing ws with
  | nil => simp [dotListPNQ]
  | cons a at_ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases ws with
    | nil => simp [dotListPNQ]
    | cons w wt =>
      dsimp only [dotListPNQ, List.length_cons, List.take_succ_cons, List.sum_cons]
      have hac : (a.val : ℚ) ≤ (cap.val : ℚ) := by exact_mod_cast PN.val_le_of_leb hall.1
      have hw0 : 0 ≤ w := hnn w (List.mem_cons_self ..)
      have htail := ih hall.2 (fun u hu => hnn u (List.mem_cons_of_mem w hu))
      nlinarith

lemma dotListPNQ_replicate_zero : ∀ (n : ℕ) (ws : List ℚ),
    dotListPNQ (List.replicate n PN.zero) ws = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: ws => by simp [List.replicate_succ, dotListPNQ, PN.zero_val, dotListPNQ_replicate_zero n ws]

lemma dotListPNQ_addScaled (wt : Nat) : ∀ (as_ bs : List PN) (ws : List ℚ),
    as_.length = bs.length → bs.length = ws.length →
    dotListPNQ (listAddScaledPN wt as_ bs) ws = dotListPNQ as_ ws + (wt : ℚ) * dotListPNQ bs ws
  | [], [], [] => fun _ _ => by simp [listAddScaledPN, dotListPNQ]
  | [], [], _ :: _ => fun _ h => by cases h
  | a :: at_, b :: bt, w :: wt_ => fun h1 h2 => by
    dsimp only [listAddScaledPN, dotListPNQ]
    rw [PN.add_val, PN.mulNat_val]; push_cast
    rw [dotListPNQ_addScaled wt at_ bt wt_ (Nat.succ.inj h1) (Nat.succ.inj h2)]; ring
  | [], _ :: _, _ => fun h _ => by cases h
  | _ :: _, [], _ => fun h _ => by cases h
  | _ :: _, _ :: _, [] => fun _ h => by cases h

lemma blossom6EdTriList_dot (p : Nat → PN) (swXY : Bool)
    (x0 y0 x1 y1 x2 y2 den : Nat) (l0 l1 l2 : ℚ) :
    let xQ : ℚ := l0 * (x0 : ℚ) + l1 * (x1 : ℚ) + l2 * (x2 : ℚ)
    let yQ : ℚ := l0 * (y0 : ℚ) + l1 * (y1 : ℚ) + l2 * (y2 : ℚ)
    let zQ : ℚ := (l0 + l1 + l2) * (den : ℚ)
    let pQ : Nat → ℚ := fun m => ((p m).val : ℚ)
    dotListPNQ (blossom6EdTriList p swXY x0 y0 x1 y1 x2 y2 den) (bernTriWeights l0 l1 l2) =
      6 * (if swXY then evalEdHomQ pQ yQ xQ zQ else evalEdHomQ pQ xQ yQ zQ) := by
  cases swXY <;> {
    dsimp only [blossom6EdTriList, bernTriWeights, dotListPNQ]
    simp only [↓reduceIte, Bool.false_eq_true, PN.mulNat_val, PN.add_val, PN.sub_val]
    push_cast
    simp only [evalEdHomPN_val_Q, PN.add_val, PN.sub_val, PN.ofNat_val, PN.zero_val]
    push_cast
    dsimp only [evalEdHomQ]
    ring
  }

lemma blossom6QuadTriList_dot (a0 a1 a2 b0 b1 b2 : PN) (l0 l1 l2 : ℚ) :
    dotListPNQ (blossom6QuadTriList a0 a1 a2 b0 b1 b2) (bernTriWeights l0 l1 l2) =
      6 * (l0 + l1 + l2) *
        (l0 * (a0.val : ℚ) + l1 * (a1.val : ℚ) + l2 * (a2.val : ℚ)) *
        (l0 * (b0.val : ℚ) + l1 * (b1.val : ℚ) + l2 * (b2.val : ℚ)) := by
  dsimp only [blossom6QuadTriList, bernTriWeights, dotListPNQ]
  simp only [PN.mulNat_val, PN.add_val, PN.sub_val, PN.mul_val]
  push_cast; ring

def evalNeHomQ (p : Nat → ℚ) (a b i w : ℚ) : ℚ :=
  p 0 * a ^ 3 + p 1 * (a ^ 2 * b) + p 2 * (a ^ 2 * i) + p 3 * (a ^ 2 * w) +
  p 4 * (a * b ^ 2) + p 5 * (a * b * i) + p 6 * (a * b * w) +
  p 7 * (a * i ^ 2) + p 8 * (a * i * w) + p 9 * (a * w ^ 2) +
  p 10 * b ^ 3 + p 11 * (b ^ 2 * i) + p 12 * (b ^ 2 * w) +
  p 13 * (b * i ^ 2) + p 14 * (b * i * w) + p 15 * (b * w ^ 2) +
  p 16 * i ^ 3 + p 17 * (i ^ 2 * w) + p 18 * (i * w ^ 2) +
  p 19 * w ^ 3

lemma evalNeHomPN_val_Q (p : Nat → PN) (a b i w : PN) :
    ((evalNeHomPN p a b i w).val : ℚ) =
      evalNeHomQ (fun m => ((p m).val : ℚ)) (a.val : ℚ) (b.val : ℚ) (i.val : ℚ) (w.val : ℚ) := by
  dsimp only [evalNeHomPN, evalNeHomQ]
  simp only [pnSumList, PN.add_val, PN.mul_val, PN.zero_val]
  push_cast; ring

def bernTetWeights (l0 l1 l2 l3 : ℚ) : List ℚ :=
  [l0 ^ 3, 3 * l0 ^ 2 * l1, 3 * l0 ^ 2 * l2, 3 * l0 ^ 2 * l3,
   3 * l0 * l1 ^ 2, 6 * l0 * l1 * l2, 6 * l0 * l1 * l3,
   3 * l0 * l2 ^ 2, 6 * l0 * l2 * l3, 3 * l0 * l3 ^ 2,
   l1 ^ 3, 3 * l1 ^ 2 * l2, 3 * l1 ^ 2 * l3,
   3 * l1 * l2 ^ 2, 6 * l1 * l2 * l3, 3 * l1 * l3 ^ 2,
   l2 ^ 3, 3 * l2 ^ 2 * l3, 3 * l2 * l3 ^ 2, l3 ^ 3]

lemma bernTetWeights_nonneg {l0 l1 l2 l3 : ℚ} (h0 : 0 ≤ l0) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) (h3 : 0 ≤ l3) :
    ∀ w ∈ bernTetWeights l0 l1 l2 l3, 0 ≤ w := by
  intro w hw
  simp only [bernTetWeights, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> positivity

lemma bernTetWeights_sum (l0 l1 l2 l3 : ℚ) :
    (bernTetWeights l0 l1 l2 l3).sum = (l0 + l1 + l2 + l3) ^ 3 := by
  dsimp only [bernTetWeights]; simp only [List.sum_cons, List.sum_nil]; ring

lemma blossom6NeTetList_dot (p : Nat → PN) (swAB : Bool)
    (c0 c1 c2 c3 : PN × PN × PN × PN) (l0 l1 l2 l3 : ℚ) :
    let aQ : ℚ := l0 * (c0.1.val : ℚ) + l1 * (c1.1.val : ℚ) + l2 * (c2.1.val : ℚ) + l3 * (c3.1.val : ℚ)
    let bQ : ℚ := l0 * (c0.2.1.val : ℚ) + l1 * (c1.2.1.val : ℚ) + l2 * (c2.2.1.val : ℚ) + l3 * (c3.2.1.val : ℚ)
    let iQ : ℚ := l0 * (c0.2.2.1.val : ℚ) + l1 * (c1.2.2.1.val : ℚ) + l2 * (c2.2.2.1.val : ℚ) + l3 * (c3.2.2.1.val : ℚ)
    let wQ : ℚ := l0 * (c0.2.2.2.val : ℚ) + l1 * (c1.2.2.2.val : ℚ) + l2 * (c2.2.2.2.val : ℚ) + l3 * (c3.2.2.2.val : ℚ)
    let pQ : Nat → ℚ := fun m => ((p m).val : ℚ)
    dotListPNQ (blossom6NeTetList p swAB c0 c1 c2 c3) (bernTetWeights l0 l1 l2 l3) =
      6 * (if swAB then evalNeHomQ pQ bQ aQ iQ wQ else evalNeHomQ pQ aQ bQ iQ wQ) := by
  cases swAB <;> {
    dsimp only [blossom6NeTetList, bernTetWeights, dotListPNQ]
    simp only [↓reduceIte, Bool.false_eq_true, PN.mulNat_val, PN.add_val, PN.sub_val]
    push_cast
    simp only [evalNeHomPN_val_Q, PN.add_val, PN.sub_val]
    push_cast
    dsimp only [evalNeHomQ]
    ring
  }

lemma blossom6QuadTetList_dot (a0 a1 a2 a3 b0 b1 b2 b3 : PN) (l0 l1 l2 l3 : ℚ) :
    dotListPNQ (blossom6QuadTetList a0 a1 a2 a3 b0 b1 b2 b3) (bernTetWeights l0 l1 l2 l3) =
      6 * (l0 + l1 + l2 + l3) *
        (l0 * (a0.val : ℚ) + l1 * (a1.val : ℚ) + l2 * (a2.val : ℚ) + l3 * (a3.val : ℚ)) *
        (l0 * (b0.val : ℚ) + l1 * (b1.val : ℚ) + l2 * (b2.val : ℚ) + l3 * (b3.val : ℚ)) := by
  dsimp only [blossom6QuadTetList, bernTetWeights, dotListPNQ]
  simp only [PN.mulNat_val, PN.add_val, PN.sub_val, PN.mul_val]
  push_cast; ring

/-! ### `V^7` Soundness Proof for `Ed3Cert` (`sum_rawEd3Ord_nonpos`) -/

def equivFin7EdNe (V : Type*) : ((V × V) × (V × V × V) × (V × V)) ≃ (Fin 7 → V) where
  toFun x i := match i.1 with
    | 0 => x.1.1 | 1 => x.1.2
    | 2 => x.2.1.1 | 3 => x.2.1.2.1 | 6 => x.2.1.2.2
    | 4 => x.2.2.1 | _ => x.2.2.2
  invFun v := ((v 0, v 1), (v 2, v 3, v 6), (v 4, v 5))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv v := by funext i; fin_cases i <;> rfl

lemma evalEdHomQ_hom (p : Nat → ℚ) (x y d : ℚ) :
    evalEdHomQ p (d * x) (d * y) d = d ^ 3 * evalEdHomQ p x y 1 := by
  dsimp only [evalEdHomQ]; ring

lemma evalEdHomQ_edSw (p : Nat → ℚ) (x y z : ℚ) :
    evalEdHomQ (fun m => p (edSwN m)) x y z = evalEdHomQ p y x z := by
  have hs : edSwN 0 = 0 ∧ edSwN 1 = 2 ∧ edSwN 2 = 1 ∧ edSwN 3 = 5 ∧ edSwN 4 = 4 ∧
      edSwN 5 = 3 ∧ edSwN 6 = 9 ∧ edSwN 7 = 8 ∧ edSwN 8 = 7 ∧ edSwN 9 = 6 := by decide
  rcases hs with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩
  dsimp only [evalEdHomQ]
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]; ring

lemma evalEdHomQ_sym_of_check {p : Nat → PN}
    (hsym : ∀ m < 10, (p m).eqb (p (edSwN m)) = true) (x y z : ℚ) :
    evalEdHomQ (fun m => ((p m).val : ℚ)) y x z = evalEdHomQ (fun m => ((p m).val : ℚ)) x y z := by
  rw [← evalEdHomQ_edSw]
  have h : ∀ m < 10, ((p (edSwN m)).val : ℚ) = ((p m).val : ℚ) := fun m hm => by
    exact_mod_cast (PN.val_eq_of_eqb (hsym m hm)).symm
  dsimp only [evalEdHomQ]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
      h 5 (by omega), h 6 (by omega), h 7 (by omega), h 8 (by omega), h 9 (by omega)]

private lemma listAddScaledPN_len (wt : Nat) : ∀ (a b : List PN),
    a.length = b.length → (listAddScaledPN wt a b).length = a.length
  | [], [], _ => rfl
  | _ :: as_, _ :: bs, h => by simp [listAddScaledPN, listAddScaledPN_len wt as_ bs (Nat.succ.inj h)]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private lemma listAddScaledPN_len_eq {wt n : Nat} {a b : List PN}
    (ha : a.length = n) (hb : b.length = n) : (listAddScaledPN wt a b).length = n := by
  rw [listAddScaledPN_len wt a b (ha.trans hb.symm), ha]

private lemma checkEd3TriCell_point_bound (ec : Ed3Cert) (hmSub : 0 < ec.mSub)
    (hdiv : ec.mSub ∣ 800000)
    (s t : Nat) (upper : Bool) (hs : s < ec.mSub) (hts : t ≤ s) (hup : upper = true → t < s)
    (hcell : checkEd3TriCell ec s t upper = true)
    {l0 l1 l2 dp dq eAB eAW eBW eW : ℚ}
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hlsum : l0 + l1 + l2 = 1)
    (heAB : 0 ≤ eAB) (heAW : 0 ≤ eAW) (heBW : 0 ≤ eBW) (heW : 0 ≤ eW)
    (hquad : ∀ al be ga : ℚ, 0 ≤ al ∧ al ≤ 1 → 0 ≤ be ∧ be ≤ 1 → 0 ≤ ga ∧ ga ≤ 1 →
      al * dp + be * dq + ga * (1 - dp - dq) = 1 / 2 →
      (1 / 40 : ℚ) ≤ al * be * eAB + al * ga * eAW + be * ga * eBW + ga ^ 2 * eW)
    (hdp : dp = (l0 * (181 * s : Nat) + l1 * (181 * (s + 1) : Nat) +
                 l2 * (if upper then (181 * s : Nat) else (181 * (s + 1) : Nat))) / (500 * ec.mSub : Nat))
    (hdq : dq = (l0 * (181 * t : Nat) + l1 * (if upper then (181 * (t + 1) : Nat) else (181 * t : Nat)) +
                 l2 * (181 * (t + 1) : Nat)) / (500 * ec.mSub : Nat)) :
    let pQ (f : Nat → PN) : ℚ := evalEdHomQ (fun m => ((f m).val : ℚ)) dp dq 1
    pQ ec.p0 - 40 * (pQ ec.pAB * eAB + pQ ec.pAW * eAW +
      evalEdHomQ (fun m => ((ec.pAW m).val : ℚ)) dq dp 1 * eBW + pQ ec.pWW * eW) ≤ 0 := by
  let den : Nat := 500 * ec.mSub
  have hden_pos : 0 < den := by dsimp only [den]; omega
  have hden_q : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden_pos
  let ratio : Nat := 800000 / ec.mSub
  have hrat_den : (ratio : ℚ) * (den : ℚ) = (20000 : ℚ) ^ 2 := by
    have h1 : ratio * ec.mSub = 800000 := Nat.div_mul_cancel hdiv
    have h2 : ratio * den = 400000000 := by dsimp only [den]; nlinarith
    have h3 : ((ratio * den : Nat) : ℚ) = (400000000 : ℚ) := by exact_mod_cast h2
    push_cast at h3; linarith
  let x0 : Nat := 181 * s; let y0 : Nat := 181 * t
  let x1 : Nat := 181 * (s + 1); let y1 : Nat := if upper then 181 * (t + 1) else 181 * t
  let x2 : Nat := if upper then 181 * s else 181 * (s + 1); let y2 : Nat := 181 * (t + 1)
  have hx0_y0 : x0 + y0 ≤ den := by dsimp only [x0, y0, den]; omega
  have hx1_y1 : x1 + y1 ≤ den := by
    cases upper <;> (dsimp only [x1, y1, den]; simp only [↓reduceIte, Bool.false_eq_true]; omega)
  have hx2_y2 : x2 + y2 ≤ den := by
    cases upper <;> (dsimp only [x2, y2, den]; simp only [↓reduceIte, Bool.false_eq_true]; omega)
  have hx_comb : l0 * (x0 : ℚ) + l1 * (x1 : ℚ) + l2 * (x2 : ℚ) = (den : ℚ) * dp := by
    rw [hdp]; dsimp only [x0, x1, x2, den]
    cases upper <;> (simp only [↓reduceIte, Bool.false_eq_true]; field_simp [ne_of_gt hden_q])
  have hy_comb : l0 * (y0 : ℚ) + l1 * (y1 : ℚ) + l2 * (y2 : ℚ) = (den : ℚ) * dq := by
    rw [hdq]; dsimp only [y0, y1, y2, den]
    cases upper <;> (simp only [↓reduceIte, Bool.false_eq_true]; field_simp [ne_of_gt hden_q])
  let Bw := bernTriWeights l0 l1 l2
  have hBw_nn := bernTriWeights_nonneg hl0 hl1 hl2
  have hBw_sum : Bw.sum = 1 := by dsimp only [Bw]; rw [bernTriWeights_sum, hlsum]; norm_num
  let yDen : ℚ := 20000 * (den : ℚ)
  have hyDen_pos : 0 < yDen := mul_pos (by norm_num) hden_q
  -- Unpack `checkEd3TriCell`!
  dsimp only [checkEd3TriCell] at hcell
  -- Generalize the accumulator invariant over `loopW`!
  let evalC (w : Ed3Wit) (xk yk : Nat) : Bool × PN × PN × PN :=
    let wk := den - xk - yk
    let al := PN.add (PN.ofNat (10000 * den)) (PN.add (w.uA.mulNat (2 * wk)) (w.v.mulNat (2 * yk)))
    let be := PN.add (PN.ofNat (10000 * den)) (PN.sub (w.uB.mulNat (2 * wk)) (w.v.mulNat (2 * xk)))
    let ga := PN.sub (PN.ofNat (10000 * den)) (PN.add (w.uA.mulNat (2 * xk)) (w.uB.mulNat (2 * yk)))
    let ok := PN.zero.leb al && al.leb (PN.ofNat (20000 * den)) &&
              PN.zero.leb be && be.leb (PN.ofNat (20000 * den)) &&
              PN.zero.leb ga && ga.leb (PN.ofNat (20000 * den))
    (ok, al, be, ga)
  have hwit_step : ∀ w : Ed3Wit,
      let r0 := evalC w x0 y0
      let r1 := evalC w x1 y1
      let r2 := evalC w x2 y2
      (r0.1 && r1.1 && r2.1) = true →
      (w.wt : ℚ) * (6 * yDen ^ 2) ≤
        40 * (w.wt : ℚ) *
          (dotListPNQ (blossom6QuadTriList r0.2.1 r1.2.1 r2.2.1 r0.2.2.1 r1.2.2.1 r2.2.2.1) Bw * eAB +
           dotListPNQ (blossom6QuadTriList r0.2.1 r1.2.1 r2.2.1 r0.2.2.2 r1.2.2.2 r2.2.2.2) Bw * eAW +
           dotListPNQ (blossom6QuadTriList r0.2.2.1 r1.2.2.1 r2.2.2.1 r0.2.2.2 r1.2.2.2 r2.2.2.2) Bw * eBW +
           dotListPNQ (blossom6QuadTriList r0.2.2.2 r1.2.2.2 r2.2.2.2 r0.2.2.2 r1.2.2.2 r2.2.2.2) Bw * eW) := by
    intro w; dsimp only; intro hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨⟨hok0, hok1⟩, hok2⟩
    have hbnd : ∀ (xk yk : Nat), (evalC w xk yk).1 = true →
        let (_, a, b, g) := evalC w xk yk
        0 ≤ (a.val : ℚ) ∧ (a.val : ℚ) ≤ yDen ∧
        0 ≤ (b.val : ℚ) ∧ (b.val : ℚ) ≤ yDen ∧
        0 ≤ (g.val : ℚ) ∧ (g.val : ℚ) ≤ yDen := by
      intro xk yk hk
      dsimp only [evalC] at hk ⊢
      simp only [Bool.and_eq_true] at hk
      rcases hk with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      rcases pn_bnd_of_leb h1 h2 with ⟨c1, c2⟩
      rcases pn_bnd_of_leb h3 h4 with ⟨c3, c4⟩
      rcases pn_bnd_of_leb h5 h6 with ⟨c5, c6⟩
      push_cast at c2 c4 c6
      exact ⟨c1, c2, c3, c4, c5, c6⟩
    rcases hbnd x0 y0 hok0 with ⟨ha0_0, ha0_1, hb0_0, hb0_1, hg0_0, hg0_1⟩
    rcases hbnd x1 y1 hok1 with ⟨ha1_0, ha1_1, hb1_0, hb1_1, hg1_0, hg1_1⟩
    rcases hbnd x2 y2 hok2 with ⟨ha2_0, ha2_1, hb2_0, hb2_1, hg2_0, hg2_1⟩
    set a0 := (evalC w x0 y0).2.1; set b0 := (evalC w x0 y0).2.2.1; set g0 := (evalC w x0 y0).2.2.2
    set a1 := (evalC w x1 y1).2.1; set b1 := (evalC w x1 y1).2.2.1; set g1 := (evalC w x1 y1).2.2.2
    set a2 := (evalC w x2 y2).2.1; set b2 := (evalC w x2 y2).2.2.1; set g2 := (evalC w x2 y2).2.2.2
    let A_num : ℚ := l0 * (a0.val : ℚ) + l1 * (a1.val : ℚ) + l2 * (a2.val : ℚ)
    let B_num : ℚ := l0 * (b0.val : ℚ) + l1 * (b1.val : ℚ) + l2 * (b2.val : ℚ)
    let G_num : ℚ := l0 * (g0.val : ℚ) + l1 * (g1.val : ℚ) + l2 * (g2.val : ℚ)
    let al : ℚ := A_num / yDen
    let be : ℚ := B_num / yDen
    let ga : ℚ := G_num / yDen
    have hcvx : ∀ (v0 v1 v2 : ℚ), 0 ≤ v0 → v0 ≤ yDen → 0 ≤ v1 → v1 ≤ yDen → 0 ≤ v2 → v2 ≤ yDen →
        0 ≤ (l0 * v0 + l1 * v1 + l2 * v2) / yDen ∧ (l0 * v0 + l1 * v1 + l2 * v2) / yDen ≤ 1 := by
      intro v0 v1 v2 l_0 u_0 l_1 u_1 l_2 u_2
      constructor
      · exact div_nonneg (by nlinarith) (le_of_lt hyDen_pos)
      · rw [div_le_one hyDen_pos]
        have hle : l0 * v0 + l1 * v1 + l2 * v2 ≤ (l0 + l1 + l2) * yDen := by nlinarith
        rw [hlsum, one_mul] at hle; exact hle
    have hal01 := hcvx _ _ _ ha0_0 ha0_1 ha1_0 ha1_1 ha2_0 ha2_1
    have hbe01 := hcvx _ _ _ hb0_0 hb0_1 hb1_0 hb1_1 hb2_0 hb2_1
    have hga01 := hcvx _ _ _ hg0_0 hg0_1 hg1_0 hg1_1 hg2_0 hg2_1
    -- Exact half-density linear identity `al * dp + be * dq + ga * (1 - dp - dq) = 1 / 2`!
    have hw_sub : ∀ (xk yk : Nat), xk + yk ≤ den → ((den - xk - yk : Nat) : ℚ) = (den : ℚ) - (xk : ℚ) - (yk : ℚ) := by
      intro xk yk hle
      have h1 : den - xk - yk = den - (xk + yk) := Nat.sub_sub den xk yk
      rw [h1, Nat.cast_sub hle, Nat.cast_add]; ring
    have hA_eq : A_num = 10000 * (den : ℚ) + 2 * ((den : ℚ) * (1 - dp - dq)) * (w.uA.val : ℚ) +
        2 * ((den : ℚ) * dq) * (w.v.val : ℚ) := by
      dsimp only [A_num, a0, a1, a2, evalC]
      simp only [PN.add_val, PN.ofNat_val, PN.mulNat_val]; push_cast
      rw [hw_sub x0 y0 hx0_y0, hw_sub x1 y1 hx1_y1, hw_sub x2 y2 hx2_y2]
      linear_combination (10000 * (den : ℚ) + 2 * (den : ℚ) * (w.uA.val : ℚ)) * hlsum -
        2 * (w.uA.val : ℚ) * hx_comb + (2 * (w.v.val : ℚ) - 2 * (w.uA.val : ℚ)) * hy_comb
    have hB_eq : B_num = 10000 * (den : ℚ) + 2 * ((den : ℚ) * (1 - dp - dq)) * (w.uB.val : ℚ) -
        2 * ((den : ℚ) * dp) * (w.v.val : ℚ) := by
      dsimp only [B_num, b0, b1, b2, evalC]
      simp only [PN.add_val, PN.sub_val, PN.ofNat_val, PN.mulNat_val]; push_cast
      rw [hw_sub x0 y0 hx0_y0, hw_sub x1 y1 hx1_y1, hw_sub x2 y2 hx2_y2]
      linear_combination (10000 * (den : ℚ) + 2 * (den : ℚ) * (w.uB.val : ℚ)) * hlsum -
        (2 * (w.uB.val : ℚ) + 2 * (w.v.val : ℚ)) * hx_comb - 2 * (w.uB.val : ℚ) * hy_comb
    have hG_eq : G_num = 10000 * (den : ℚ) - 2 * ((den : ℚ) * dp) * (w.uA.val : ℚ) -
        2 * ((den : ℚ) * dq) * (w.uB.val : ℚ) := by
      dsimp only [G_num, g0, g1, g2, evalC]
      simp only [PN.add_val, PN.sub_val, PN.ofNat_val, PN.mulNat_val]; push_cast
      linear_combination 10000 * (den : ℚ) * hlsum - 2 * (w.uA.val : ℚ) * hx_comb - 2 * (w.uB.val : ℚ) * hy_comb
    have hhalf : al * dp + be * dq + ga * (1 - dp - dq) = 1 / 2 := by
      dsimp only [al, be, ga, yDen]; rw [hA_eq, hB_eq, hG_eq]
      field_simp [ne_of_gt hden_q]; ring
    have hq_ineq := hquad al be ga hal01 hbe01 hga01 hhalf
    rw [blossom6QuadTriList_dot a0 a1 a2 b0 b1 b2,
        blossom6QuadTriList_dot a0 a1 a2 g0 g1 g2,
        blossom6QuadTriList_dot b0 b1 b2 g0 g1 g2,
        blossom6QuadTriList_dot g0 g1 g2 g0 g1 g2, hlsum]
    change (w.wt : ℚ) * (6 * yDen ^ 2) ≤ 40 * (w.wt : ℚ) *
      (6 * 1 * A_num * B_num * eAB + 6 * 1 * A_num * G_num * eAW +
       6 * 1 * B_num * G_num * eBW + 6 * 1 * G_num * G_num * eW)
    have hA_al : A_num = al * yDen := (div_mul_cancel₀ A_num (ne_of_gt hyDen_pos)).symm
    have hB_be : B_num = be * yDen := (div_mul_cancel₀ B_num (ne_of_gt hyDen_pos)).symm
    have hG_ga : G_num = ga * yDen := (div_mul_cancel₀ G_num (ne_of_gt hyDen_pos)).symm
    rw [hA_al, hB_be, hG_ga]
    have hm := mul_le_mul_of_nonneg_left hq_ineq
      (show (0 : ℚ) ≤ 40 * (w.wt : ℚ) * (6 * yDen ^ 2) from
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg w.wt)) (mul_nonneg (by norm_num) (sq_nonneg yDen)))
    linarith
  -- Induct over `loopW` on `wits`!
  let loopFn := checkEd3TriCell.loopW x0 y0 x1 y1 x2 y2 evalC
  have hloop : ∀ (ws : List Ed3Wit) (wAcc : Nat) (qAB qAW qBW qWW : List PN),
      qAB.length = 10 → qAW.length = 10 → qBW.length = 10 → qWW.length = 10 →
      ((wAcc : ℚ) * (6 * yDen ^ 2) ≤
        40 * (dotListPNQ qAB Bw * eAB + dotListPNQ qAW Bw * eAW +
              dotListPNQ qBW Bw * eBW + dotListPNQ qWW Bw * eW)) →
      let (okW, wSum, rAB, rAW, rBW, rWW) := loopFn ws wAcc qAB qAW qBW qWW
      okW = true →
      (wSum : ℚ) * (6 * yDen ^ 2) ≤
        40 * (dotListPNQ rAB Bw * eAB + dotListPNQ rAW Bw * eAW +
              dotListPNQ rBW Bw * eBW + dotListPNQ rWW Bw * eW) := by
    intro ws
    induction ws with
    | nil => intro wAcc qAB qAW qBW qWW _ _ _ _ hinv _; exact hinv
    | cons w wt ih =>
      intro wAcc qAB qAW qBW qWW l1 l2 l3 l4 hinv
      dsimp only [loopFn, checkEd3TriCell.loopW]
      set c0 := evalC w x0 y0; set c1 := evalC w x1 y1; set c2 := evalC w x2 y2
      change (let (okW, wSum, rAB, rAW, rBW, rWW) :=
        if !(c0.1 && c1.1 && c2.1) then (false, 0, [], [], [], [])
        else (loopFn wt (wAcc + w.wt)
          (listAddScaledPN w.wt qAB (blossom6QuadTriList c0.2.1 c1.2.1 c2.2.1 c0.2.2.1 c1.2.2.1 c2.2.2.1))
          (listAddScaledPN w.wt qAW (blossom6QuadTriList c0.2.1 c1.2.1 c2.2.1 c0.2.2.2 c1.2.2.2 c2.2.2.2))
          (listAddScaledPN w.wt qBW (blossom6QuadTriList c0.2.2.1 c1.2.2.1 c2.2.2.1 c0.2.2.2 c1.2.2.2 c2.2.2.2))
          (listAddScaledPN w.wt qWW (blossom6QuadTriList c0.2.2.2 c1.2.2.2 c2.2.2.2 c0.2.2.2 c1.2.2.2 c2.2.2.2)))
        okW = true → _)
      cases hcond : (c0.1 && c1.1 && c2.1)
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hstep := hwit_step w hcond
        refine ih (wAcc + w.wt) _ _ _ _
          (listAddScaledPN_len_eq l1 rfl)
          (listAddScaledPN_len_eq l2 rfl)
          (listAddScaledPN_len_eq l3 rfl)
          (listAddScaledPN_len_eq l4 rfl) ?_
        rw [dotListPNQ_addScaled w.wt _ _ Bw (by rw [l1]; rfl) rfl,
            dotListPNQ_addScaled w.wt _ _ Bw (by rw [l2]; rfl) rfl,
            dotListPNQ_addScaled w.wt _ _ Bw (by rw [l3]; rfl) rfl,
            dotListPNQ_addScaled w.wt _ _ Bw (by rw [l4]; rfl) rfl]
        push_cast; linarith
  -- Apply `hloop` starting from `0` and `zeros10`!
  set res := loopFn (ec.cellWits (s * s + 2 * t + if upper then 1 else 0)) 0
    (List.replicate 10 PN.zero) (List.replicate 10 PN.zero) (List.replicate 10 PN.zero) (List.replicate 10 PN.zero)
  change (if !res.1 then false else _) = true at hcell
  cases hokW : res.1
  · rw [hokW] at hcell; cases hcell
  · rw [hokW] at hcell
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcell
    rcases hcell with ⟨⟨⟨⟨hbP0, hqAB⟩, hqAW⟩, hqBW⟩, hqWW⟩
    have hzero_inv : ((0 : Nat) : ℚ) * (6 * yDen ^ 2) ≤
        40 * (dotListPNQ (List.replicate 10 PN.zero) Bw * eAB +
              dotListPNQ (List.replicate 10 PN.zero) Bw * eAW +
              dotListPNQ (List.replicate 10 PN.zero) Bw * eBW +
              dotListPNQ (List.replicate 10 PN.zero) Bw * eW) := by
      rw [dotListPNQ_replicate_zero]; simp
    have hwSum_le := hloop _ 0 _ _ _ _ rfl rfl rfl rfl hzero_inv hokW
    -- Relate `bP0`, `bPAB`, `bPAW`, `bPBW`, `bPWW` dots to `pQ`!
    have hP0_dot : dotListPNQ (blossom6EdTriList ec.p0 false x0 y0 x1 y1 x2 y2 den) Bw =
        6 * (den : ℚ) ^ 3 * evalEdHomQ (fun m => ((ec.p0 m).val : ℚ)) dp dq 1 := by
      rw [blossom6EdTriList_dot]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hx_comb, hy_comb, hlsum, one_mul, evalEdHomQ_hom]; ring
    have hP0_le_cap := dotListPNQ_le_cap hbP0 hBw_nn
    have hlen10 : (blossom6EdTriList ec.p0 false x0 y0 x1 y1 x2 y2 den).length = 10 := rfl
    have hBw_len10 : Bw.length ≤ 10 := le_refl 10
    have hcap_eq : ((PN.ofNat (6 * (500 * ec.mSub) * (500 * ec.mSub) * (500 * ec.mSub) * res.2.1)).val : ℚ) =
        6 * (den : ℚ) ^ 3 * (res.2.1 : ℚ) := by
      rw [PN.ofNat_val]; dsimp only [den]; push_cast; ring
    rw [hlen10, List.take_of_length_le hBw_len10, hBw_sum, mul_one, hcap_eq, hP0_dot] at hP0_le_cap
    have hP0_le_wSum : evalEdHomQ (fun m => ((ec.p0 m).val : ℚ)) dp dq 1 ≤ (res.2.1 : ℚ) :=
      le_of_mul_le_mul_left hP0_le_cap (mul_pos (by norm_num) (pow_pos hden_q 3))
    have hmap_ratio : ∀ (l : List PN), l.length = 10 →
        dotListPNQ (l.map fun v => v.mulNat ratio) Bw = (ratio : ℚ) * dotListPNQ l Bw := by
      intro l _
      have hgen : ∀ (xs : List PN) (ws : List ℚ),
          dotListPNQ (xs.map fun v => v.mulNat ratio) ws = (ratio : ℚ) * dotListPNQ xs ws := by
        intro xs; induction xs with
        | nil => intro _; simp [dotListPNQ]
        | cons u ut ih =>
          intro ws; cases ws with
          | nil => simp [dotListPNQ]
          | cons w wt => simp only [List.map_cons, dotListPNQ]; rw [PN.mulNat_val, ih]; push_cast; ring
      exact hgen l Bw
    have hrat_yDen : (ratio : ℚ) * (6 * (den : ℚ) ^ 3) = 6 * yDen ^ 2 := by
      dsimp only [yDen]
      calc (ratio : ℚ) * (6 * (den : ℚ) ^ 3) = 6 * ((ratio : ℚ) * (den : ℚ)) * (den : ℚ) ^ 2 := by ring
        _ = 6 * (20000 : ℚ) ^ 2 * (den : ℚ) ^ 2 := by rw [hrat_den]
        _ = 6 * (20000 * (den : ℚ)) ^ 2 := by ring
    have hscale_ed : ∀ E : ℚ, (ratio : ℚ) * (6 * ((den : ℚ) ^ 3 * E)) = 6 * yDen ^ 2 * E := fun E => by
      linear_combination E * hrat_yDen
    have hAB_le : dotListPNQ res.2.2.1 Bw ≤ 6 * yDen ^ 2 * evalEdHomQ (fun m => ((ec.pAB m).val : ℚ)) dp dq 1 := by
      have h1 := dotListPNQ_le_of_zipLe hqAB hBw_nn
      rw [hmap_ratio _ rfl, blossom6EdTriList_dot] at h1
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [hx_comb, hy_comb, hlsum, one_mul, evalEdHomQ_hom, hscale_ed] at h1; exact h1
    have hAW_le : dotListPNQ res.2.2.2.1 Bw ≤ 6 * yDen ^ 2 * evalEdHomQ (fun m => ((ec.pAW m).val : ℚ)) dp dq 1 := by
      have h1 := dotListPNQ_le_of_zipLe hqAW hBw_nn
      rw [hmap_ratio _ rfl, blossom6EdTriList_dot] at h1
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [hx_comb, hy_comb, hlsum, one_mul, evalEdHomQ_hom, hscale_ed] at h1; exact h1
    have hBW_le : dotListPNQ res.2.2.2.2.1 Bw ≤ 6 * yDen ^ 2 * evalEdHomQ (fun m => ((ec.pAW m).val : ℚ)) dq dp 1 := by
      have h1 := dotListPNQ_le_of_zipLe hqBW hBw_nn
      rw [hmap_ratio _ rfl, blossom6EdTriList_dot] at h1
      simp only [↓reduceIte] at h1
      rw [hx_comb, hy_comb, hlsum, one_mul, evalEdHomQ_hom, hscale_ed] at h1; exact h1
    have hWW_le : dotListPNQ res.2.2.2.2.2 Bw ≤ 6 * yDen ^ 2 * evalEdHomQ (fun m => ((ec.pWW m).val : ℚ)) dp dq 1 := by
      have h1 := dotListPNQ_le_of_zipLe hqWW hBw_nn
      rw [hmap_ratio _ rfl, blossom6EdTriList_dot] at h1
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [hx_comb, hy_comb, hlsum, one_mul, evalEdHomQ_hom, hscale_ed] at h1; exact h1
    have hm1 := mul_le_mul_of_nonneg_right hAB_le heAB
    have hm2 := mul_le_mul_of_nonneg_right hAW_le heAW
    have hm3 := mul_le_mul_of_nonneg_right hBW_le heBW
    have hm4 := mul_le_mul_of_nonneg_right hWW_le heW
    have htot : (6 * yDen ^ 2) * evalEdHomQ (fun m => ((ec.p0 m).val : ℚ)) dp dq 1 ≤
        (6 * yDen ^ 2) * (40 * (evalEdHomQ (fun m => ((ec.pAB m).val : ℚ)) dp dq 1 * eAB +
          evalEdHomQ (fun m => ((ec.pAW m).val : ℚ)) dp dq 1 * eAW +
          evalEdHomQ (fun m => ((ec.pAW m).val : ℚ)) dq dp 1 * eBW +
          evalEdHomQ (fun m => ((ec.pWW m).val : ℚ)) dp dq 1 * eW)) := by
      have hp0_y : (6 * yDen ^ 2) * evalEdHomQ (fun m => ((ec.p0 m).val : ℚ)) dp dq 1 ≤
          (res.2.1 : ℚ) * (6 * yDen ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left hP0_le_wSum (show (0 : ℚ) ≤ 6 * yDen ^ 2 by positivity)]
      linarith
    have hfin := le_of_mul_le_mul_left htot (show (0 : ℚ) < 6 * yDen ^ 2 by positivity)
    dsimp only; linarith

lemma sum_rawEd3Ord_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      (1 / 40 : ℚ) * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (ec : Ed3Cert) (hcert : checkEd3Cert ec = true) :
    ∑ v : Fin 7 → V, rawEd3Ord ec (graph7Of G v) ≤ 0 := by
  dsimp only [checkEd3Cert] at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨hmSub_b, hdiv_b⟩, hsym_all⟩, hgrid⟩
  have hmSub : 0 < ec.mSub := lt_of_blt hmSub_b
  have hdiv : ec.mSub ∣ 800000 := dvd_of_mod_beq_zero hdiv_b
  clear hmSub_b hdiv_b
  have hsym_p0 : ∀ m < 10, (ec.p0 m).eqb (ec.p0 (edSwN m)) = true := fun m hm => by
    have h := List.all_eq_true.mp hsym_all m (List.mem_range.mpr hm)
    simp only [Bool.and_eq_true] at h; exact h.1.1
  have hsym_pAB : ∀ m < 10, (ec.pAB m).eqb (ec.pAB (edSwN m)) = true := fun m hm => by
    have h := List.all_eq_true.mp hsym_all m (List.mem_range.mpr hm)
    simp only [Bool.and_eq_true] at h; exact h.1.2
  have hsym_pWW : ∀ m < 10, (ec.pWW m).eqb (ec.pWW (edSwN m)) = true := fun m hm => by
    have h := List.all_eq_true.mp hsym_all m (List.mem_range.mpr hm)
    simp only [Bool.and_eq_true] at h; exact h.2
  rw [← Fintype.sum_equiv (equivFin7EdNe V) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_nonpos fun pq _ => ?_
  let p := pq.1; let q := pq.2
  by_cases hpq : G.Adj p q
  · suffices hq : ((∑ u236 : V × V × V, ∑ u45 : V × V,
        rawEd3Ord ec (graph7Of G (equivFin7EdNe V (pq, u236, u45))) : ℤ) : ℚ) ≤ 0 by
      rw [Fintype.sum_prod_type]; exact_mod_cast hq
    push_cast
    set n : ℚ := (Fintype.card V : ℚ)
    have hn_pos : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
    let A : Finset V := Finset.univ.filter (G.Adj p)
    let B : Finset V := Finset.univ.filter (G.Adj q)
    let W : Finset V := Finset.univ \ (A ∪ B)
    let dp : ℚ := (A.card : ℚ) / n
    let dq : ℚ := (B.card : ℚ) / n
    let eAB : ℚ := ((∑ x ∈ A, (B.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    let eAW : ℚ := ((∑ x ∈ A, (W.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    let eBW : ℚ := ((∑ x ∈ B, (W.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    let eW : ℚ := ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ) / (2 * n ^ 2)
    have heAB_nn : 0 ≤ eAB := div_nonneg (Nat.cast_nonneg _) (sq_nonneg n)
    have heAW_nn : 0 ≤ eAW := div_nonneg (Nat.cast_nonneg _) (sq_nonneg n)
    have heBW_nn : 0 ≤ eBW := div_nonneg (Nat.cast_nonneg _) (sq_nonneg n)
    have heW_nn : 0 ≤ eW := div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg n))
    -- Compute expectation over `(u236, u45)`!
    let inA : V → ℚ := fun x => if G.Adj p x then 1 else 0
    let inB : V → ℚ := fun x => if G.Adj q x then 1 else 0
    have hsA : ∑ x : V, inA x = n * dp := by
      have : (∑ x : V, inA x) = (A.card : ℚ) := by
        dsimp only [inA, A]; rw [← Finset.sum_filter]; simp
      rw [this]; dsimp only [dp]; field_simp [ne_of_gt hn_pos]
    have hsB : ∑ x : V, inB x = n * dq := by
      have : (∑ x : V, inB x) = (B.card : ℚ) := by
        dsimp only [inB, B]; rw [← Finset.sum_filter]; simp
      rw [this]; dsimp only [dq]; field_simp [ne_of_gt hn_pos]
    have hs1 : (∑ _x : V, (1 : ℚ)) = n := by simp [n]
    have hsum_P_B : ∀ (P Q : Finset V),
        (∑ u45 : V × V, if (G.Adj u45.1 u45.2 ∧ u45.1 ∈ P ∧ u45.2 ∈ Q) then (1 : ℚ) else 0) =
          ((∑ x ∈ P, (Q.filter (G.Adj x)).card : ℕ) : ℚ) := by
      intro P Q; rw [Fintype.sum_prod_type]; push_cast
      have h1 : ∀ x : V, (∑ y : V, if (G.Adj x y ∧ x ∈ P ∧ y ∈ Q) then (1 : ℚ) else 0) =
          if x ∈ P then ((Q.filter (G.Adj x)).card : ℚ) else 0 := fun x => by
        by_cases hx : x ∈ P
        · simp only [hx, true_and, ↓reduceIte]; rw [← Finset.sum_filter]
          have hfeq : Finset.univ.filter (fun y => G.Adj x y ∧ y ∈ Q) = Q.filter (G.Adj x) := by
            ext y; simp [and_comm]
          rw [hfeq]; simp
        · simp [hx]
      simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hif_mulNat : ∀ (c : Bool) (k : ℕ) (x : PN),
        ((if c then x.mulNat k else PN.zero).val : ℚ) = (k : ℚ) * (x.val : ℚ) * (if c then 1 else 0) := by
      intro c k x; cases c <;> simp [PN.mulNat_val, PN.zero_val]
    have hdec3 : ∀ (P1 P2 P3 : Prop) [Decidable P1] [Decidable P2] [Decidable P3] [Decidable (P1 ∧ P2 ∧ P3)],
        (if (decide P1 && decide P2 && decide P3) then (1 : ℚ) else 0) =
          (if (P1 ∧ P2 ∧ P3) then 1 else 0) := by
      intro P1 P2 P3 _ _ _ _
      by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;> simp [h1, h2, h3]
    have h45_sum : ∀ u236 : V × V × V,
        (∑ u45 : V × V, (rawEd3Ord ec (graph7Of G (equivFin7EdNe V (pq, u236, u45))) : ℚ)) =
          n ^ 2 * (((List.range 10).map fun m =>
            (if edMonOrdBool m (graph7Of G (equivFin7EdNe V (pq, u236, (p, q)))) then (1 : ℚ) else 0) *
              (((ec.p0 m).val : ℚ) - 40 * (((ec.pAB m).val : ℚ) * eAB + ((ec.pAW m).val : ℚ) * eAW +
                ((ec.pAW (edSwN m)).val : ℚ) * eBW + ((ec.pWW m).val : ℚ) * eW))).sum) := by
      intro u236
      have hptL : ∀ u45 : V × V,
          (rawEd3Ord ec (graph7Of G (equivFin7EdNe V (pq, u236, u45))) : ℚ) =
            ((List.range 10).map fun m =>
              (if edMonOrdBool m (graph7Of G (equivFin7EdNe V (pq, u236, (p, q)))) then (1 : ℚ) else 0) *
              (((ec.p0 m).val : ℚ) -
                (40 * ((ec.pAB m).val : ℚ) * (if (G.Adj u45.1 u45.2 ∧ u45.1 ∈ A ∧ u45.2 ∈ B) then 1 else 0) +
                 40 * ((ec.pAW m).val : ℚ) * (if (G.Adj u45.1 u45.2 ∧ u45.1 ∈ A ∧ u45.2 ∈ W) then 1 else 0) +
                 40 * ((ec.pAW (edSwN m)).val : ℚ) * (if (G.Adj u45.1 u45.2 ∧ u45.1 ∈ B ∧ u45.2 ∈ W) then 1 else 0) +
                 20 * ((ec.pWW m).val : ℚ) * (if (G.Adj u45.1 u45.2 ∧ u45.1 ∈ W ∧ u45.2 ∈ W) then 1 else 0)))).sum := by
        intro u45
        dsimp only [rawEd3Ord, rawEd3OrdPN]
        have he01 : (graph7Of G (equivFin7EdNe V (pq, u236, u45))).e01 = true := by
          simp [graph7Of, equivFin7EdNe, p, q, hpq]
        rw [he01]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pnSumList_val, List.map_map]
        push_cast; rw [List.map_map]; congr 1
        refine List.map_congr_left fun m _ => ?_
        have hmon : edMonOrdBool m (graph7Of G (equivFin7EdNe V (pq, u236, u45))) =
            edMonOrdBool m (graph7Of G (equivFin7EdNe V (pq, u236, (p, q)))) := by
          dsimp only [edMonOrdBool, graph7Of, equivFin7EdNe]; rfl
        dsimp only [Function.comp]; rw [hmon]
        by_cases hm : edMonOrdBool m (graph7Of G (equivFin7EdNe V (pq, u236, (p, q))))
        · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, PN.sub_val, PN.add_val]
          have hA4 : (graph7Of G (equivFin7EdNe V (pq, u236, u45))).e04 = decide (u45.1 ∈ A) := by
            simp [graph7Of, equivFin7EdNe, A, p]
          have hB4 : (graph7Of G (equivFin7EdNe V (pq, u236, u45))).e14 = decide (u45.1 ∈ B) := by
            simp [graph7Of, equivFin7EdNe, B, q]
          have hA5 : (graph7Of G (equivFin7EdNe V (pq, u236, u45))).e05 = decide (u45.2 ∈ A) := by
            simp [graph7Of, equivFin7EdNe, A, p]
          have hB5 : (graph7Of G (equivFin7EdNe V (pq, u236, u45))).e15 = decide (u45.2 ∈ B) := by
            simp [graph7Of, equivFin7EdNe, B, q]
          have h45 : (graph7Of G (equivFin7EdNe V (pq, u236, u45))).e45 = decide (G.Adj u45.1 u45.2) := rfl
          have hW : ∀ z : V, (!decide (z ∈ A) && !decide (z ∈ B)) = decide (z ∈ W) := fun z => by
            by_cases hzA : z ∈ A <;> by_cases hzB : z ∈ B <;> simp [W, hzA, hzB]
          rw [h45, hA4, hB4, hA5, hB5, hW u45.1, hW u45.2]
          push_cast
          rw [hif_mulNat, hif_mulNat, hif_mulNat, hif_mulNat, hdec3, hdec3, hdec3, hdec3]
          ring
        · simp [hm, PN.zero_val]
      simp_rw [hptL]
      have hlist_sum : ∀ (l : List Nat),
          (∑ u45 : V × V, (l.map fun m =>
            (if edMonOrdBool m (graph7Of G (equivFin7EdNe V (pq, u236, (p, q)))) then (1 : ℚ) else 0) *
            (((ec.p0 m).val : ℚ) -
              (40 * ((ec.pAB m).val : ℚ) * (if (G.Adj u45.1 u45.2 ∧ u45.1 ∈ A ∧ u45.2 ∈ B) then 1 else 0) +
               40 * ((ec.pAW m).val : ℚ) * (if (G.Adj u45.1 u45.2 ∧ u45.1 ∈ A ∧ u45.2 ∈ W) then 1 else 0) +
               40 * ((ec.pAW (edSwN m)).val : ℚ) * (if (G.Adj u45.1 u45.2 ∧ u45.1 ∈ B ∧ u45.2 ∈ W) then 1 else 0) +
               20 * ((ec.pWW m).val : ℚ) * (if (G.Adj u45.1 u45.2 ∧ u45.1 ∈ W ∧ u45.2 ∈ W) then 1 else 0)))).sum) =
          n ^ 2 * ((l.map fun m =>
            (if edMonOrdBool m (graph7Of G (equivFin7EdNe V (pq, u236, (p, q)))) then (1 : ℚ) else 0) *
              (((ec.p0 m).val : ℚ) - 40 * (((ec.pAB m).val : ℚ) * eAB + ((ec.pAW m).val : ℚ) * eAW +
                ((ec.pAW (edSwN m)).val : ℚ) * eBW + ((ec.pWW m).val : ℚ) * eW))).sum) := by
        intro l; induction l with
        | nil => simp
        | cons m ms ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, mul_add]
          congr 1
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp_rw [← Finset.mul_sum, hsum_P_B A B, hsum_P_B A W, hsum_P_B B W, hsum_P_B W W]
          have h1pair : (∑ _u : V × V, ((ec.p0 m).val : ℚ)) = n ^ 2 * ((ec.p0 m).val : ℚ) := by
            rw [Fintype.sum_prod_type]; simp [n, sq]; ring
          have hdiv1 : ∀ X : ℚ, X / n ^ 2 * n ^ 2 = X :=
            fun X => div_mul_cancel₀ X (pow_ne_zero 2 (ne_of_gt hn_pos))
          have hdiv2 : ∀ X : ℚ, X / (2 * n ^ 2) * (2 * n ^ 2) = X :=
            fun X => div_mul_cancel₀ X (ne_of_gt (mul_pos (by norm_num) (sq_pos_of_pos hn_pos)))
          rw [h1pair]
          have hAB_c : ((∑ x ∈ A, (B.filter (G.Adj x)).card : ℕ) : ℚ) = eAB * n ^ 2 := (hdiv1 _).symm
          have hAW_c : ((∑ x ∈ A, (W.filter (G.Adj x)).card : ℕ) : ℚ) = eAW * n ^ 2 := (hdiv1 _).symm
          have hBW_c : ((∑ x ∈ B, (W.filter (G.Adj x)).card : ℕ) : ℚ) = eBW * n ^ 2 := (hdiv1 _).symm
          have hWW_c : ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ) = eW * (2 * n ^ 2) := (hdiv2 _).symm
          rw [hAB_c, hAW_c, hBW_c, hWW_c]; ring
      exact hlist_sum (List.range 10)
    simp_rw [h45_sum, ← Finset.mul_sum]
    -- Now sum over `u236 : V × V × V`!
    have he_inA : ∀ u : V, (if decide (G.Adj p u) = true then (1 : ℚ) else 0) = inA u := fun u => by
      dsimp only [inA]; by_cases h : G.Adj p u <;> simp [h]
    have he_inB : ∀ u : V, (if decide (G.Adj q u) = true then (1 : ℚ) else 0) = inB u := fun u => by
      dsimp only [inB]; by_cases h : G.Adj q u <;> simp [h]
    have hg_edges : ∀ u236 : V × V × V,
        let g0 := graph7Of G (equivFin7EdNe V (pq, u236, (p, q)))
        g0.e02 = decide (G.Adj p u236.1) ∧ g0.e12 = decide (G.Adj q u236.1) ∧
        g0.e03 = decide (G.Adj p u236.2.1) ∧ g0.e13 = decide (G.Adj q u236.2.1) ∧
        g0.e06 = decide (G.Adj p u236.2.2) ∧ g0.e16 = decide (G.Adj q u236.2.2) := fun _ =>
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hmon_sum : ∀ m < 10,
        (∑ u236 : V × V × V, if edMonOrdBool m (graph7Of G (equivFin7EdNe V (pq, u236, (p, q)))) then (1 : ℚ) else 0) =
          n ^ 3 * (match m with
            | 0 => 1 | 1 => dq | 2 => dp | 3 => dq ^ 2 | 4 => dp * dq | 5 => dp ^ 2
            | 6 => dq ^ 3 | 7 => dp * dq ^ 2 | 8 => dp ^ 2 * dq | _ => dp ^ 3) := by
      intro m hm
      have hfactor : ∀ (f2 f3 f6 : V → ℚ),
          (∑ u236 : V × V × V, f2 u236.1 * f3 u236.2.1 * f6 u236.2.2) =
            (∑ x : V, f2 x) * (∑ y : V, f3 y) * (∑ z : V, f6 z) := by
        intro f2 f3 f6
        rw [Fintype.sum_prod_type]
        have h1 : ∀ x : V, (∑ yz : V × V, f2 x * f3 yz.1 * f6 yz.2) =
            f2 x * ((∑ y : V, f3 y) * (∑ z : V, f6 z)) := fun x => by
          rw [Fintype.sum_prod_type]
          simp_rw [mul_assoc, ← Finset.mul_sum]
          rw [← Finset.sum_mul]
        simp_rw [h1, ← Finset.sum_mul, mul_assoc]
      have hb1A : ∀ u : V, (if decide (G.Adj p u) = true then (1 : ℚ) else 0) = inA u * (1 : ℚ) * (1 : ℚ) :=
        fun u => by rw [he_inA, mul_one, mul_one]
      have hb1B : ∀ u : V, (if decide (G.Adj q u) = true then (1 : ℚ) else 0) = inB u * (1 : ℚ) * (1 : ℚ) :=
        fun u => by rw [he_inB, mul_one, mul_one]
      have hb2 : ∀ a b : Bool, (if (a && b) then (1 : ℚ) else 0) = (if a then 1 else 0) * (if b then 1 else 0) * (1 : ℚ) := by
        intro a b; cases a <;> cases b <;> simp
      have hb3 : ∀ a b c : Bool, (if (a && b && c) then (1 : ℚ) else 0) =
          (if a then 1 else 0) * (if b then 1 else 0) * (if c then 1 else 0) := by
        intro a b c; cases a <;> cases b <;> cases c <;> simp
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only [edMonOrdBool]; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; simp [n, pow_succ, mul_assoc]
      · dsimp only [edMonOrdBool]; simp_rw [(hg_edges _).2.1, hb1B]
        rw [hfactor inB (fun _ => 1) (fun _ => 1), hsB, hs1]; ring
      · dsimp only [edMonOrdBool]; simp_rw [(hg_edges _).1, hb1A]
        rw [hfactor inA (fun _ => 1) (fun _ => 1), hsA, hs1]; ring
      · dsimp only [edMonOrdBool]; simp_rw [(hg_edges _).2.1, (hg_edges _).2.2.2.1, hb2, he_inB]
        rw [hfactor inB inB (fun _ => 1), hsB, hs1]; ring
      · dsimp only [edMonOrdBool]; simp_rw [(hg_edges _).1, (hg_edges _).2.2.2.1, hb2, he_inA, he_inB]
        rw [hfactor inA inB (fun _ => 1), hsA, hsB, hs1]; ring
      · dsimp only [edMonOrdBool]; simp_rw [(hg_edges _).1, (hg_edges _).2.2.1, hb2, he_inA]
        rw [hfactor inA inA (fun _ => 1), hsA, hs1]; ring
      · dsimp only [edMonOrdBool]; simp_rw [(hg_edges _).2.1, (hg_edges _).2.2.2.1, (hg_edges _).2.2.2.2.2, hb3, he_inB]
        rw [hfactor inB inB inB, hsB]; ring
      · dsimp only [edMonOrdBool]; simp_rw [(hg_edges _).1, (hg_edges _).2.2.2.1, (hg_edges _).2.2.2.2.2, hb3, he_inA, he_inB]
        rw [hfactor inA inB inB, hsA, hsB]; ring
      · dsimp only [edMonOrdBool]; simp_rw [(hg_edges _).1, (hg_edges _).2.2.1, (hg_edges _).2.2.2.2.2, hb3, he_inA, he_inB]
        rw [hfactor inA inA inB, hsA, hsB]; ring
      · dsimp only [edMonOrdBool]; simp_rw [(hg_edges _).1, (hg_edges _).2.2.1, (hg_edges _).2.2.2.2.1, hb3, he_inA]
        rw [hfactor inA inA inA, hsA]; ring
    have hu236_eval : (∑ u236 : V × V × V, ((List.range 10).map fun m =>
        (if edMonOrdBool m (graph7Of G (equivFin7EdNe V (pq, u236, (p, q)))) then (1 : ℚ) else 0) *
          (((ec.p0 m).val : ℚ) - 40 * (((ec.pAB m).val : ℚ) * eAB + ((ec.pAW m).val : ℚ) * eAW +
            ((ec.pAW (edSwN m)).val : ℚ) * eBW + ((ec.pWW m).val : ℚ) * eW))).sum) =
        n ^ 3 * (evalEdHomQ (fun m => ((ec.p0 m).val : ℚ)) dp dq 1 -
          40 * (evalEdHomQ (fun m => ((ec.pAB m).val : ℚ)) dp dq 1 * eAB +
                evalEdHomQ (fun m => ((ec.pAW m).val : ℚ)) dp dq 1 * eAW +
                evalEdHomQ (fun m => ((ec.pAW m).val : ℚ)) dq dp 1 * eBW +
                evalEdHomQ (fun m => ((ec.pWW m).val : ℚ)) dp dq 1 * eW)) := by
      have h10 : List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
      rw [h10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finset.sum_add_distrib]
      simp_rw [← Finset.sum_mul]
      rw [hmon_sum 0 (by omega), hmon_sum 1 (by omega), hmon_sum 2 (by omega), hmon_sum 3 (by omega),
          hmon_sum 4 (by omega), hmon_sum 5 (by omega), hmon_sum 6 (by omega), hmon_sum 7 (by omega),
          hmon_sum 8 (by omega), hmon_sum 9 (by omega)]
      rw [← evalEdHomQ_edSw (fun m => ((ec.pAW m).val : ℚ)) dp dq 1]
      simp only [evalEdHomQ]; ring
    rw [hu236_eval]
    -- Reduce to `0 ≤ d1 ≤ d0 ≤ 181/500` by symmetry of `(p, q)`!
    have hW_card : ((W.card : ℚ) / n) = 1 - dp - dq := by
      have hAB_disj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro z hzA hzB
        exact false_of_triangle_of_cliqueFree_three hcf hpq
          (Finset.mem_filter.mp hzA).2 (Finset.mem_filter.mp hzB).2
      have hABW_disj : Disjoint (A ∪ B) W := Finset.sdiff_disjoint.symm
      have hun : (A ∪ B) ∪ W = Finset.univ := by ext z; simp [W]
      have hc : (A.card : ℚ) + (B.card : ℚ) + (W.card : ℚ) = n := by
        have h1 : ((A ∪ B) ∪ W).card = Fintype.card V := by rw [hun, Finset.card_univ]
        rw [Finset.card_union_of_disjoint hABW_disj, Finset.card_union_of_disjoint hAB_disj] at h1
        dsimp only [n]; exact_mod_cast h1
      dsimp only [dp, dq]; field_simp [ne_of_gt hn_pos]; linarith
    have hdp_0 : 0 ≤ dp := div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)
    have hdq_0 : 0 ≤ dq := div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)
    have hdp_D : dp ≤ 181 / 500 := by
      have hcap : 500 * (A.card : ℚ) ≤ 181 * n := by
        dsimp only [A, n]; exact_mod_cast deg_le_181_div_500_of_min_40 G hcf hn hmin p
      dsimp only [dp]; rw [div_le_iff₀ hn_pos]; linarith
    have hdq_D : dq ≤ 181 / 500 := by
      have hcap : 500 * (B.card : ℚ) ≤ 181 * n := by
        dsimp only [B, n]; exact_mod_cast deg_le_181_div_500_of_min_40 G hcf hn hmin q
      dsimp only [dq]; rw [div_le_iff₀ hn_pos]; linarith
    have hquad_pq : ∀ al be ga : ℚ, 0 ≤ al ∧ al ≤ 1 → 0 ≤ be ∧ be ≤ 1 → 0 ≤ ga ∧ ga ≤ 1 →
        al * dp + be * dq + ga * (1 - dp - dq) = 1 / 2 →
        (1 / 40 : ℚ) ≤ al * be * eAB + al * ga * eAW + be * ga * eBW + ga ^ 2 * eW := by
      intro al be ga hal hbe hga hsum
      rw [← hW_card] at hsum
      exact edge_quad_of_fractional_half G hcf hn hmin hpq hal hbe hga hsum
    suffices hcore : evalEdHomQ (fun m => ((ec.p0 m).val : ℚ)) dp dq 1 -
        40 * (evalEdHomQ (fun m => ((ec.pAB m).val : ℚ)) dp dq 1 * eAB +
              evalEdHomQ (fun m => ((ec.pAW m).val : ℚ)) dp dq 1 * eAW +
              evalEdHomQ (fun m => ((ec.pAW m).val : ℚ)) dq dp 1 * eBW +
              evalEdHomQ (fun m => ((ec.pWW m).val : ℚ)) dp dq 1 * eW) ≤ 0 by
      have hn5 : (0 : ℚ) ≤ n ^ 2 * n ^ 3 := mul_nonneg (sq_nonneg n) (pow_nonneg (le_of_lt hn_pos) 3)
      nlinarith
    by_cases hord : dq ≤ dp
    · obtain ⟨s, t, upper, l0, l1, l2, hs, hts, hup, hl0, hl1, hl2, hlsum, hdp_eq, hdq_eq⟩ :=
        cover_tri_submesh (D := 181 / 500) (M := ec.mSub) (by norm_num) hmSub hdq_0 hord hdp_D
      have hcell_pair := List.all_eq_true.mp (List.all_eq_true.mp hgrid s (List.mem_range.mpr hs)) t
        (List.mem_range.mpr (Nat.lt_succ_of_le hts))
      simp only [Bool.and_eq_true] at hcell_pair
      have hcell : checkEd3TriCell ec s t upper = true := by
        cases upper
        · exact hcell_pair.1
        · have hlt : Nat.blt t s = true := blt_of_lt (hup rfl)
          rw [hlt] at hcell_pair; exact hcell_pair.2
      refine checkEd3TriCell_point_bound ec hmSub hdiv s t upper hs hts hup hcell
        hl0 hl1 hl2 hlsum heAB_nn heAW_nn heBW_nn heW_nn hquad_pq ?_ ?_
      · rw [hdp_eq]; cases upper <;> (simp only [↓reduceIte, Bool.false_eq_true]; push_cast; ring)
      · rw [hdq_eq]; cases upper <;> (simp only [↓reduceIte, Bool.false_eq_true]; push_cast; ring)
    · have hord' : dp ≤ dq := le_of_not_ge hord
      obtain ⟨s, t, upper, l0, l1, l2, hs, hts, hup, hl0, hl1, hl2, hlsum, hdq_eq, hdp_eq⟩ :=
        cover_tri_submesh (D := 181 / 500) (M := ec.mSub) (by norm_num) hmSub hdp_0 hord' hdq_D
      have hcell_pair := List.all_eq_true.mp (List.all_eq_true.mp hgrid s (List.mem_range.mpr hs)) t
        (List.mem_range.mpr (Nat.lt_succ_of_le hts))
      simp only [Bool.and_eq_true] at hcell_pair
      have hcell : checkEd3TriCell ec s t upper = true := by
        cases upper
        · exact hcell_pair.1
        · have hlt : Nat.blt t s = true := blt_of_lt (hup rfl)
          rw [hlt] at hcell_pair; exact hcell_pair.2
      have hquad_qp : ∀ al be ga : ℚ, 0 ≤ al ∧ al ≤ 1 → 0 ≤ be ∧ be ≤ 1 → 0 ≤ ga ∧ ga ≤ 1 →
          al * dq + be * dp + ga * (1 - dq - dp) = 1 / 2 →
          (1 / 40 : ℚ) ≤ al * be * eAB + al * ga * eBW + be * ga * eAW + ga ^ 2 * eW := by
        intro al be ga hal hbe hga hsum
        have := hquad_pq be al ga hbe hal hga (by linarith)
        linarith
      have hsw := checkEd3TriCell_point_bound ec hmSub hdiv s t upper hs hts hup hcell
        hl0 hl1 hl2 hlsum heAB_nn heBW_nn heAW_nn heW_nn hquad_qp
        (by rw [hdq_eq]; cases upper <;> (simp only [↓reduceIte, Bool.false_eq_true]; push_cast; ring))
        (by rw [hdp_eq]; cases upper <;> (simp only [↓reduceIte, Bool.false_eq_true]; push_cast; ring))
      dsimp only at hsw
      rw [evalEdHomQ_sym_of_check hsym_p0, evalEdHomQ_sym_of_check hsym_pAB,
          evalEdHomQ_sym_of_check hsym_pWW] at hsw
      linarith
  · have h0 : ∀ v' : (V × V × V) × (V × V),
        rawEd3Ord ec (graph7Of G (equivFin7EdNe V (pq, v'))) = 0 := fun v' => by
      dsimp only [rawEd3Ord, rawEd3OrdPN]
      have he01 : (graph7Of G (equivFin7EdNe V (pq, v'))).e01 = false := by
        simp [graph7Of, equivFin7EdNe, p, q, hpq]
      rw [he01]; rfl
    simp [h0]

/-! ### `V^7` Soundness Proof for `Ne3Cert` (`sum_rawNe3Ord_nonpos`) -/

lemma evalNeHomQ_hom (p : Nat → ℚ) (a b i w d : ℚ) :
    evalNeHomQ p (d * a) (d * b) (d * i) (d * w) = d ^ 3 * evalNeHomQ p a b i w := by
  dsimp only [evalNeHomQ]; ring

lemma evalNeHomQ_neSw (p : Nat → ℚ) (a b i w : ℚ) :
    evalNeHomQ (fun m => p (neSwN m)) a b i w = evalNeHomQ p b a i w := by
  have hs : neSwN 0 = 10 ∧ neSwN 1 = 4 ∧ neSwN 2 = 11 ∧ neSwN 3 = 12 ∧ neSwN 4 = 1 ∧
      neSwN 5 = 5 ∧ neSwN 6 = 6 ∧ neSwN 7 = 13 ∧ neSwN 8 = 14 ∧ neSwN 9 = 15 ∧
      neSwN 10 = 0 ∧ neSwN 11 = 2 ∧ neSwN 12 = 3 ∧ neSwN 13 = 7 ∧ neSwN 14 = 8 ∧
      neSwN 15 = 9 ∧ neSwN 16 = 16 ∧ neSwN 17 = 17 ∧ neSwN 18 = 18 ∧ neSwN 19 = 19 := by decide
  rcases hs with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19⟩
  dsimp only [evalNeHomQ]
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

lemma evalNeHomQ_sym_of_check {p : Nat → PN}
    (hsym : ∀ m < 20, (p m).eqb (p (neSwN m)) = true) (a b i w : ℚ) :
    evalNeHomQ (fun m => ((p m).val : ℚ)) b a i w = evalNeHomQ (fun m => ((p m).val : ℚ)) a b i w := by
  rw [← evalNeHomQ_neSw]
  have h : ∀ m < 20, ((p (neSwN m)).val : ℚ) = ((p m).val : ℚ) := fun m hm => by
    exact_mod_cast (PN.val_eq_of_eqb (hsym m hm)).symm
  dsimp only [evalNeHomQ]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
      h 5 (by omega), h 6 (by omega), h 7 (by omega), h 8 (by omega), h 9 (by omega),
      h 10 (by omega), h 11 (by omega), h 12 (by omega), h 13 (by omega), h 14 (by omega),
      h 15 (by omega), h 16 (by omega), h 17 (by omega), h 18 (by omega), h 19 (by omega)]

/-- Sorting `(f0, f1, f2) ∈ [0, 1]^3` into one of the 6 Kuhn-Freudenthal sub-tetrahedra `qi < 6`! -/
private lemma kf_sort_bary {K x y z : ℕ} {f0 f1 f2 : ℚ}
    (hx : x < K) (hyx : y ≤ x) (hzy : z ≤ y)
    (hf0_0 : 0 ≤ f0) (hf0_1 : f0 ≤ 1)
    (hf1_0 : 0 ≤ f1) (hf1_1 : f1 ≤ 1)
    (hf2_0 : 0 ≤ f2) (hf2_1 : f2 ≤ 1)
    (hbd_yx : y = x → f1 ≤ f0) (hbd_zy : z = y → f2 ≤ f1) :
    ∃ (qi : ℕ) (l0 l1 l2 l3 : ℚ),
      qi < 6 ∧ 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ l0 + l1 + l2 + l3 = 1 ∧
      let q := perm3P qi
      let x1 := x + kfStepX q.q0; let y1 := y + kfStepY q.q0; let z1 := z + kfStepZ q.q0
      let x2 := x1 + kfStepX q.q1; let y2 := y1 + kfStepY q.q1; let z2 := z1 + kfStepZ q.q1
      let x3 := x2 + kfStepX q.q2; let y3 := y2 + kfStepY q.q2; let z3 := z2 + kfStepZ q.q2
      z ≤ y ∧ y ≤ x ∧ x ≤ K ∧
      z1 ≤ y1 ∧ y1 ≤ x1 ∧ x1 ≤ K ∧
      z2 ≤ y2 ∧ y2 ≤ x2 ∧ x2 ≤ K ∧
      z3 ≤ y3 ∧ y3 ≤ x3 ∧ x3 ≤ K ∧
      l0 * (x : ℚ) + l1 * (x1 : ℚ) + l2 * (x2 : ℚ) + l3 * (x3 : ℚ) = (x : ℚ) + f0 ∧
      l0 * (y : ℚ) + l1 * (y1 : ℚ) + l2 * (y2 : ℚ) + l3 * (y3 : ℚ) = (y : ℚ) + f1 ∧
      l0 * (z : ℚ) + l1 * (z1 : ℚ) + l2 * (z2 : ℚ) + l3 * (z3 : ℚ) = (z : ℚ) + f2 := by
  have hp : perm3P 0 = ⟨0, 1, 2⟩ ∧ perm3P 1 = ⟨0, 2, 1⟩ ∧ perm3P 2 = ⟨1, 0, 2⟩ ∧
      perm3P 3 = ⟨1, 2, 0⟩ ∧ perm3P 4 = ⟨2, 0, 1⟩ ∧ perm3P 5 = ⟨2, 1, 0⟩ := by decide
  have hkf : kfStepX 0 = 1 ∧ kfStepX 1 = 0 ∧ kfStepX 2 = 0 ∧
      kfStepY 0 = 0 ∧ kfStepY 1 = 1 ∧ kfStepY 2 = 0 ∧
      kfStepZ 0 = 0 ∧ kfStepZ 1 = 0 ∧ kfStepZ 2 = 1 := by decide
  rcases hp with ⟨p0, p1, p2, p3, p4, p5⟩
  by_cases h10 : f1 ≤ f0
  · by_cases h21 : f2 ≤ f1
    · -- qi = 0: f2 ≤ f1 ≤ f0
      refine ⟨0, 1 - f0, f0 - f1, f1 - f2, f2, by omega, by linarith, by linarith, by linarith, hf2_0, by ring, ?_⟩
      dsimp only; rw [p0]; simp only [hkf]
      refine ⟨hzy, hyx, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, ?_, ?_, ?_⟩ <;> (push_cast; ring)
    · by_cases h20 : f2 ≤ f0
      · -- qi = 1: f1 < f2 ≤ f0 => z < y
        have hzy_lt : z < y := by by_contra hge; have := hbd_zy (by omega); linarith
        refine ⟨1, 1 - f0, f0 - f2, f2 - f1, f1, by omega, by linarith, by linarith, by linarith, hf1_0, by ring, ?_⟩
        dsimp only; rw [p1]; simp only [hkf]
        refine ⟨hzy, hyx, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, ?_, ?_, ?_⟩ <;> (push_cast; ring)
      · -- qi = 4: f1 ≤ f0 < f2 => z < y
        have hzy_lt : z < y := by by_contra hge; have := hbd_zy (by omega); linarith
        refine ⟨4, 1 - f2, f2 - f0, f0 - f1, f1, by omega, by linarith, by linarith, by linarith, hf1_0, by ring, ?_⟩
        dsimp only; rw [p4]; simp only [hkf]
        refine ⟨hzy, hyx, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, ?_, ?_, ?_⟩ <;> (push_cast; ring)
  · have hyx_lt : y < x := by by_contra hge; have := hbd_yx (by omega); linarith
    by_cases h20 : f2 ≤ f0
    · -- qi = 2: f2 ≤ f0 < f1 => y < x
      refine ⟨2, 1 - f1, f1 - f0, f0 - f2, f2, by omega, by linarith, by linarith, by linarith, hf2_0, by ring, ?_⟩
      dsimp only; rw [p2]; simp only [hkf]
      refine ⟨hzy, hyx, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, ?_, ?_, ?_⟩ <;> (push_cast; ring)
    · by_cases h21 : f2 ≤ f1
      · -- qi = 3: f0 < f2 ≤ f1 => y < x
        refine ⟨3, 1 - f1, f1 - f2, f2 - f0, f0, by omega, by linarith, by linarith, by linarith, hf0_0, by ring, ?_⟩
        dsimp only; rw [p3]; simp only [hkf]
        refine ⟨hzy, hyx, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, ?_, ?_, ?_⟩ <;> (push_cast; ring)
      · -- qi = 5: f0 < f1 < f2 => z < y < x
        have hzy_lt : z < y := by by_contra hge; have := hbd_zy (by omega); linarith
        refine ⟨5, 1 - f2, f2 - f1, f1 - f0, f0, by omega, by linarith, by linarith, by linarith, hf0_0, by ring, ?_⟩
        dsimp only; rw [p5]; simp only [hkf]
        refine ⟨hzy, hyx, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, ?_, ?_, ?_⟩ <;> (push_cast; ring)

private lemma kfCornerPN_vals {K xk yk zk : ℕ} (hzy : zk ≤ yk) (hyx : yk ≤ xk) (hxK : xk ≤ K) :
    let den := 500 * K
    let c := kfCornerPN den xk yk zk
    (c.1.pos : ℚ) = (c.1.val : ℚ) ∧ (c.2.1.pos : ℚ) = (c.2.1.val : ℚ) ∧
    (c.2.2.1.pos : ℚ) = (c.2.2.1.val : ℚ) ∧ (c.2.2.2.pos : ℚ) = (c.2.2.2.val : ℚ) ∧
    (c.1.val : ℚ) = 181 * ((xk : ℚ) - (zk : ℚ)) ∧
    (c.2.1.val : ℚ) = 181 * ((yk : ℚ) - (zk : ℚ)) ∧
    (c.2.2.1.val : ℚ) = 181 * (zk : ℚ) ∧
    (c.2.2.2.val : ℚ) = (den : ℚ) - (c.1.val : ℚ) - (c.2.1.val : ℚ) - (c.2.2.1.val : ℚ) := by
  dsimp only [kfCornerPN]
  have hsum_le : 181 * (xk - zk) + 181 * (yk - zk) + 181 * zk ≤ 500 * K := by omega
  have hpos_val : ∀ n : ℕ, ((PN.ofNat n).pos : ℚ) = ((PN.ofNat n).val : ℚ) := fun n => by
    simp [PN.ofNat, PN.val]
  refine ⟨hpos_val _, hpos_val _, hpos_val _, hpos_val _, ?_, ?_, ?_, ?_⟩
  · rw [PN.ofNat_val]; push_cast [Nat.cast_sub (le_trans hzy hyx)]; ring
  · rw [PN.ofNat_val]; push_cast [Nat.cast_sub hzy]; ring
  · rw [PN.ofNat_val]; push_cast; ring
  · simp only [PN.ofNat_val]
    have hw_eq : 500 * K - 181 * (xk - zk) - 181 * (yk - zk) - 181 * zk =
        500 * K - (181 * (xk - zk) + 181 * (yk - zk) + 181 * zk) := by omega
    rw [hw_eq]; push_cast [Nat.cast_sub hsum_le]; ring

set_option maxHeartbeats 1600000 in
private lemma checkNe3TetCell_point_bound (nc : Ne3Cert) (hkSub : 0 < nc.kSub)
    (hdiv : nc.kSub ∣ 800000)
    (x y z qi : Nat)
    (hcell : checkNe3TetCell nc x y z qi = true)
    {l0 l1 l2 l3 a b iv eAB eAW eBW eIW eW : ℚ}
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hlsum : l0 + l1 + l2 + l3 = 1)
    (heAB : 0 ≤ eAB) (heAW : 0 ≤ eAW) (heBW : 0 ≤ eBW) (heIW : 0 ≤ eIW) (heW : 0 ≤ eW)
    (hquad : ∀ yA yB yI yW : ℚ,
      0 ≤ yA ∧ yA ≤ 1 → 0 ≤ yB ∧ yB ≤ 1 → 0 ≤ yI ∧ yI ≤ 1 → 0 ≤ yW ∧ yW ≤ 1 →
      yA * a + yB * b + yI * iv + yW * (1 - a - b - iv) = 1 / 2 →
      (1 / 40 : ℚ) ≤ yA * yB * eAB + yA * yW * eAW + yB * yW * eBW + yI * yW * eIW + yW ^ 2 * eW)
    (hg0 : z ≤ y ∧ y ≤ x ∧ x ≤ nc.kSub)
    (hg1 : let q := perm3P qi; z + kfStepZ q.q0 ≤ y + kfStepY q.q0 ∧ y + kfStepY q.q0 ≤ x + kfStepX q.q0 ∧ x + kfStepX q.q0 ≤ nc.kSub)
    (hg2 : let q := perm3P qi
           let x1 := x + kfStepX q.q0; let y1 := y + kfStepY q.q0; let z1 := z + kfStepZ q.q0
           z1 + kfStepZ q.q1 ≤ y1 + kfStepY q.q1 ∧ y1 + kfStepY q.q1 ≤ x1 + kfStepX q.q1 ∧ x1 + kfStepX q.q1 ≤ nc.kSub)
    (hg3 : let q := perm3P qi
           let x1 := x + kfStepX q.q0; let y1 := y + kfStepY q.q0; let z1 := z + kfStepZ q.q0
           let x2 := x1 + kfStepX q.q1; let y2 := y1 + kfStepY q.q1; let z2 := z1 + kfStepZ q.q1
           z2 + kfStepZ q.q2 ≤ y2 + kfStepY q.q2 ∧ y2 + kfStepY q.q2 ≤ x2 + kfStepX q.q2 ∧ x2 + kfStepX q.q2 ≤ nc.kSub)
    (hx_bary : let q := perm3P qi
               let x1 := x + kfStepX q.q0; let x2 := x1 + kfStepX q.q1; let x3 := x2 + kfStepX q.q2
               let z1 := z + kfStepZ q.q0; let z2 := z1 + kfStepZ q.q1; let z3 := z2 + kfStepZ q.q2
               181 * ((l0 * (x : ℚ) + l1 * (x1 : ℚ) + l2 * (x2 : ℚ) + l3 * (x3 : ℚ)) -
                      (l0 * (z : ℚ) + l1 * (z1 : ℚ) + l2 * (z2 : ℚ) + l3 * (z3 : ℚ))) = (500 * nc.kSub : Nat) * a)
    (hy_bary : let q := perm3P qi
               let y1 := y + kfStepY q.q0; let y2 := y1 + kfStepY q.q1; let y3 := y2 + kfStepY q.q2
               let z1 := z + kfStepZ q.q0; let z2 := z1 + kfStepZ q.q1; let z3 := z2 + kfStepZ q.q2
               181 * ((l0 * (y : ℚ) + l1 * (y1 : ℚ) + l2 * (y2 : ℚ) + l3 * (y3 : ℚ)) -
                      (l0 * (z : ℚ) + l1 * (z1 : ℚ) + l2 * (z2 : ℚ) + l3 * (z3 : ℚ))) = (500 * nc.kSub : Nat) * b)
    (hz_bary : let q := perm3P qi
               let z1 := z + kfStepZ q.q0; let z2 := z1 + kfStepZ q.q1; let z3 := z2 + kfStepZ q.q2
               181 * (l0 * (z : ℚ) + l1 * (z1 : ℚ) + l2 * (z2 : ℚ) + l3 * (z3 : ℚ)) = (500 * nc.kSub : Nat) * iv) :
    let w := 1 - a - b - iv
    let pQ (f : Nat → PN) : ℚ := evalNeHomQ (fun m => ((f m).val : ℚ)) a b iv w
    pQ nc.p0 - 40 * (pQ nc.pAB * eAB + pQ nc.pAW * eAW +
      evalNeHomQ (fun m => ((nc.pAW m).val : ℚ)) b a iv w * eBW + pQ nc.pIW * eIW + pQ nc.pWW * eW) ≤ 0 := by
  let den : Nat := 500 * nc.kSub
  have hden_pos : 0 < den := by dsimp only [den]; omega
  have hden_q : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden_pos
  let ratio : Nat := 800000 / nc.kSub
  have hrat_den : (ratio : ℚ) * (den : ℚ) = (20000 : ℚ) ^ 2 := by
    have h1 : ratio * nc.kSub = 800000 := Nat.div_mul_cancel hdiv
    have h2 : ratio * den = 400000000 := by dsimp only [den]; nlinarith
    have h3 : ((ratio * den : Nat) : ℚ) = (400000000 : ℚ) := by exact_mod_cast h2
    push_cast at h3; linarith
  let q := perm3P qi
  let x1 := x + kfStepX q.q0; let y1 := y + kfStepY q.q0; let z1 := z + kfStepZ q.q0
  let x2 := x1 + kfStepX q.q1; let y2 := y1 + kfStepY q.q1; let z2 := z1 + kfStepZ q.q1
  let x3 := x2 + kfStepX q.q2; let y3 := y2 + kfStepY q.q2; let z3 := z2 + kfStepZ q.q2
  let c0 := kfCornerPN den x y z
  let c1 := kfCornerPN den x1 y1 z1
  let c2 := kfCornerPN den x2 y2 z2
  let c3 := kfCornerPN den x3 y3 z3
  rcases kfCornerPN_vals hg0.1 hg0.2.1 hg0.2.2 with ⟨p0a, p0b, p0i, p0w, v0a, v0b, v0i, v0w⟩
  rcases kfCornerPN_vals hg1.1 hg1.2.1 hg1.2.2 with ⟨p1a, p1b, p1i, p1w, v1a, v1b, v1i, v1w⟩
  rcases kfCornerPN_vals hg2.1 hg2.2.1 hg2.2.2 with ⟨p2a, p2b, p2i, p2w, v2a, v2b, v2i, v2w⟩
  rcases kfCornerPN_vals hg3.1 hg3.2.1 hg3.2.2 with ⟨p3a, p3b, p3i, p3w, v3a, v3b, v3i, v3w⟩
  have ha_comb : l0 * (c0.1.val : ℚ) + l1 * (c1.1.val : ℚ) + l2 * (c2.1.val : ℚ) + l3 * (c3.1.val : ℚ) = (den : ℚ) * a := by
    dsimp only [c0, c1, c2, c3, den] at *; rw [v0a, v1a, v2a, v3a]; linarith [hx_bary]
  have hb_comb : l0 * (c0.2.1.val : ℚ) + l1 * (c1.2.1.val : ℚ) + l2 * (c2.2.1.val : ℚ) + l3 * (c3.2.1.val : ℚ) = (den : ℚ) * b := by
    dsimp only [c0, c1, c2, c3, den] at *; rw [v0b, v1b, v2b, v3b]; linarith [hy_bary]
  have hi_comb : l0 * (c0.2.2.1.val : ℚ) + l1 * (c1.2.2.1.val : ℚ) + l2 * (c2.2.2.1.val : ℚ) + l3 * (c3.2.2.1.val : ℚ) = (den : ℚ) * iv := by
    dsimp only [c0, c1, c2, c3, den] at *; rw [v0i, v1i, v2i, v3i]; linarith [hz_bary]
  have hw_comb : l0 * (c0.2.2.2.val : ℚ) + l1 * (c1.2.2.2.val : ℚ) + l2 * (c2.2.2.2.val : ℚ) + l3 * (c3.2.2.2.val : ℚ) = (den : ℚ) * (1 - a - b - iv) := by
    dsimp only [c0, c1, c2, c3, den] at ha_comb hb_comb hi_comb ⊢
    rw [v0w, v1w, v2w, v3w]
    linear_combination ((500 * nc.kSub : Nat) : ℚ) * hlsum - ha_comb - hb_comb - hi_comb
  let Bw := bernTetWeights l0 l1 l2 l3
  have hBw_nn := bernTetWeights_nonneg hl0 hl1 hl2 hl3
  have hBw_sum : Bw.sum = 1 := by dsimp only [Bw]; rw [bernTetWeights_sum, hlsum]; norm_num
  let yDen : ℚ := 20000 * (den : ℚ)
  have hyDen_pos : 0 < yDen := mul_pos (by norm_num) hden_q
  -- Verify `validGrid = true` in `checkNe3TetCell`!
  have hvalid : (Nat.ble z y && Nat.ble y x && Nat.ble x nc.kSub &&
      Nat.ble z1 y1 && Nat.ble y1 x1 && Nat.ble x1 nc.kSub &&
      Nat.ble z2 y2 && Nat.ble y2 x2 && Nat.ble x2 nc.kSub &&
      Nat.ble z3 y3 && Nat.ble y3 x3 && Nat.ble x3 nc.kSub) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ble_of_le hg0.1, ble_of_le hg0.2.1⟩, ble_of_le hg0.2.2⟩,
      ble_of_le hg1.1⟩, ble_of_le hg1.2.1⟩, ble_of_le hg1.2.2⟩,
      ble_of_le hg2.1⟩, ble_of_le hg2.2.1⟩, ble_of_le hg2.2.2⟩,
      ble_of_le hg3.1⟩, ble_of_le hg3.2.1⟩, ble_of_le hg3.2.2⟩
  dsimp only [checkNe3TetCell] at hcell
  change (if !(Nat.ble z y && Nat.ble y x && Nat.ble x nc.kSub &&
      Nat.ble z1 y1 && Nat.ble y1 x1 && Nat.ble x1 nc.kSub &&
      Nat.ble z2 y2 && Nat.ble y2 x2 && Nat.ble x2 nc.kSub &&
      Nat.ble z3 y3 && Nat.ble y3 x3 && Nat.ble x3 nc.kSub) then true else _) = true at hcell
  rw [hvalid] at hcell
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcell
  let evalC (w : Ne3Wit) (c : PN × PN × PN × PN) : Bool × PN × PN × PN × PN :=
    let av := c.1.pos; let bv := c.2.1.pos; let iv_ := c.2.2.1.pos; let wv := c.2.2.2.pos
    let yA := PN.add (PN.ofNat (10000 * den)) (PN.add (w.lAW.mulNat (2 * wv)) (PN.add (w.lAB.mulNat (2 * bv)) (w.lAI.mulNat (2 * iv_))))
    let yB := PN.add (PN.ofNat (10000 * den)) (PN.add (PN.sub (w.lBW.mulNat (2 * wv)) (w.lAB.mulNat (2 * av))) (w.lBI.mulNat (2 * iv_)))
    let yI := PN.add (PN.ofNat (10000 * den)) (PN.sub (w.lIW.mulNat (2 * wv)) (PN.add (w.lAI.mulNat (2 * av)) (w.lBI.mulNat (2 * bv))))
    let yW := PN.sub (PN.ofNat (10000 * den)) (PN.add (w.lAW.mulNat (2 * av)) (PN.add (w.lBW.mulNat (2 * bv)) (w.lIW.mulNat (2 * iv_))))
    let ok := PN.zero.leb yA && yA.leb (PN.ofNat (20000 * den)) && PN.zero.leb yB && yB.leb (PN.ofNat (20000 * den)) &&
              PN.zero.leb yI && yI.leb (PN.ofNat (20000 * den)) && PN.zero.leb yW && yW.leb (PN.ofNat (20000 * den))
    (ok, yA, yB, yI, yW)
  have hwit_step : ∀ w : Ne3Wit,
      let r0 := evalC w c0; let r1 := evalC w c1; let r2 := evalC w c2; let r3 := evalC w c3
      (r0.1 && r1.1 && r2.1 && r3.1) = true →
      (w.wt : ℚ) * (6 * yDen ^ 2) ≤
        40 * (w.wt : ℚ) *
          (dotListPNQ (blossom6QuadTetList r0.2.1 r1.2.1 r2.2.1 r3.2.1 r0.2.2.1 r1.2.2.1 r2.2.2.1 r3.2.2.1) Bw * eAB +
           dotListPNQ (blossom6QuadTetList r0.2.1 r1.2.1 r2.2.1 r3.2.1 r0.2.2.2.2 r1.2.2.2.2 r2.2.2.2.2 r3.2.2.2.2) Bw * eAW +
           dotListPNQ (blossom6QuadTetList r0.2.2.1 r1.2.2.1 r2.2.2.1 r3.2.2.1 r0.2.2.2.2 r1.2.2.2.2 r2.2.2.2.2 r3.2.2.2.2) Bw * eBW +
           dotListPNQ (blossom6QuadTetList r0.2.2.2.1 r1.2.2.2.1 r2.2.2.2.1 r3.2.2.2.1 r0.2.2.2.2 r1.2.2.2.2 r2.2.2.2.2 r3.2.2.2.2) Bw * eIW +
           dotListPNQ (blossom6QuadTetList r0.2.2.2.2 r1.2.2.2.2 r2.2.2.2.2 r3.2.2.2.2 r0.2.2.2.2 r1.2.2.2.2 r2.2.2.2.2 r3.2.2.2.2) Bw * eW) := by
    intro w; dsimp only; intro hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨hok0, hok1⟩, hok2⟩, hok3⟩
    have hbnd : ∀ (c : PN × PN × PN × PN), (evalC w c).1 = true →
        let r := evalC w c
        0 ≤ (r.2.1.val : ℚ) ∧ (r.2.1.val : ℚ) ≤ yDen ∧
        0 ≤ (r.2.2.1.val : ℚ) ∧ (r.2.2.1.val : ℚ) ≤ yDen ∧
        0 ≤ (r.2.2.2.1.val : ℚ) ∧ (r.2.2.2.1.val : ℚ) ≤ yDen ∧
        0 ≤ (r.2.2.2.2.val : ℚ) ∧ (r.2.2.2.2.val : ℚ) ≤ yDen := by
      intro c hk; dsimp only [evalC] at hk ⊢
      simp only [Bool.and_eq_true] at hk
      rcases hk with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      rcases pn_bnd_of_leb h1 h2 with ⟨u1, u2⟩
      rcases pn_bnd_of_leb h3 h4 with ⟨u3, u4⟩
      rcases pn_bnd_of_leb h5 h6 with ⟨u5, u6⟩
      rcases pn_bnd_of_leb h7 h8 with ⟨u7, u8⟩
      exact ⟨u1, u2.trans_eq (by push_cast; rfl), u3, u4.trans_eq (by push_cast; rfl),
             u5, u6.trans_eq (by push_cast; rfl), u7, u8.trans_eq (by push_cast; rfl)⟩
    have hcvx : ∀ (v0 v1 v2 v3 : ℚ), 0 ≤ v0 → v0 ≤ yDen → 0 ≤ v1 → v1 ≤ yDen →
        0 ≤ v2 → v2 ≤ yDen → 0 ≤ v3 → v3 ≤ yDen →
        0 ≤ (l0 * v0 + l1 * v1 + l2 * v2 + l3 * v3) / yDen ∧ (l0 * v0 + l1 * v1 + l2 * v2 + l3 * v3) / yDen ≤ 1 := by
      intro v0 v1 v2 v3 q0 u0 q1 u1 q2 u2 q3 u3
      refine ⟨div_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hl0 q0) (mul_nonneg hl1 q1))
        (mul_nonneg hl2 q2)) (mul_nonneg hl3 q3)) (le_of_lt hyDen_pos), (div_le_one hyDen_pos).mpr ?_⟩
      calc l0 * v0 + l1 * v1 + l2 * v2 + l3 * v3
          ≤ l0 * yDen + l1 * yDen + l2 * yDen + l3 * yDen :=
            add_le_add (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left u0 hl0) (mul_le_mul_of_nonneg_left u1 hl1))
              (mul_le_mul_of_nonneg_left u2 hl2)) (mul_le_mul_of_nonneg_left u3 hl3)
        _ = (l0 + l1 + l2 + l3) * yDen := by ring
        _ = yDen := by rw [hlsum, one_mul]
    rcases hbnd c0 hok0 with ⟨a0_0, a0_1, b0_0, b0_1, i0_0, i0_1, w0_0, w0_1⟩
    rcases hbnd c1 hok1 with ⟨a1_0, a1_1, b1_0, b1_1, i1_0, i1_1, w1_0, w1_1⟩
    rcases hbnd c2 hok2 with ⟨a2_0, a2_1, b2_0, b2_1, i2_0, i2_1, w2_0, w2_1⟩
    rcases hbnd c3 hok3 with ⟨a3_0, a3_1, b3_0, b3_1, i3_0, i3_1, w3_0, w3_1⟩
    set r0 := evalC w c0; set r1 := evalC w c1; set r2 := evalC w c2; set r3 := evalC w c3
    let A_num : ℚ := l0 * (r0.2.1.val : ℚ) + l1 * (r1.2.1.val : ℚ) + l2 * (r2.2.1.val : ℚ) + l3 * (r3.2.1.val : ℚ)
    let B_num : ℚ := l0 * (r0.2.2.1.val : ℚ) + l1 * (r1.2.2.1.val : ℚ) + l2 * (r2.2.2.1.val : ℚ) + l3 * (r3.2.2.1.val : ℚ)
    let I_num : ℚ := l0 * (r0.2.2.2.1.val : ℚ) + l1 * (r1.2.2.2.1.val : ℚ) + l2 * (r2.2.2.2.1.val : ℚ) + l3 * (r3.2.2.2.1.val : ℚ)
    let W_num : ℚ := l0 * (r0.2.2.2.2.val : ℚ) + l1 * (r1.2.2.2.2.val : ℚ) + l2 * (r2.2.2.2.2.val : ℚ) + l3 * (r3.2.2.2.2.val : ℚ)
    let yA : ℚ := A_num / yDen; let yB : ℚ := B_num / yDen; let yI : ℚ := I_num / yDen; let yW : ℚ := W_num / yDen
    have hyA01 := hcvx _ _ _ _ a0_0 a0_1 a1_0 a1_1 a2_0 a2_1 a3_0 a3_1
    have hyB01 := hcvx _ _ _ _ b0_0 b0_1 b1_0 b1_1 b2_0 b2_1 b3_0 b3_1
    have hyI01 := hcvx _ _ _ _ i0_0 i0_1 i1_0 i1_1 i2_0 i2_1 i3_0 i3_1
    have hyW01 := hcvx _ _ _ _ w0_0 w0_1 w1_0 w1_1 w2_0 w2_1 w3_0 w3_1
    clear a0_0 a0_1 b0_0 b0_1 i0_0 i0_1 w0_0 w0_1 a1_0 a1_1 b1_0 b1_1 i1_0 i1_1 w1_0 w1_1
          a2_0 a2_1 b2_0 b2_1 i2_0 i2_1 w2_0 w2_1 a3_0 a3_1 b3_0 b3_1 i3_0 i3_1 w3_0 w3_1
          hbnd hcvx hok0 hok1 hok2 hok3
    let w_pt : ℚ := 1 - a - b - iv
    have hA_eq : A_num = 10000 * (den : ℚ) + 2 * ((den : ℚ) * w_pt) * (w.lAW.val : ℚ) +
        2 * ((den : ℚ) * b) * (w.lAB.val : ℚ) + 2 * ((den : ℚ) * iv) * (w.lAI.val : ℚ) := by
      dsimp only [A_num, r0, r1, r2, r3, evalC]
      simp only [PN.add_val, PN.ofNat_val, PN.mulNat_val]; push_cast
      dsimp only [c0, c1, c2, c3, den] at hw_comb hb_comb hi_comb ⊢
      rw [p0w, p0b, p0i, p1w, p1b, p1i, p2w, p2b, p2i, p3w, p3b, p3i]
      linear_combination 10000 * ((500 * nc.kSub : Nat) : ℚ) * hlsum + 2 * (w.lAW.val : ℚ) * hw_comb +
        2 * (w.lAB.val : ℚ) * hb_comb + 2 * (w.lAI.val : ℚ) * hi_comb
    have hB_eq : B_num = 10000 * (den : ℚ) + 2 * ((den : ℚ) * w_pt) * (w.lBW.val : ℚ) -
        2 * ((den : ℚ) * a) * (w.lAB.val : ℚ) + 2 * ((den : ℚ) * iv) * (w.lBI.val : ℚ) := by
      dsimp only [B_num, r0, r1, r2, r3, evalC]
      simp only [PN.add_val, PN.sub_val, PN.ofNat_val, PN.mulNat_val]; push_cast
      dsimp only [c0, c1, c2, c3, den] at hw_comb ha_comb hi_comb ⊢
      rw [p0w, p0a, p0i, p1w, p1a, p1i, p2w, p2a, p2i, p3w, p3a, p3i]
      linear_combination 10000 * ((500 * nc.kSub : Nat) : ℚ) * hlsum + 2 * (w.lBW.val : ℚ) * hw_comb -
        2 * (w.lAB.val : ℚ) * ha_comb + 2 * (w.lBI.val : ℚ) * hi_comb
    have hI_eq : I_num = 10000 * (den : ℚ) + 2 * ((den : ℚ) * w_pt) * (w.lIW.val : ℚ) -
        2 * ((den : ℚ) * a) * (w.lAI.val : ℚ) - 2 * ((den : ℚ) * b) * (w.lBI.val : ℚ) := by
      dsimp only [I_num, r0, r1, r2, r3, evalC]
      simp only [PN.add_val, PN.sub_val, PN.ofNat_val, PN.mulNat_val]; push_cast
      dsimp only [c0, c1, c2, c3, den] at hw_comb ha_comb hb_comb ⊢
      rw [p0w, p0a, p0b, p1w, p1a, p1b, p2w, p2a, p2b, p3w, p3a, p3b]
      linear_combination 10000 * ((500 * nc.kSub : Nat) : ℚ) * hlsum + 2 * (w.lIW.val : ℚ) * hw_comb -
        2 * (w.lAI.val : ℚ) * ha_comb - 2 * (w.lBI.val : ℚ) * hb_comb
    have hW_eq : W_num = 10000 * (den : ℚ) - 2 * ((den : ℚ) * a) * (w.lAW.val : ℚ) -
        2 * ((den : ℚ) * b) * (w.lBW.val : ℚ) - 2 * ((den : ℚ) * iv) * (w.lIW.val : ℚ) := by
      dsimp only [W_num, r0, r1, r2, r3, evalC]
      simp only [PN.add_val, PN.sub_val, PN.ofNat_val, PN.mulNat_val]; push_cast
      dsimp only [c0, c1, c2, c3, den] at ha_comb hb_comb hi_comb ⊢
      rw [p0a, p0b, p0i, p1a, p1b, p1i, p2a, p2b, p2i, p3a, p3b, p3i]
      linear_combination 10000 * ((500 * nc.kSub : Nat) : ℚ) * hlsum - 2 * (w.lAW.val : ℚ) * ha_comb -
        2 * (w.lBW.val : ℚ) * hb_comb - 2 * (w.lIW.val : ℚ) * hi_comb
    have hhalf : yA * a + yB * b + yI * iv + yW * w_pt = 1 / 2 := by
      dsimp only [yA, yB, yI, yW, yDen, w_pt] at hA_eq hB_eq hI_eq hW_eq ⊢
      rw [hA_eq, hB_eq, hI_eq, hW_eq]; field_simp [ne_of_gt hden_q]; ring
    have hq_ineq := hquad yA yB yI yW hyA01 hyB01 hyI01 hyW01 hhalf
    rw [blossom6QuadTetList_dot r0.2.1 r1.2.1 r2.2.1 r3.2.1 r0.2.2.1 r1.2.2.1 r2.2.2.1 r3.2.2.1,
        blossom6QuadTetList_dot r0.2.1 r1.2.1 r2.2.1 r3.2.1 r0.2.2.2.2 r1.2.2.2.2 r2.2.2.2.2 r3.2.2.2.2,
        blossom6QuadTetList_dot r0.2.2.1 r1.2.2.1 r2.2.2.1 r3.2.2.1 r0.2.2.2.2 r1.2.2.2.2 r2.2.2.2.2 r3.2.2.2.2,
        blossom6QuadTetList_dot r0.2.2.2.1 r1.2.2.2.1 r2.2.2.2.1 r3.2.2.2.1 r0.2.2.2.2 r1.2.2.2.2 r2.2.2.2.2 r3.2.2.2.2,
        blossom6QuadTetList_dot r0.2.2.2.2 r1.2.2.2.2 r2.2.2.2.2 r3.2.2.2.2 r0.2.2.2.2 r1.2.2.2.2 r2.2.2.2.2 r3.2.2.2.2, hlsum]
    change (w.wt : ℚ) * (6 * yDen ^ 2) ≤ 40 * (w.wt : ℚ) *
      (6 * 1 * A_num * B_num * eAB + 6 * 1 * A_num * W_num * eAW +
       6 * 1 * B_num * W_num * eBW + 6 * 1 * I_num * W_num * eIW + 6 * 1 * W_num * W_num * eW)
    rw [show A_num = yA * yDen from (div_mul_cancel₀ A_num (ne_of_gt hyDen_pos)).symm,
        show B_num = yB * yDen from (div_mul_cancel₀ B_num (ne_of_gt hyDen_pos)).symm,
        show I_num = yI * yDen from (div_mul_cancel₀ I_num (ne_of_gt hyDen_pos)).symm,
        show W_num = yW * yDen from (div_mul_cancel₀ W_num (ne_of_gt hyDen_pos)).symm]
    have hm := mul_le_mul_of_nonneg_left hq_ineq
      (show (0 : ℚ) ≤ 40 * (w.wt : ℚ) * (6 * yDen ^ 2) from
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg w.wt)) (mul_nonneg (by norm_num) (sq_nonneg yDen)))
    linarith
  let loopFn := checkNe3TetCell.loopW c0 c1 c2 c3 evalC
  have hloop : ∀ (ws : List Ne3Wit) (wAcc : Nat) (qAB qAW qBW qIW qWW : List PN),
      qAB.length = 20 → qAW.length = 20 → qBW.length = 20 → qIW.length = 20 → qWW.length = 20 →
      ((wAcc : ℚ) * (6 * yDen ^ 2) ≤
        40 * (dotListPNQ qAB Bw * eAB + dotListPNQ qAW Bw * eAW +
              dotListPNQ qBW Bw * eBW + dotListPNQ qIW Bw * eIW + dotListPNQ qWW Bw * eW)) →
      let (okW, wSum, rAB, rAW, rBW, rIW, rWW) := loopFn ws wAcc qAB qAW qBW qIW qWW
      okW = true →
      (wSum : ℚ) * (6 * yDen ^ 2) ≤
        40 * (dotListPNQ rAB Bw * eAB + dotListPNQ rAW Bw * eAW +
              dotListPNQ rBW Bw * eBW + dotListPNQ rIW Bw * eIW + dotListPNQ rWW Bw * eW) := by
    intro ws; induction ws with
    | nil => intro wAcc qAB qAW qBW qIW qWW _ _ _ _ _ hinv _; exact hinv
    | cons w wt ih =>
      intro wAcc qAB qAW qBW qIW qWW l1 l2 l3 l4 l5 hinv
      dsimp only [loopFn, checkNe3TetCell.loopW]
      set r0 := evalC w c0; set r1 := evalC w c1; set r2 := evalC w c2; set r3 := evalC w c3
      change (let (okW, wSum, rAB, rAW, rBW, rIW, rWW) :=
        if !(r0.1 && r1.1 && r2.1 && r3.1) then (false, 0, [], [], [], [], [])
        else (loopFn wt (wAcc + w.wt)
          (listAddScaledPN w.wt qAB (blossom6QuadTetList r0.2.1 r1.2.1 r2.2.1 r3.2.1 r0.2.2.1 r1.2.2.1 r2.2.2.1 r3.2.2.1))
          (listAddScaledPN w.wt qAW (blossom6QuadTetList r0.2.1 r1.2.1 r2.2.1 r3.2.1 r0.2.2.2.2 r1.2.2.2.2 r2.2.2.2.2 r3.2.2.2.2))
          (listAddScaledPN w.wt qBW (blossom6QuadTetList r0.2.2.1 r1.2.2.1 r2.2.2.1 r3.2.2.1 r0.2.2.2.2 r1.2.2.2.2 r2.2.2.2.2 r3.2.2.2.2))
          (listAddScaledPN w.wt qIW (blossom6QuadTetList r0.2.2.2.1 r1.2.2.2.1 r2.2.2.2.1 r3.2.2.2.1 r0.2.2.2.2 r1.2.2.2.2 r2.2.2.2.2 r3.2.2.2.2))
          (listAddScaledPN w.wt qWW (blossom6QuadTetList r0.2.2.2.2 r1.2.2.2.2 r2.2.2.2.2 r3.2.2.2.2 r0.2.2.2.2 r1.2.2.2.2 r2.2.2.2.2 r3.2.2.2.2)))
        okW = true → _)
      cases hcond : (r0.1 && r1.1 && r2.1 && r3.1)
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hstep := hwit_step w hcond
        refine ih (wAcc + w.wt) _ _ _ _ _
          (listAddScaledPN_len_eq l1 rfl)
          (listAddScaledPN_len_eq l2 rfl)
          (listAddScaledPN_len_eq l3 rfl)
          (listAddScaledPN_len_eq l4 rfl)
          (listAddScaledPN_len_eq l5 rfl) ?_
        rw [dotListPNQ_addScaled w.wt _ _ Bw (by rw [l1]; rfl) rfl,
            dotListPNQ_addScaled w.wt _ _ Bw (by rw [l2]; rfl) rfl,
            dotListPNQ_addScaled w.wt _ _ Bw (by rw [l3]; rfl) rfl,
            dotListPNQ_addScaled w.wt _ _ Bw (by rw [l4]; rfl) rfl,
            dotListPNQ_addScaled w.wt _ _ Bw (by rw [l5]; rfl) rfl]
        push_cast; linarith
  set res := loopFn (nc.cellWits (((x * nc.kSub + y) * nc.kSub + z) * 6 + qi)) 0
    (List.replicate 20 PN.zero) (List.replicate 20 PN.zero) (List.replicate 20 PN.zero)
    (List.replicate 20 PN.zero) (List.replicate 20 PN.zero)
  change (if !res.1 then false else _) = true at hcell
  cases hokW : res.1
  · rw [hokW] at hcell; cases hcell
  · rw [hokW] at hcell
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcell
    rcases hcell with ⟨⟨⟨⟨⟨hbP0, hqAB⟩, hqAW⟩, hqBW⟩, hqIW⟩, hqWW⟩
    have hzero_inv : ((0 : Nat) : ℚ) * (6 * yDen ^ 2) ≤
        40 * (dotListPNQ (List.replicate 20 PN.zero) Bw * eAB +
              dotListPNQ (List.replicate 20 PN.zero) Bw * eAW +
              dotListPNQ (List.replicate 20 PN.zero) Bw * eBW +
              dotListPNQ (List.replicate 20 PN.zero) Bw * eIW +
              dotListPNQ (List.replicate 20 PN.zero) Bw * eW) := by
      rw [dotListPNQ_replicate_zero]; simp
    have hwSum_le := hloop _ 0 _ _ _ _ _ rfl rfl rfl rfl rfl hzero_inv hokW
    let w_pt : ℚ := 1 - a - b - iv
    have hP0_dot : dotListPNQ (blossom6NeTetList nc.p0 false c0 c1 c2 c3) Bw =
        6 * (den : ℚ) ^ 3 * evalNeHomQ (fun m => ((nc.p0 m).val : ℚ)) a b iv w_pt := by
      rw [blossom6NeTetList_dot]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ha_comb, hb_comb, hi_comb, hw_comb, evalNeHomQ_hom]; ring
    have hP0_le_cap := dotListPNQ_le_cap hbP0 hBw_nn
    have hlen20 : (blossom6NeTetList nc.p0 false c0 c1 c2 c3).length = 20 := rfl
    have hBw_len20 : Bw.length ≤ 20 := le_refl 20
    have hcap_eq : ((PN.ofNat (6 * (500 * nc.kSub) * (500 * nc.kSub) * (500 * nc.kSub) * res.2.1)).val : ℚ) =
        6 * (den : ℚ) ^ 3 * (res.2.1 : ℚ) := by
      rw [PN.ofNat_val]; dsimp only [den]; push_cast; ring
    rw [hlen20, List.take_of_length_le hBw_len20, hBw_sum, mul_one, hcap_eq, hP0_dot] at hP0_le_cap
    have hP0_le_wSum : evalNeHomQ (fun m => ((nc.p0 m).val : ℚ)) a b iv w_pt ≤ (res.2.1 : ℚ) :=
      le_of_mul_le_mul_left hP0_le_cap (mul_pos (by norm_num) (pow_pos hden_q 3))
    have hmap_ratio : ∀ (xs : List PN),
        dotListPNQ (xs.map fun v => v.mulNat ratio) Bw = (ratio : ℚ) * dotListPNQ xs Bw := by
      intro xs
      have hgen : ∀ (ys : List PN) (ws : List ℚ),
          dotListPNQ (ys.map fun v => v.mulNat ratio) ws = (ratio : ℚ) * dotListPNQ ys ws := by
        intro ys; induction ys with
        | nil => intro _; simp [dotListPNQ]
        | cons u ut ih =>
          intro ws; cases ws with
          | nil => simp [dotListPNQ]
          | cons w wt => simp only [List.map_cons, dotListPNQ]; rw [PN.mulNat_val, ih]; push_cast; ring
      exact hgen xs Bw
    have hrat_yDen : (ratio : ℚ) * (6 * (den : ℚ) ^ 3) = 6 * yDen ^ 2 := by
      dsimp only [yDen]
      calc (ratio : ℚ) * (6 * (den : ℚ) ^ 3) = 6 * ((ratio : ℚ) * (den : ℚ)) * (den : ℚ) ^ 2 := by ring
        _ = 6 * (20000 : ℚ) ^ 2 * (den : ℚ) ^ 2 := by rw [hrat_den]
        _ = 6 * (20000 * (den : ℚ)) ^ 2 := by ring
    have hscale_ne : ∀ E : ℚ, (ratio : ℚ) * (6 * ((den : ℚ) ^ 3 * E)) = 6 * yDen ^ 2 * E := fun E => by
      linear_combination E * hrat_yDen
    have hAB_le : dotListPNQ res.2.2.1 Bw ≤ 6 * yDen ^ 2 * evalNeHomQ (fun m => ((nc.pAB m).val : ℚ)) a b iv w_pt := by
      have h1 := dotListPNQ_le_of_zipLe hqAB hBw_nn
      rw [hmap_ratio, blossom6NeTetList_dot] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [ha_comb, hb_comb, hi_comb, hw_comb, evalNeHomQ_hom, hscale_ne] at h1; exact h1
    have hAW_le : dotListPNQ res.2.2.2.1 Bw ≤ 6 * yDen ^ 2 * evalNeHomQ (fun m => ((nc.pAW m).val : ℚ)) a b iv w_pt := by
      have h1 := dotListPNQ_le_of_zipLe hqAW hBw_nn
      rw [hmap_ratio, blossom6NeTetList_dot] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [ha_comb, hb_comb, hi_comb, hw_comb, evalNeHomQ_hom, hscale_ne] at h1; exact h1
    have hBW_le : dotListPNQ res.2.2.2.2.1 Bw ≤ 6 * yDen ^ 2 * evalNeHomQ (fun m => ((nc.pAW m).val : ℚ)) b a iv w_pt := by
      have h1 := dotListPNQ_le_of_zipLe hqBW hBw_nn
      rw [hmap_ratio, blossom6NeTetList_dot] at h1; simp only [↓reduceIte] at h1
      rw [ha_comb, hb_comb, hi_comb, hw_comb, evalNeHomQ_hom, hscale_ne] at h1; exact h1
    have hIW_le : dotListPNQ res.2.2.2.2.2.1 Bw ≤ 6 * yDen ^ 2 * evalNeHomQ (fun m => ((nc.pIW m).val : ℚ)) a b iv w_pt := by
      have h1 := dotListPNQ_le_of_zipLe hqIW hBw_nn
      rw [hmap_ratio, blossom6NeTetList_dot] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [ha_comb, hb_comb, hi_comb, hw_comb, evalNeHomQ_hom, hscale_ne] at h1; exact h1
    have hWW_le : dotListPNQ res.2.2.2.2.2.2 Bw ≤ 6 * yDen ^ 2 * evalNeHomQ (fun m => ((nc.pWW m).val : ℚ)) a b iv w_pt := by
      have h1 := dotListPNQ_le_of_zipLe hqWW hBw_nn
      rw [hmap_ratio, blossom6NeTetList_dot] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [ha_comb, hb_comb, hi_comb, hw_comb, evalNeHomQ_hom, hscale_ne] at h1; exact h1
    have hm1 := mul_le_mul_of_nonneg_right hAB_le heAB
    have hm2 := mul_le_mul_of_nonneg_right hAW_le heAW
    have hm3 := mul_le_mul_of_nonneg_right hBW_le heBW
    have hm4 := mul_le_mul_of_nonneg_right hIW_le heIW
    have hm5 := mul_le_mul_of_nonneg_right hWW_le heW
    have hp0_y : (6 * yDen ^ 2) * evalNeHomQ (fun m => ((nc.p0 m).val : ℚ)) a b iv w_pt ≤
        (res.2.1 : ℚ) * (6 * yDen ^ 2) := by
      linarith [mul_le_mul_of_nonneg_left hP0_le_wSum
        (show (0 : ℚ) ≤ 6 * yDen ^ 2 from mul_nonneg (by norm_num) (sq_nonneg yDen))]
    have htot : (6 * yDen ^ 2) * evalNeHomQ (fun m => ((nc.p0 m).val : ℚ)) a b iv w_pt ≤
        (6 * yDen ^ 2) * (40 * (evalNeHomQ (fun m => ((nc.pAB m).val : ℚ)) a b iv w_pt * eAB +
          evalNeHomQ (fun m => ((nc.pAW m).val : ℚ)) a b iv w_pt * eAW +
          evalNeHomQ (fun m => ((nc.pAW m).val : ℚ)) b a iv w_pt * eBW +
          evalNeHomQ (fun m => ((nc.pIW m).val : ℚ)) a b iv w_pt * eIW +
          evalNeHomQ (fun m => ((nc.pWW m).val : ℚ)) a b iv w_pt * eW)) := by linarith
    have hfin := le_of_mul_le_mul_left htot (mul_pos (by norm_num) (sq_pos_of_pos hyDen_pos))
    dsimp only; linarith

private lemma neTrips_table :
    (neTripA 0, neTripB 0, neTripC 0) = (0, 0, 0) ∧
    (neTripA 1, neTripB 1, neTripC 1) = (0, 0, 1) ∧
    (neTripA 2, neTripB 2, neTripC 2) = (0, 0, 2) ∧
    (neTripA 3, neTripB 3, neTripC 3) = (0, 0, 3) ∧
    (neTripA 4, neTripB 4, neTripC 4) = (0, 1, 1) ∧
    (neTripA 5, neTripB 5, neTripC 5) = (0, 1, 2) ∧
    (neTripA 6, neTripB 6, neTripC 6) = (0, 1, 3) ∧
    (neTripA 7, neTripB 7, neTripC 7) = (0, 2, 2) ∧
    (neTripA 8, neTripB 8, neTripC 8) = (0, 2, 3) ∧
    (neTripA 9, neTripB 9, neTripC 9) = (0, 3, 3) ∧
    (neTripA 10, neTripB 10, neTripC 10) = (1, 1, 1) ∧
    (neTripA 11, neTripB 11, neTripC 11) = (1, 1, 2) ∧
    (neTripA 12, neTripB 12, neTripC 12) = (1, 1, 3) ∧
    (neTripA 13, neTripB 13, neTripC 13) = (1, 2, 2) ∧
    (neTripA 14, neTripB 14, neTripC 14) = (1, 2, 3) ∧
    (neTripA 15, neTripB 15, neTripC 15) = (1, 3, 3) ∧
    (neTripA 16, neTripB 16, neTripC 16) = (2, 2, 2) ∧
    (neTripA 17, neTripB 17, neTripC 17) = (2, 2, 3) ∧
    (neTripA 18, neTripB 18, neTripC 18) = (2, 3, 3) ∧
    (neTripA 19, neTripB 19, neTripC 19) = (3, 3, 3) := by decide

lemma sum_rawNe3Ord_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      (1 / 40 : ℚ) * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (nc : Ne3Cert) (hcert : checkNe3Cert nc = true) :
    ∑ v : Fin 7 → V, rawNe3Ord nc (graph7Of G v) ≤ 0 := by
  dsimp only [checkNe3Cert] at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨hkSub_b, hdiv_b⟩, hsym_all⟩, hgrid⟩
  have hkSub : 0 < nc.kSub := lt_of_blt hkSub_b
  have hdiv : nc.kSub ∣ 800000 := dvd_of_mod_beq_zero hdiv_b
  clear hkSub_b hdiv_b
  have hsym_p0 : ∀ m < 20, (nc.p0 m).eqb (nc.p0 (neSwN m)) = true := fun m hm => by
    have h := List.all_eq_true.mp hsym_all m (List.mem_range.mpr hm)
    simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hsym_pAB : ∀ m < 20, (nc.pAB m).eqb (nc.pAB (neSwN m)) = true := fun m hm => by
    have h := List.all_eq_true.mp hsym_all m (List.mem_range.mpr hm)
    simp only [Bool.and_eq_true] at h; exact h.1.1.2
  have hsym_pIW : ∀ m < 20, (nc.pIW m).eqb (nc.pIW (neSwN m)) = true := fun m hm => by
    have h := List.all_eq_true.mp hsym_all m (List.mem_range.mpr hm)
    simp only [Bool.and_eq_true] at h; exact h.1.2
  have hsym_pWW : ∀ m < 20, (nc.pWW m).eqb (nc.pWW (neSwN m)) = true := fun m hm => by
    have h := List.all_eq_true.mp hsym_all m (List.mem_range.mpr hm)
    simp only [Bool.and_eq_true] at h; exact h.2
  rw [← Fintype.sum_equiv (equivFin7EdNe V) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_nonpos fun pq _ => ?_
  let p := pq.1; let q := pq.2
  by_cases hpq : G.Adj p q
  · have h0 : ∀ v' : (V × V × V) × (V × V),
        rawNe3Ord nc (graph7Of G (equivFin7EdNe V (pq, v'))) = 0 := fun v' => by
      dsimp only [rawNe3Ord, rawNe3OrdPN]
      have he01 : (graph7Of G (equivFin7EdNe V (pq, v'))).e01 = true := by
        simp [graph7Of, equivFin7EdNe, p, q, hpq]
      rw [he01]; rfl
    simp [h0]
  · suffices hq : ((∑ u236 : V × V × V, ∑ u45 : V × V,
        rawNe3Ord nc (graph7Of G (equivFin7EdNe V (pq, u236, u45))) : ℤ) : ℚ) ≤ 0 by
      rw [Fintype.sum_prod_type]; exact_mod_cast hq
    push_cast
    set n : ℚ := (Fintype.card V : ℚ)
    have hn_pos : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
    let Ap : Finset V := Finset.univ.filter fun v => G.Adj p v ∧ ¬ G.Adj q v
    let Bp : Finset V := Finset.univ.filter fun v => G.Adj q v ∧ ¬ G.Adj p v
    let Ip : Finset V := Finset.univ.filter fun v => G.Adj p v ∧ G.Adj q v
    let Wp : Finset V := Finset.univ.filter fun v => ¬ G.Adj p v ∧ ¬ G.Adj q v
    let a : ℚ := (Ap.card : ℚ) / n
    let b : ℚ := (Bp.card : ℚ) / n
    let iv : ℚ := (Ip.card : ℚ) / n
    let w : ℚ := (Wp.card : ℚ) / n
    let eAB : ℚ := ((∑ x ∈ Ap, (Bp.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    let eAW : ℚ := ((∑ x ∈ Ap, (Wp.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    let eBW : ℚ := ((∑ x ∈ Bp, (Wp.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    let eIW : ℚ := ((∑ x ∈ Ip, (Wp.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    let eW : ℚ := ((∑ x ∈ Wp, (Wp.filter (G.Adj x)).card : ℕ) : ℚ) / (2 * n ^ 2)
    have heAB_nn : 0 ≤ eAB := div_nonneg (Nat.cast_nonneg _) (sq_nonneg n)
    have heAW_nn : 0 ≤ eAW := div_nonneg (Nat.cast_nonneg _) (sq_nonneg n)
    have heBW_nn : 0 ≤ eBW := div_nonneg (Nat.cast_nonneg _) (sq_nonneg n)
    have heIW_nn : 0 ≤ eIW := div_nonneg (Nat.cast_nonneg _) (sq_nonneg n)
    have heW_nn : 0 ≤ eW := div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg n))
    have hpart_beq : ∀ u : V,
        (Nat.beq (part01N (decide (G.Adj p u)) (decide (G.Adj q u))) 0 = decide (u ∈ Ap)) ∧
        (Nat.beq (part01N (decide (G.Adj p u)) (decide (G.Adj q u))) 1 = decide (u ∈ Bp)) ∧
        (Nat.beq (part01N (decide (G.Adj p u)) (decide (G.Adj q u))) 2 = decide (u ∈ Ip)) ∧
        (Nat.beq (part01N (decide (G.Adj p u)) (decide (G.Adj q u))) 3 = decide (u ∈ Wp)) := fun u => by
      dsimp only [Ap, Bp, Ip, Wp]
      by_cases hp_u : G.Adj p u <;> by_cases hq_u : G.Adj q u <;> {
        simp only [Finset.mem_filter, Finset.mem_univ, hp_u, hq_u,
          not_true_eq_false, not_false_eq_true, and_self, and_false, false_and,
          decide_true, decide_false]
        decide
      }
    have hsum_P_Q : ∀ (P Q : Finset V),
        (∑ u45 : V × V, if (G.Adj u45.1 u45.2 ∧ u45.1 ∈ P ∧ u45.2 ∈ Q) then (1 : ℚ) else 0) =
          ((∑ x ∈ P, (Q.filter (G.Adj x)).card : ℕ) : ℚ) := by
      intro P Q; rw [Fintype.sum_prod_type]; push_cast
      have h1 : ∀ x : V, (∑ y : V, if (G.Adj x y ∧ x ∈ P ∧ y ∈ Q) then (1 : ℚ) else 0) =
          if x ∈ P then ((Q.filter (G.Adj x)).card : ℚ) else 0 := fun x => by
        by_cases hx : x ∈ P
        · simp only [hx, true_and, ↓reduceIte]; rw [← Finset.sum_filter]
          have hfeq : Finset.univ.filter (fun y => G.Adj x y ∧ y ∈ Q) = Q.filter (G.Adj x) := by
            ext y; simp [and_comm]
          rw [hfeq]; simp
        · simp [hx]
      simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hif_mulNat : ∀ (c : Bool) (k : ℕ) (x : PN),
        ((if c then x.mulNat k else PN.zero).val : ℚ) = (k : ℚ) * (x.val : ℚ) * (if c then 1 else 0) := by
      intro c k x; cases c <;> simp [PN.mulNat_val, PN.zero_val]
    have hdec3 : ∀ (P1 P2 P3 : Prop) [Decidable P1] [Decidable P2] [Decidable P3] [Decidable (P1 ∧ P2 ∧ P3)],
        (if (decide P1 && decide P2 && decide P3) then (1 : ℚ) else 0) =
          (if (P1 ∧ P2 ∧ P3) then 1 else 0) := by
      intro P1 P2 P3 _ _ _ _
      by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;> simp [h1, h2, h3]
    let pOf : V → Nat := fun u => part01N (decide (G.Adj p u)) (decide (G.Adj q u))
    have h45_sum : ∀ u236 : V × V × V,
        (∑ u45 : V × V, (rawNe3Ord nc (graph7Of G (equivFin7EdNe V (pq, u236, u45))) : ℚ)) =
          n ^ 2 * (((List.range 20).map fun m =>
            (if neMonOrdBool m (pOf u236.1) (pOf u236.2.1) (pOf u236.2.2) then (1 : ℚ) else 0) *
              (((nc.p0 m).val : ℚ) - 40 * (((nc.pAB m).val : ℚ) * eAB + ((nc.pAW m).val : ℚ) * eAW +
                ((nc.pAW (neSwN m)).val : ℚ) * eBW + ((nc.pIW m).val : ℚ) * eIW + ((nc.pWW m).val : ℚ) * eW))).sum) := by
      intro u236
      have hptL : ∀ u45 : V × V,
          (rawNe3Ord nc (graph7Of G (equivFin7EdNe V (pq, u236, u45))) : ℚ) =
            ((List.range 20).map fun m =>
              (if neMonOrdBool m (pOf u236.1) (pOf u236.2.1) (pOf u236.2.2) then (1 : ℚ) else 0) *
              (((nc.p0 m).val : ℚ) -
                (40 * ((nc.pAB m).val : ℚ) * (if (G.Adj u45.1 u45.2 ∧ u45.1 ∈ Ap ∧ u45.2 ∈ Bp) then 1 else 0) +
                 40 * ((nc.pAW m).val : ℚ) * (if (G.Adj u45.1 u45.2 ∧ u45.1 ∈ Ap ∧ u45.2 ∈ Wp) then 1 else 0) +
                 40 * ((nc.pAW (neSwN m)).val : ℚ) * (if (G.Adj u45.1 u45.2 ∧ u45.1 ∈ Bp ∧ u45.2 ∈ Wp) then 1 else 0) +
                 40 * ((nc.pIW m).val : ℚ) * (if (G.Adj u45.1 u45.2 ∧ u45.1 ∈ Ip ∧ u45.2 ∈ Wp) then 1 else 0) +
                 20 * ((nc.pWW m).val : ℚ) * (if (G.Adj u45.1 u45.2 ∧ u45.1 ∈ Wp ∧ u45.2 ∈ Wp) then 1 else 0)))).sum := by
        intro u45
        dsimp only [rawNe3Ord, rawNe3OrdPN]
        have he01 : (graph7Of G (equivFin7EdNe V (pq, u236, u45))).e01 = false := by
          simp [graph7Of, equivFin7EdNe, p, q, hpq]
        rw [he01]; simp only [Bool.false_eq_true, ↓reduceIte, pnSumList_val, List.map_map]
        push_cast; rw [List.map_map]; congr 1
        refine List.map_congr_left fun m _ => ?_
        dsimp only [Function.comp]
        change ((if !neMonOrdBool m (pOf u236.1) (pOf u236.2.1) (pOf u236.2.2) then PN.zero else _).val : ℚ) = _
        by_cases hm : neMonOrdBool m (pOf u236.1) (pOf u236.2.1) (pOf u236.2.2)
        · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, PN.sub_val, PN.add_val,
            Int.cast_sub, Int.cast_add]
          rcases hpart_beq u45.1 with ⟨h4_0, h4_1, h4_2, h4_3⟩
          rcases hpart_beq u45.2 with ⟨_, h5_1, _, h5_3⟩
          change (((nc.p0 m).val : ℚ) -
            ((((if (decide (G.Adj u45.1 u45.2) && Nat.beq (pOf u45.1) 0 && Nat.beq (pOf u45.2) 1) then (nc.pAB m).mulNat 40 else PN.zero).val : ℚ) +
              ((if (decide (G.Adj u45.1 u45.2) && Nat.beq (pOf u45.1) 0 && Nat.beq (pOf u45.2) 3) then (nc.pAW m).mulNat 40 else PN.zero).val : ℚ)) +
             (((if (decide (G.Adj u45.1 u45.2) && Nat.beq (pOf u45.1) 1 && Nat.beq (pOf u45.2) 3) then (nc.pAW (neSwN m)).mulNat 40 else PN.zero).val : ℚ) +
              (((if (decide (G.Adj u45.1 u45.2) && Nat.beq (pOf u45.1) 2 && Nat.beq (pOf u45.2) 3) then (nc.pIW m).mulNat 40 else PN.zero).val : ℚ) +
               ((if (decide (G.Adj u45.1 u45.2) && Nat.beq (pOf u45.1) 3 && Nat.beq (pOf u45.2) 3) then (nc.pWW m).mulNat 20 else PN.zero).val : ℚ))))) = _
          dsimp only [pOf]; rw [h4_0, h4_1, h4_2, h4_3, h5_1, h5_3]
          rw [hif_mulNat, hif_mulNat, hif_mulNat, hif_mulNat, hif_mulNat, hdec3, hdec3, hdec3, hdec3, hdec3]
          ring
        · simp [hm, PN.zero_val]
      simp_rw [hptL]
      have hlist_sum : ∀ (l : List Nat),
          (∑ u45 : V × V, (l.map fun m =>
            (if neMonOrdBool m (pOf u236.1) (pOf u236.2.1) (pOf u236.2.2) then (1 : ℚ) else 0) *
            (((nc.p0 m).val : ℚ) -
              (40 * ((nc.pAB m).val : ℚ) * (if (G.Adj u45.1 u45.2 ∧ u45.1 ∈ Ap ∧ u45.2 ∈ Bp) then 1 else 0) +
               40 * ((nc.pAW m).val : ℚ) * (if (G.Adj u45.1 u45.2 ∧ u45.1 ∈ Ap ∧ u45.2 ∈ Wp) then 1 else 0) +
               40 * ((nc.pAW (neSwN m)).val : ℚ) * (if (G.Adj u45.1 u45.2 ∧ u45.1 ∈ Bp ∧ u45.2 ∈ Wp) then 1 else 0) +
               40 * ((nc.pIW m).val : ℚ) * (if (G.Adj u45.1 u45.2 ∧ u45.1 ∈ Ip ∧ u45.2 ∈ Wp) then 1 else 0) +
               20 * ((nc.pWW m).val : ℚ) * (if (G.Adj u45.1 u45.2 ∧ u45.1 ∈ Wp ∧ u45.2 ∈ Wp) then 1 else 0)))).sum) =
          n ^ 2 * ((l.map fun m =>
            (if neMonOrdBool m (pOf u236.1) (pOf u236.2.1) (pOf u236.2.2) then (1 : ℚ) else 0) *
              (((nc.p0 m).val : ℚ) - 40 * (((nc.pAB m).val : ℚ) * eAB + ((nc.pAW m).val : ℚ) * eAW +
                ((nc.pAW (neSwN m)).val : ℚ) * eBW + ((nc.pIW m).val : ℚ) * eIW + ((nc.pWW m).val : ℚ) * eW))).sum) := by
        intro l; induction l with
        | nil => simp
        | cons m ms ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, mul_add]
          congr 1
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp_rw [← Finset.mul_sum, hsum_P_Q Ap Bp, hsum_P_Q Ap Wp, hsum_P_Q Bp Wp, hsum_P_Q Ip Wp, hsum_P_Q Wp Wp]
          have h1pair : (∑ _u : V × V, ((nc.p0 m).val : ℚ)) = n ^ 2 * ((nc.p0 m).val : ℚ) := by
            rw [Fintype.sum_prod_type]; simp [n, sq]; ring
          have hdiv1 : ∀ X : ℚ, X / n ^ 2 * n ^ 2 = X :=
            fun X => div_mul_cancel₀ X (pow_ne_zero 2 (ne_of_gt hn_pos))
          have hdiv2 : ∀ X : ℚ, X / (2 * n ^ 2) * (2 * n ^ 2) = X :=
            fun X => div_mul_cancel₀ X (ne_of_gt (mul_pos (by norm_num) (sq_pos_of_pos hn_pos)))
          rw [h1pair]
          have hAB_c : ((∑ x ∈ Ap, (Bp.filter (G.Adj x)).card : ℕ) : ℚ) = eAB * n ^ 2 := (hdiv1 _).symm
          have hAW_c : ((∑ x ∈ Ap, (Wp.filter (G.Adj x)).card : ℕ) : ℚ) = eAW * n ^ 2 := (hdiv1 _).symm
          have hBW_c : ((∑ x ∈ Bp, (Wp.filter (G.Adj x)).card : ℕ) : ℚ) = eBW * n ^ 2 := (hdiv1 _).symm
          have hIW_c : ((∑ x ∈ Ip, (Wp.filter (G.Adj x)).card : ℕ) : ℚ) = eIW * n ^ 2 := (hdiv1 _).symm
          have hWW_c : ((∑ x ∈ Wp, (Wp.filter (G.Adj x)).card : ℕ) : ℚ) = eW * (2 * n ^ 2) := (hdiv2 _).symm
          rw [hAB_c, hAW_c, hBW_c, hIW_c, hWW_c]; ring
      exact hlist_sum (List.range 20)
    simp_rw [h45_sum, ← Finset.mul_sum]
    -- Sum `neMonOrdBool m` over `u236 : V × V × V`!
    have hsum_mem : ∀ S : Finset V, (∑ u : V, if u ∈ S then (1 : ℚ) else 0) = (S.card : ℚ) := fun S => by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
    let partMass : Nat → ℚ := fun k => match k with | 0 => a | 1 => b | 2 => iv | _ => w
    have hpart_sum : ∀ k < 4, (∑ u : V, if Nat.beq (pOf u) k then (1 : ℚ) else 0) = n * partMass k := by
      intro k hk
      have hdec_if : ∀ (S : Finset V) (u : V), (if decide (u ∈ S) = true then (1 : ℚ) else 0) = if u ∈ S then 1 else 0 :=
        fun S u => by by_cases h : u ∈ S <;> simp [h]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
      · simp_rw [show ∀ u, Nat.beq (pOf u) 0 = decide (u ∈ Ap) from fun u => (hpart_beq u).1, hdec_if Ap]
        rw [hsum_mem]; change (Ap.card : ℚ) = n * ((Ap.card : ℚ) / n); rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hn_pos)]
      · simp_rw [show ∀ u, Nat.beq (pOf u) 1 = decide (u ∈ Bp) from fun u => (hpart_beq u).2.1, hdec_if Bp]
        rw [hsum_mem]; change (Bp.card : ℚ) = n * ((Bp.card : ℚ) / n); rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hn_pos)]
      · simp_rw [show ∀ u, Nat.beq (pOf u) 2 = decide (u ∈ Ip) from fun u => (hpart_beq u).2.2.1, hdec_if Ip]
        rw [hsum_mem]; change (Ip.card : ℚ) = n * ((Ip.card : ℚ) / n); rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hn_pos)]
      · simp_rw [show ∀ u, Nat.beq (pOf u) 3 = decide (u ∈ Wp) from fun u => (hpart_beq u).2.2.2, hdec_if Wp]
        rw [hsum_mem]; change (Wp.card : ℚ) = n * ((Wp.card : ℚ) / n); rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hn_pos)]
    have htrip_sum : ∀ (ka kb kc : Nat), ka < 4 → kb < 4 → kc < 4 →
        (∑ u236 : V × V × V, if (Nat.beq (pOf u236.1) ka && Nat.beq (pOf u236.2.1) kb && Nat.beq (pOf u236.2.2) kc)
          then (1 : ℚ) else 0) = n ^ 3 * (partMass ka * partMass kb * partMass kc) := by
      intro ka kb kc hka hkb hkc
      have hb3 : ∀ x y z : Bool, (if (x && y && z) then (1 : ℚ) else 0) =
          (if x then 1 else 0) * (if y then 1 else 0) * (if z then 1 else 0) := by
        intro x y z; cases x <;> cases y <;> cases z <;> simp
      have hfactor : ∀ (f2 f3 f6 : V → ℚ),
          (∑ u236 : V × V × V, f2 u236.1 * f3 u236.2.1 * f6 u236.2.2) =
            (∑ x : V, f2 x) * (∑ y : V, f3 y) * (∑ z : V, f6 z) := by
        intro f2 f3 f6
        rw [Fintype.sum_prod_type]
        have h1 : ∀ x : V, (∑ yz : V × V, f2 x * f3 yz.1 * f6 yz.2) =
            f2 x * ((∑ y : V, f3 y) * (∑ z : V, f6 z)) := fun x => by
          rw [Fintype.sum_prod_type]
          simp_rw [mul_assoc, ← Finset.mul_sum]
          rw [← Finset.sum_mul]
        simp_rw [h1, ← Finset.sum_mul, mul_assoc]
      simp_rw [hb3]
      rw [hfactor (fun u => if Nat.beq (pOf u) ka = true then (1 : ℚ) else 0)
                  (fun u => if Nat.beq (pOf u) kb = true then (1 : ℚ) else 0)
                  (fun u => if Nat.beq (pOf u) kc = true then (1 : ℚ) else 0),
          hpart_sum ka hka, hpart_sum kb hkb, hpart_sum kc hkc]; ring
    have hu236_eval : (∑ u236 : V × V × V, ((List.range 20).map fun m =>
        (if neMonOrdBool m (pOf u236.1) (pOf u236.2.1) (pOf u236.2.2) then (1 : ℚ) else 0) *
          (((nc.p0 m).val : ℚ) - 40 * (((nc.pAB m).val : ℚ) * eAB + ((nc.pAW m).val : ℚ) * eAW +
            ((nc.pAW (neSwN m)).val : ℚ) * eBW + ((nc.pIW m).val : ℚ) * eIW + ((nc.pWW m).val : ℚ) * eW))).sum) =
        n ^ 3 * (evalNeHomQ (fun m => ((nc.p0 m).val : ℚ)) a b iv w -
          40 * (evalNeHomQ (fun m => ((nc.pAB m).val : ℚ)) a b iv w * eAB +
                evalNeHomQ (fun m => ((nc.pAW m).val : ℚ)) a b iv w * eAW +
                evalNeHomQ (fun m => ((nc.pAW m).val : ℚ)) b a iv w * eBW +
                evalNeHomQ (fun m => ((nc.pIW m).val : ℚ)) a b iv w * eIW +
                evalNeHomQ (fun m => ((nc.pWW m).val : ℚ)) a b iv w * eW)) := by
      have h20 : List.range 20 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] := rfl
      rw [h20]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finset.sum_add_distrib]
      simp_rw [← Finset.sum_mul]
      have ht_lt : ∀ m < 20, neTripA m < 4 ∧ neTripB m < 4 ∧ neTripC m < 4 := by decide
      have hm_ev : ∀ m < 20,
          (∑ u236 : V × V × V, if neMonOrdBool m (pOf u236.1) (pOf u236.2.1) (pOf u236.2.2) then (1 : ℚ) else 0) =
            n ^ 3 * (partMass (neTripA m) * partMass (neTripB m) * partMass (neTripC m)) := fun m hm =>
        htrip_sum _ _ _ (ht_lt m hm).1 (ht_lt m hm).2.1 (ht_lt m hm).2.2
      rw [hm_ev 0 (by omega), hm_ev 1 (by omega), hm_ev 2 (by omega), hm_ev 3 (by omega), hm_ev 4 (by omega),
          hm_ev 5 (by omega), hm_ev 6 (by omega), hm_ev 7 (by omega), hm_ev 8 (by omega), hm_ev 9 (by omega),
          hm_ev 10 (by omega), hm_ev 11 (by omega), hm_ev 12 (by omega), hm_ev 13 (by omega), hm_ev 14 (by omega),
          hm_ev 15 (by omega), hm_ev 16 (by omega), hm_ev 17 (by omega), hm_ev 18 (by omega), hm_ev 19 (by omega)]
      rcases neTrips_table with ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19⟩
      have hpm : ∀ (m a0 b0 c0 : Nat), (neTripA m, neTripB m, neTripC m) = (a0, b0, c0) →
          partMass (neTripA m) * partMass (neTripB m) * partMass (neTripC m) =
            partMass a0 * partMass b0 * partMass c0 := by
        intro m a0 b0 c0 h; rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; rfl
      rw [hpm 0 _ _ _ t0, hpm 1 _ _ _ t1, hpm 2 _ _ _ t2, hpm 3 _ _ _ t3, hpm 4 _ _ _ t4,
          hpm 5 _ _ _ t5, hpm 6 _ _ _ t6, hpm 7 _ _ _ t7, hpm 8 _ _ _ t8, hpm 9 _ _ _ t9,
          hpm 10 _ _ _ t10, hpm 11 _ _ _ t11, hpm 12 _ _ _ t12, hpm 13 _ _ _ t13, hpm 14 _ _ _ t14,
          hpm 15 _ _ _ t15, hpm 16 _ _ _ t16, hpm 17 _ _ _ t17, hpm 18 _ _ _ t18, hpm 19 _ _ _ t19]
      rw [← evalNeHomQ_neSw (fun m => ((nc.pAW m).val : ℚ)) a b iv w]
      simp only [partMass, evalNeHomQ]; ring
    rw [hu236_eval]
    -- Partition & degree bounds `(a, b, iv, w)` in `T_+`!
    have hw_eq : w = 1 - a - b - iv := by
      have hAB : Disjoint Ap Bp := by rw [Finset.disjoint_left]; intro z h1 h2; simp [Ap, Bp] at h1 h2; tauto
      have hAI : Disjoint Ap Ip := by rw [Finset.disjoint_left]; intro z h1 h2; simp [Ap, Ip] at h1 h2; tauto
      have hBI : Disjoint Bp Ip := by rw [Finset.disjoint_left]; intro z h1 h2; simp [Bp, Ip] at h1 h2; tauto
      have hAW : Disjoint Ap Wp := by rw [Finset.disjoint_left]; intro z h1 h2; simp [Ap, Wp] at h1 h2; tauto
      have hBW : Disjoint Bp Wp := by rw [Finset.disjoint_left]; intro z h1 h2; simp [Bp, Wp] at h1 h2; tauto
      have hIW : Disjoint Ip Wp := by rw [Finset.disjoint_left]; intro z h1 h2; simp [Ip, Wp] at h1 h2; tauto
      have hun : ((Ap ∪ Bp) ∪ Ip) ∪ Wp = Finset.univ := by
        ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Ap, Bp, Ip, Wp]
        by_cases hp_z : G.Adj p z <;> by_cases hq_z : G.Adj q z <;> tauto
      have hc : (Ap.card : ℚ) + (Bp.card : ℚ) + (Ip.card : ℚ) + (Wp.card : ℚ) = n := by
        have h1 : (((Ap ∪ Bp) ∪ Ip) ∪ Wp).card = Fintype.card V := by rw [hun, Finset.card_univ]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAW, hBW⟩, hIW⟩),
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAI, hBI⟩),
            Finset.card_union_of_disjoint hAB] at h1
        dsimp only [n]; exact_mod_cast h1
      dsimp only [a, b, iv, w]; field_simp [ne_of_gt hn_pos]; linarith
    have ha_0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)
    have hb_0 : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)
    have hi_0 : 0 ≤ iv := div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)
    have hai_D : a ≤ 181 / 500 - iv := by
      have hAI : Disjoint Ap Ip := by rw [Finset.disjoint_left]; intro z h1 h2; simp [Ap, Ip] at h1 h2; tauto
      have hun_p : Ap ∪ Ip = Finset.univ.filter (G.Adj p) := by
        ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Ap, Ip]
        by_cases hp_z : G.Adj p z <;> by_cases hq_z : G.Adj q z <;> tauto
      have hcard_p : (Ap.card : ℚ) + (Ip.card : ℚ) = ((Finset.univ.filter (G.Adj p)).card : ℚ) := by
        have := Finset.card_union_of_disjoint hAI; rw [hun_p] at this; exact_mod_cast this.symm
      have hcap : 500 * ((Finset.univ.filter (G.Adj p)).card : ℚ) ≤ 181 * n := by
        dsimp only [n]; exact_mod_cast deg_le_181_div_500_of_min_40 G hcf hn hmin p
      dsimp only [a, iv]; field_simp [ne_of_gt hn_pos]; linarith
    have hbi_D : b ≤ 181 / 500 - iv := by
      have hBI : Disjoint Bp Ip := by rw [Finset.disjoint_left]; intro z h1 h2; simp [Bp, Ip] at h1 h2; tauto
      have hun_q : Bp ∪ Ip = Finset.univ.filter (G.Adj q) := by
        ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Bp, Ip]
        by_cases hp_z : G.Adj p z <;> by_cases hq_z : G.Adj q z <;> tauto
      have hcard_q : (Bp.card : ℚ) + (Ip.card : ℚ) = ((Finset.univ.filter (G.Adj q)).card : ℚ) := by
        have := Finset.card_union_of_disjoint hBI; rw [hun_q] at this; exact_mod_cast this.symm
      have hcap : 500 * ((Finset.univ.filter (G.Adj q)).card : ℚ) ≤ 181 * n := by
        dsimp only [n]; exact_mod_cast deg_le_181_div_500_of_min_40 G hcf hn hmin q
      dsimp only [b, iv]; field_simp [ne_of_gt hn_pos]; linarith
    have hquad_pq : ∀ yA yB yI yW : ℚ,
        0 ≤ yA ∧ yA ≤ 1 → 0 ≤ yB ∧ yB ≤ 1 → 0 ≤ yI ∧ yI ≤ 1 → 0 ≤ yW ∧ yW ≤ 1 →
        yA * a + yB * b + yI * iv + yW * (1 - a - b - iv) = 1 / 2 →
        (1 / 40 : ℚ) ≤ yA * yB * eAB + yA * yW * eAW + yB * yW * eBW + yI * yW * eIW + yW ^ 2 * eW := by
      intro yA yB yI yW hyA hyB hyI hyW hsum
      rw [← hw_eq] at hsum
      exact nonedge_quad_of_fractional_half G hcf hn hmin p q hyA hyB hyI hyW hsum
    suffices hcore : evalNeHomQ (fun m => ((nc.p0 m).val : ℚ)) a b iv w -
        40 * (evalNeHomQ (fun m => ((nc.pAB m).val : ℚ)) a b iv w * eAB +
              evalNeHomQ (fun m => ((nc.pAW m).val : ℚ)) a b iv w * eAW +
              evalNeHomQ (fun m => ((nc.pAW m).val : ℚ)) b a iv w * eBW +
              evalNeHomQ (fun m => ((nc.pIW m).val : ℚ)) a b iv w * eIW +
              evalNeHomQ (fun m => ((nc.pWW m).val : ℚ)) a b iv w * eW) ≤ 0 by
      have hn5 : (0 : ℚ) ≤ n ^ 2 * n ^ 3 := mul_nonneg (sq_nonneg n) (pow_nonneg (le_of_lt hn_pos) 3)
      nlinarith
    rw [hw_eq]
    by_cases hord : b ≤ a
    · obtain ⟨x, y, z, f0, f1, f2, hx, hyx, hzy, hf0_0, hf0_1, hf1_0, hf1_1, hf2_0, hf2_1, hbd_yx, hbd_zy, hax, hby, hiz⟩ :=
        cover_tet_submesh (D := 181 / 500) (K := nc.kSub) (by norm_num) hkSub hb_0 hord hai_D hi_0
      obtain ⟨qi, l0, l1, l2, l3, hqi, hl0, hl1, hl2, hl3, hlsum,
          z_y, y_x, x_K, z1_y1, y1_x1, x1_K, z2_y2, y2_x2, x2_K, z3_y3, y3_x3, x3_K, lx, ly, lz⟩ :=
        kf_sort_bary hx hyx hzy hf0_0 hf0_1 hf1_0 hf1_1 hf2_0 hf2_1 hbd_yx hbd_zy
      have hcell := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hgrid
        x (List.mem_range.mpr hx)) y (List.mem_range.mpr (Nat.lt_succ_of_le hyx)))
        z (List.mem_range.mpr (Nat.lt_succ_of_le hzy))) qi (List.mem_range.mpr hqi)
      refine checkNe3TetCell_point_bound nc hkSub hdiv x y z qi hcell hl0 hl1 hl2 hl3 hlsum
        heAB_nn heAW_nn heBW_nn heIW_nn heW_nn hquad_pq
        ⟨z_y, y_x, x_K⟩ ⟨z1_y1, y1_x1, x1_K⟩ ⟨z2_y2, y2_x2, x2_K⟩ ⟨z3_y3, y3_x3, x3_K⟩ ?_ ?_ ?_
      · dsimp only at hax hiz ⊢; rw [lx, lz]
        have hkQ : (nc.kSub : ℚ) ≠ 0 := by exact_mod_cast (by omega : nc.kSub ≠ 0)
        push_cast; field_simp [hkQ] at hax hiz; linarith
      · dsimp only at hby hiz ⊢; rw [ly, lz]
        have hkQ : (nc.kSub : ℚ) ≠ 0 := by exact_mod_cast (by omega : nc.kSub ≠ 0)
        push_cast; field_simp [hkQ] at hby hiz; linarith
      · dsimp only at hiz ⊢; rw [lz]
        have hkQ : (nc.kSub : ℚ) ≠ 0 := by exact_mod_cast (by omega : nc.kSub ≠ 0)
        push_cast; field_simp [hkQ] at hiz; linarith
    · have hord' : a ≤ b := le_of_not_ge hord
      obtain ⟨x, y, z, f0, f1, f2, hx, hyx, hzy, hf0_0, hf0_1, hf1_0, hf1_1, hf2_0, hf2_1, hbd_yx, hbd_zy, hbx, hay, hiz⟩ :=
        cover_tet_submesh (D := 181 / 500) (K := nc.kSub) (by norm_num) hkSub ha_0 hord' hbi_D hi_0
      obtain ⟨qi, l0, l1, l2, l3, hqi, hl0, hl1, hl2, hl3, hlsum,
          z_y, y_x, x_K, z1_y1, y1_x1, x1_K, z2_y2, y2_x2, x2_K, z3_y3, y3_x3, x3_K, lx, ly, lz⟩ :=
        kf_sort_bary hx hyx hzy hf0_0 hf0_1 hf1_0 hf1_1 hf2_0 hf2_1 hbd_yx hbd_zy
      have hcell := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hgrid
        x (List.mem_range.mpr hx)) y (List.mem_range.mpr (Nat.lt_succ_of_le hyx)))
        z (List.mem_range.mpr (Nat.lt_succ_of_le hzy))) qi (List.mem_range.mpr hqi)
      have hquad_qp : ∀ yA yB yI yW : ℚ,
          0 ≤ yA ∧ yA ≤ 1 → 0 ≤ yB ∧ yB ≤ 1 → 0 ≤ yI ∧ yI ≤ 1 → 0 ≤ yW ∧ yW ≤ 1 →
          yA * b + yB * a + yI * iv + yW * (1 - b - a - iv) = 1 / 2 →
          (1 / 40 : ℚ) ≤ yA * yB * eAB + yA * yW * eBW + yB * yW * eAW + yI * yW * eIW + yW ^ 2 * eW := by
        intro yA yB yI yW hyA hyB hyI hyW hsum
        have := hquad_pq yB yA yI yW hyB hyA hyI hyW (by linarith)
        linarith
      have hkQ : (nc.kSub : ℚ) ≠ 0 := by exact_mod_cast (by omega : nc.kSub ≠ 0)
      have hsw := checkNe3TetCell_point_bound nc hkSub hdiv x y z qi hcell hl0 hl1 hl2 hl3 hlsum
        heAB_nn heBW_nn heAW_nn heIW_nn heW_nn hquad_qp
        ⟨z_y, y_x, x_K⟩ ⟨z1_y1, y1_x1, x1_K⟩ ⟨z2_y2, y2_x2, x2_K⟩ ⟨z3_y3, y3_x3, x3_K⟩
        (by dsimp only at hbx hiz ⊢; rw [lx, lz]; push_cast; field_simp [hkQ] at hbx hiz; linarith)
        (by dsimp only at hay hiz ⊢; rw [ly, lz]; push_cast; field_simp [hkQ] at hay hiz; linarith)
        (by dsimp only at hiz ⊢; rw [lz]; push_cast; field_simp [hkQ] at hiz; linarith)
      dsimp only at hsw
      have hw_sw : 1 - b - a - iv = 1 - a - b - iv := by ring
      rw [hw_sw, evalNeHomQ_sym_of_check hsym_p0, evalNeHomQ_sym_of_check hsym_pAB,
          evalNeHomQ_sym_of_check hsym_pIW, evalNeHomQ_sym_of_check hsym_pWW] at hsw
      linarith

end

end Erdos128Flag7
