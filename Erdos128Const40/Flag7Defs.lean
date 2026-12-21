module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Fin
public import Erdos128Const40.Erdos128Base
public import Erdos128Const40.Flag7DefsInit

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

namespace Erdos128Flag7

noncomputable section

lemma lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.blt_eq.mp h

lemma le_of_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.ble_eq.mp h

lemma gt_of_ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  by_contra hle
  have h1 : Nat.ble a b = true := Nat.ble_eq.mpr (Nat.not_lt.mp hle)
  rw [h] at h1; cases h1

lemma nat_beq_eq_false_iff {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

lemma beqB_eq_true {a b : Bool} (h : beqB a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

lemma Graph7.ext {a b : Graph7}
    (h01 : a.e01 = b.e01) (h02 : a.e02 = b.e02) (h03 : a.e03 = b.e03)
    (h04 : a.e04 = b.e04) (h05 : a.e05 = b.e05) (h06 : a.e06 = b.e06)
    (h12 : a.e12 = b.e12) (h13 : a.e13 = b.e13) (h14 : a.e14 = b.e14)
    (h15 : a.e15 = b.e15) (h16 : a.e16 = b.e16)
    (h23 : a.e23 = b.e23) (h24 : a.e24 = b.e24) (h25 : a.e25 = b.e25) (h26 : a.e26 = b.e26)
    (h34 : a.e34 = b.e34) (h35 : a.e35 = b.e35) (h36 : a.e36 = b.e36)
    (h45 : a.e45 = b.e45) (h46 : a.e46 = b.e46) (h56 : a.e56 = b.e56) : a = b := by
  cases a; cases b
  cases h01; cases h02; cases h03; cases h04; cases h05; cases h06
  cases h12; cases h13; cases h14; cases h15; cases h16
  cases h23; cases h24; cases h25; cases h26
  cases h34; cases h35; cases h36; cases h45; cases h46; cases h56; rfl

lemma Graph7.eq_of_eqb {a b : Graph7} (h : a.eqb b = true) : a = b := by
  rcases a with ⟨a01,a02,a03,a04,a05,a06,a12,a13,a14,a15,a16,a23,a24,a25,a26,a34,a35,a36,a45,a46,a56⟩
  rcases b with ⟨b01,b02,b03,b04,b05,b06,b12,b13,b14,b15,b16,b23,b24,b25,b26,b34,b35,b36,b45,b46,b56⟩
  simp only [Graph7.eqb, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01,h02⟩,h03⟩,h04⟩,h05⟩,h06⟩,h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,
    h23⟩,h24⟩,h25⟩,h26⟩,h34⟩,h35⟩,h36⟩,h45⟩,h46⟩,h56⟩
  exact Graph7.ext (beqB_eq_true h01) (beqB_eq_true h02) (beqB_eq_true h03)
    (beqB_eq_true h04) (beqB_eq_true h05) (beqB_eq_true h06)
    (beqB_eq_true h12) (beqB_eq_true h13) (beqB_eq_true h14) (beqB_eq_true h15) (beqB_eq_true h16)
    (beqB_eq_true h23) (beqB_eq_true h24) (beqB_eq_true h25) (beqB_eq_true h26)
    (beqB_eq_true h34) (beqB_eq_true h35) (beqB_eq_true h36)
    (beqB_eq_true h45) (beqB_eq_true h46) (beqB_eq_true h56)

lemma Root5.ext {a b : Root5}
    (h01 : a.r01 = b.r01) (h02 : a.r02 = b.r02) (h03 : a.r03 = b.r03) (h04 : a.r04 = b.r04)
    (h12 : a.r12 = b.r12) (h13 : a.r13 = b.r13) (h14 : a.r14 = b.r14)
    (h23 : a.r23 = b.r23) (h24 : a.r24 = b.r24) (h34 : a.r34 = b.r34) : a = b := by
  cases a; cases b
  cases h01; cases h02; cases h03; cases h04; cases h12; cases h13; cases h14; cases h23; cases h24; cases h34; rfl

lemma Root5.eqb_eq_true_iff (a b : Root5) : a.eqb b = true ↔ a = b := by
  rcases a with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩; rcases b with ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10⟩
  simp only [Root5.eqb, Bool.and_eq_true, Root5.mk.injEq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩
    exact ⟨beqB_eq_true h1, beqB_eq_true h2, beqB_eq_true h3, beqB_eq_true h4, beqB_eq_true h5,
           beqB_eq_true h6, beqB_eq_true h7, beqB_eq_true h8, beqB_eq_true h9, beqB_eq_true h10⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have hb : ∀ x : Bool, beqB x x = true := fun x => by cases x <;> rfl
    simp [hb]

lemma Root3.ext {a b : Root3} (h1 : a.r01 = b.r01) (h2 : a.r02 = b.r02) (h3 : a.r12 = b.r12) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; rfl

lemma Root3.eqb_eq_true_iff (a b : Root3) : a.eqb b = true ↔ a = b := by
  rcases a with ⟨a1,a2,a3⟩; rcases b with ⟨b1,b2,b3⟩
  simp only [Root3.eqb, Bool.and_eq_true, Root3.mk.injEq]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩; exact ⟨beqB_eq_true h1, beqB_eq_true h2, beqB_eq_true h3⟩
  · rintro ⟨rfl,rfl,rfl⟩
    have hb : ∀ x : Bool, beqB x x = true := fun x => by cases x <;> rfl
    simp [hb]

def adj7 (g : Graph7) (i j : Fin 7) : Bool := adj7N g i.1 j.1

lemma adj7_symm (g : Graph7) (i j : Fin 7) : adj7 g i j = adj7 g j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma adj7_irrefl (g : Graph7) (i : Fin 7) : adj7 g i i = false := by
  fin_cases i <;> rfl

def permGraph7 (σ : Equiv.Perm (Fin 7)) (g : Graph7) : Graph7 :=
  ⟨adj7 g (σ 0) (σ 1), adj7 g (σ 0) (σ 2), adj7 g (σ 0) (σ 3),
   adj7 g (σ 0) (σ 4), adj7 g (σ 0) (σ 5), adj7 g (σ 0) (σ 6),
   adj7 g (σ 1) (σ 2), adj7 g (σ 1) (σ 3), adj7 g (σ 1) (σ 4),
   adj7 g (σ 1) (σ 5), adj7 g (σ 1) (σ 6),
   adj7 g (σ 2) (σ 3), adj7 g (σ 2) (σ 4), adj7 g (σ 2) (σ 5), adj7 g (σ 2) (σ 6),
   adj7 g (σ 3) (σ 4), adj7 g (σ 3) (σ 5), adj7 g (σ 3) (σ 6),
   adj7 g (σ 4) (σ 5), adj7 g (σ 4) (σ 6),
   adj7 g (σ 5) (σ 6)⟩

lemma adj7_permGraph7 (σ : Equiv.Perm (Fin 7)) (g : Graph7) (i j : Fin 7) :
    adj7 (permGraph7 σ g) i j = adj7 g (σ i) (σ j) := by
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact adj7_symm g _ _ | exact (adj7_irrefl g _).symm

lemma permGraph7_mul (σ τ : Equiv.Perm (Fin 7)) (g : Graph7) :
    permGraph7 σ (permGraph7 τ g) = permGraph7 (τ * σ) g := by
  apply Graph7.ext <;> exact adj7_permGraph7 τ g _ _

lemma permGraph7_one (g : Graph7) : permGraph7 1 g = g := by
  rcases g with ⟨e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56⟩; rfl

lemma Perm7.apply_lt (p : Perm7) (hp : p.isBij = true) (i : Fin 7) : p.apply i.1 < 7 := by
  rcases p with ⟨p0, p1, p2, p3, p4, p5, p6⟩
  simp only [Perm7.isBij, Bool.and_eq_true, Nat.blt_eq] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  fin_cases i <;> assumption

lemma Perm7.apply_inj (p : Perm7) (hp : p.isBij = true) {i j : Fin 7}
    (h : p.apply i.1 = p.apply j.1) : i = j := by
  rcases p with ⟨p0, p1, p2, p3, p4, p5, p6⟩
  simp only [Perm7.isBij, Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_false_iff] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    h01⟩, h02⟩, h03⟩, h04⟩, h05⟩, h06⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩,
    h23⟩, h24⟩, h25⟩, h26⟩, h34⟩, h35⟩, h36⟩, h45⟩, h46⟩, h56⟩
  fin_cases i <;> fin_cases j <;> dsimp only [Perm7.apply] at h <;>
    first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›

def Perm7.toEquiv (p : Perm7) (hp : p.isBij = true) : Equiv.Perm (Fin 7) :=
  Equiv.ofBijective (fun i : Fin 7 => ⟨p.apply i.1, p.apply_lt hp i⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h => p.apply_inj hp (congrArg Fin.val h))

lemma Perm7.toEquiv_apply (p : Perm7) (hp : p.isBij = true) (i : Fin 7) :
    (p.toEquiv hp i).1 = p.apply i.1 := rfl

def Perm7.ofEquiv (σ : Equiv.Perm (Fin 7)) : Perm7 :=
  ⟨(σ 0).1, (σ 1).1, (σ 2).1, (σ 3).1, (σ 4).1, (σ 5).1, (σ 6).1⟩

lemma Perm7.ofEquiv_toEquiv (p : Perm7) (hp : p.isBij = true) :
    Perm7.ofEquiv (p.toEquiv hp) = p := by cases p; rfl

lemma Perm7.ofEquiv_mul (σ τ : Equiv.Perm (Fin 7)) :
    Perm7.ofEquiv (σ * τ) = (Perm7.ofEquiv σ).comp (Perm7.ofEquiv τ) := by
  have h : ∀ k : Fin 7, (Perm7.ofEquiv σ).apply k.1 = (σ k).1 := fun k => by
    fin_cases k <;> rfl
  change Perm7.ofEquiv (σ * τ) =
    ⟨(Perm7.ofEquiv σ).apply (τ 0).1, (Perm7.ofEquiv σ).apply (τ 1).1,
     (Perm7.ofEquiv σ).apply (τ 2).1, (Perm7.ofEquiv σ).apply (τ 3).1,
     (Perm7.ofEquiv σ).apply (τ 4).1, (Perm7.ofEquiv σ).apply (τ 5).1,
     (Perm7.ofEquiv σ).apply (τ 6).1⟩
  rw [h (τ 0), h (τ 1), h (τ 2), h (τ 3), h (τ 4), h (τ 5), h (τ 6)]
  rfl

lemma permGraph7_toEquiv (p : Perm7) (hp : p.isBij = true) (g : Graph7) :
    permGraph7 (p.toEquiv hp) g = permGraph7P p g := by
  simp only [permGraph7, permGraph7P, adj7, Perm7.toEquiv_apply]; rfl

lemma Perm5.apply_lt (q : Perm5) (hq : q.isBij = true) (i : Fin 5) : q.apply i.1 < 5 := by
  rcases q with ⟨q0, q1, q2, q3, q4⟩
  simp only [Perm5.isBij, Bool.and_eq_true, Nat.blt_eq] at hq
  rcases hq with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  fin_cases i <;> assumption

lemma Perm5.apply_inj (q : Perm5) (hq : q.isBij = true) {i j : Fin 5}
    (h : q.apply i.1 = q.apply j.1) : i = j := by
  rcases q with ⟨q0, q1, q2, q3, q4⟩
  simp only [Perm5.isBij, Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_false_iff] at hq
  rcases hq with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, h01⟩, h02⟩, h03⟩, h04⟩, h12⟩, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩
  fin_cases i <;> fin_cases j <;> dsimp only [Perm5.apply] at h <;>
    first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›

def Perm5.toEquiv (q : Perm5) (hq : q.isBij = true) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective (fun i : Fin 5 => ⟨q.apply i.1, q.apply_lt hq i⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h => q.apply_inj hq (congrArg Fin.val h))

lemma Perm5.toEquiv_apply (q : Perm5) (hq : q.isBij = true) (i : Fin 5) :
    (q.toEquiv hq i).1 = q.apply i.1 := rfl

def Perm5.ofEquiv (q : Equiv.Perm (Fin 5)) : Perm5 :=
  ⟨(q 0).1, (q 1).1, (q 2).1, (q 3).1, (q 4).1⟩

lemma Perm5.ofEquiv_toEquiv (q : Perm5) (hq : q.isBij = true) :
    Perm5.ofEquiv (q.toEquiv hq) = q := by cases q; rfl

lemma Perm3.apply_lt (q : Perm3) (hq : q.isBij = true) (i : Fin 3) : q.apply i.1 < 3 := by
  rcases q with ⟨q0, q1, q2⟩
  simp only [Perm3.isBij, Bool.and_eq_true, Nat.blt_eq] at hq
  rcases hq with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, _⟩, _⟩, _⟩
  fin_cases i <;> assumption

lemma Perm3.apply_inj (q : Perm3) (hq : q.isBij = true) {i j : Fin 3}
    (h : q.apply i.1 = q.apply j.1) : i = j := by
  rcases q with ⟨q0, q1, q2⟩
  simp only [Perm3.isBij, Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_false_iff] at hq
  rcases hq with ⟨⟨⟨⟨⟨_, _⟩, _⟩, h01⟩, h02⟩, h12⟩
  fin_cases i <;> fin_cases j <;> dsimp only [Perm3.apply] at h <;>
    first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›

def Perm3.toEquiv (q : Perm3) (hq : q.isBij = true) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun i : Fin 3 => ⟨q.apply i.1, q.apply_lt hq i⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h => q.apply_inj hq (congrArg Fin.val h))

lemma Perm3.toEquiv_apply (q : Perm3) (hq : q.isBij = true) (i : Fin 3) :
    (q.toEquiv hq i).1 = q.apply i.1 := rfl

def Perm3.ofEquiv (q : Equiv.Perm (Fin 3)) : Perm3 :=
  ⟨(q 0).1, (q 1).1, (q 2).1⟩

lemma Perm3.ofEquiv_toEquiv (q : Perm3) (hq : q.isBij = true) :
    Perm3.ofEquiv (q.toEquiv hq) = q := by cases q; rfl

lemma fin7_lt3_mem (i j k : Fin 7) (hij : i < j) (hjk : j < k) :
    (i, j, k) ∈ ([(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),
      (0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),
      (1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),
      (2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)] : List (Fin 7 × Fin 7 × Fin 7)) := by
  revert i j k hij hjk; decide

lemma isTF7_of_lt (g : Graph7) (h : isTF7 g = true) {i j k : Fin 7}
    (hij : i < j) (hjk : j < k) (h1 : adj7 g i j = true) (h2 : adj7 g i k = true) (h3 : adj7 g j k = true) : False := by
  rcases g with ⟨e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56⟩
  simp only [isTF7, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h012,h013⟩,h014⟩,h015⟩,h016⟩,
    h023⟩,h024⟩,h025⟩,h026⟩,h034⟩,h035⟩,h036⟩,h045⟩,h046⟩,h056⟩,
    h123⟩,h124⟩,h125⟩,h126⟩,h134⟩,h135⟩,h136⟩,h145⟩,h146⟩,h156⟩,
    h234⟩,h235⟩,h236⟩,h245⟩,h246⟩,h256⟩,h345⟩,h346⟩,h356⟩,h456⟩
  have htri : ∀ a b c : Bool, a = true → b = true → c = true → (a && b && c) = false → False := by
    intro a b c ha hb hc hf; rw [ha, hb, hc] at hf; cases hf
  have hmem := fin7_lt3_mem i j k hij hjk
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals exact htri _ _ _ h1 h2 h3 ‹_›

lemma isTF7_iff (g : Graph7) :
    isTF7 g = true ↔ ∀ i j k : Fin 7, ¬ (adj7 g i j = true ∧ adj7 g i k = true ∧ adj7 g j k = true) := by
  constructor
  · intro h i j k ⟨h1, h2, h3⟩
    have hij : i ≠ j := fun heq => by subst heq; rw [adj7_irrefl] at h1; cases h1
    have hik : i ≠ k := fun heq => by subst heq; rw [adj7_irrefl] at h2; cases h2
    have hjk : j ≠ k := fun heq => by subst heq; rw [adj7_irrefl] at h3; cases h3
    rcases lt_or_gt_of_ne hij with hij' | hji'
    · rcases lt_or_gt_of_ne hjk with hjk' | hkj'
      · exact isTF7_of_lt g h hij' hjk' h1 h2 h3
      · rcases lt_or_gt_of_ne hik with hik' | hki'
        · exact isTF7_of_lt g h hik' hkj' h2 h1 (by rwa [adj7_symm])
        · exact isTF7_of_lt g h hki' hij' (by rwa [adj7_symm]) (by rwa [adj7_symm]) h1
    · rcases lt_or_gt_of_ne hik with hik' | hki'
      · exact isTF7_of_lt g h hji' hik' (by rwa [adj7_symm]) h3 h2
      · rcases lt_or_gt_of_ne hjk with hjk' | hkj'
        · exact isTF7_of_lt g h hjk' hki' h3 (by rwa [adj7_symm]) (by rwa [adj7_symm])
        · exact isTF7_of_lt g h hkj' hji' (by rwa [adj7_symm]) (by rwa [adj7_symm]) (by rwa [adj7_symm])
  · intro hall
    rcases g with ⟨e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56⟩
    have htri : ∀ a b c : Fin 7, (!(adj7 ⟨e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56⟩ a b &&
        adj7 ⟨e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56⟩ a c &&
        adj7 ⟨e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56⟩ b c)) = true := by
      intro a b c
      cases h1 : adj7 ⟨e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56⟩ a b <;>
      cases h2 : adj7 ⟨e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56⟩ a c <;>
      cases h3 : adj7 ⟨e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56⟩ b c
      all_goals first | rfl | exact absurd ⟨h1, h2, h3⟩ (hall a b c)
    simp only [isTF7, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨htri 0 1 2, htri 0 1 3⟩, htri 0 1 4⟩, htri 0 1 5⟩, htri 0 1 6⟩,
      htri 0 2 3⟩, htri 0 2 4⟩, htri 0 2 5⟩, htri 0 2 6⟩, htri 0 3 4⟩, htri 0 3 5⟩, htri 0 3 6⟩,
      htri 0 4 5⟩, htri 0 4 6⟩, htri 0 5 6⟩, htri 1 2 3⟩, htri 1 2 4⟩, htri 1 2 5⟩, htri 1 2 6⟩,
      htri 1 3 4⟩, htri 1 3 5⟩, htri 1 3 6⟩, htri 1 4 5⟩, htri 1 4 6⟩, htri 1 5 6⟩,
      htri 2 3 4⟩, htri 2 3 5⟩, htri 2 3 6⟩, htri 2 4 5⟩, htri 2 4 6⟩, htri 2 5 6⟩,
      htri 3 4 5⟩, htri 3 4 6⟩, htri 3 5 6⟩, htri 4 5 6⟩

lemma isTF7_permGraph7 (σ : Equiv.Perm (Fin 7)) (g : Graph7) (h : isTF7 g = true) :
    isTF7 (permGraph7 σ g) = true := by
  rw [isTF7_iff] at h ⊢
  intro i j k ⟨h1, h2, h3⟩
  rw [adj7_permGraph7] at h1 h2 h3
  exact h (σ i) (σ j) (σ k) ⟨h1, h2, h3⟩

def deg7 (g : Graph7) (i : Fin 7) : Nat :=
  ∑ j : Fin 7, if adj7 g i j then 1 else 0

lemma deg7_permGraph7 (σ : Equiv.Perm (Fin 7)) (g : Graph7) (i : Fin 7) :
    deg7 (permGraph7 σ g) i = deg7 g (σ i) := by
  dsimp only [deg7]; simp_rw [adj7_permGraph7]
  exact Fintype.sum_equiv σ _ _ fun _ => rfl

lemma fin7_vals : (0 : Fin 7).1 = 0 ∧ (1 : Fin 7).1 = 1 ∧ (2 : Fin 7).1 = 2 ∧
    (3 : Fin 7).1 = 3 ∧ (4 : Fin 7).1 = 4 ∧ (5 : Fin 7).1 = 5 ∧ (6 : Fin 7).1 = 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma sum_fin7_eq {M : Type*} [AddCommMonoid M] (f : Fin 7 → M) :
    ∑ i : Fin 7, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [Fin.sum_univ_def]
  have hfr : (List.finRange 7) = [0, 1, 2, 3, 4, 5, 6] := by decide
  rw [hfr]; simp [add_assoc]

lemma deg7_0 (g : Graph7) : deg7 g 0 = (if g.e01 then 1 else 0) + (if g.e02 then 1 else 0) +
    (if g.e03 then 1 else 0) + (if g.e04 then 1 else 0) + (if g.e05 then 1 else 0) + (if g.e06 then 1 else 0) := by
  dsimp only [deg7]; rw [sum_fin7_eq]; simp [adj7, adj7N, add_assoc]

lemma deg7_1 (g : Graph7) : deg7 g 1 = (if g.e01 then 1 else 0) + (if g.e12 then 1 else 0) +
    (if g.e13 then 1 else 0) + (if g.e14 then 1 else 0) + (if g.e15 then 1 else 0) + (if g.e16 then 1 else 0) := by
  dsimp only [deg7]; rw [sum_fin7_eq]; simp [adj7, adj7N, add_assoc]

lemma deg7_2 (g : Graph7) : deg7 g 2 = (if g.e02 then 1 else 0) + (if g.e12 then 1 else 0) +
    (if g.e23 then 1 else 0) + (if g.e24 then 1 else 0) + (if g.e25 then 1 else 0) + (if g.e26 then 1 else 0) := by
  dsimp only [deg7]; rw [sum_fin7_eq]; simp [adj7, adj7N, add_assoc]

def canonG7 (i : Fin 107) : Graph7 := canonG7P i.1

lemma checkZip7_sound (mkG : Nat → Graph7) :
    ∀ (start : Nat) (l : List (Perm7 × Nat)),
      checkZip7 mkG start l = true →
      ∀ (i : Nat), start ≤ i → i < start + l.length → isTF7 (mkG i) = true →
      ∃ σ : Equiv.Perm (Fin 7), ∃ idx : Fin 107, permGraph7 σ (mkG i) = canonG7 idx := by
  intro start l
  induction l generalizing start with
  | nil => intro _ i h1 h2 _; simp at h2; omega
  | cons hd rest ih =>
    rcases hd with ⟨p, idx⟩
    intro hok i h1 h2 htf
    simp only [checkZip7, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
    by_cases hi : i = start
    · subst hi
      rcases hok.1 with hf | ⟨⟨hbij, hlt⟩, heq⟩
      · rw [htf] at hf; cases hf
      · exact ⟨p.toEquiv hbij, ⟨idx, lt_of_blt hlt⟩,
          by rw [permGraph7_toEquiv, Graph7.eq_of_eqb heq]; rfl⟩
    · exact ih (start + 1) hok.2 i (by omega) (by simp only [List.length_cons] at h2; omega) htf

def pack8N (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) +
  (if b4 then 16 else 0) + (if b5 then 32 else 0) + (if b6 then 64 else 0) + (if b7 then 128 else 0)

def pack9N (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Nat :=
  pack8N b0 b1 b2 b3 b4 b5 b6 b7 + (if b8 then 256 else 0)

lemma pack6N_lt (b0 b1 b2 b3 b4 b5 : Bool) : pack6N b0 b1 b2 b3 b4 b5 < 64 := by
  revert b0 b1 b2 b3 b4 b5; decide

lemma mask5N_lt (b0 b1 b2 b3 b4 : Bool) : mask5N b0 b1 b2 b3 b4 < 32 := by
  revert b0 b1 b2 b3 b4; decide

lemma mask3N_lt (b0 b1 b2 : Bool) : mask3N b0 b1 b2 < 8 := by
  revert b0 b1 b2; decide

lemma pack10N_lt (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : pack10N b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 < 1024 := by
  revert b0 b1 b2 b3 b4 b5 b6 b7 b8 b9; decide

lemma pack8N_lt (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : pack8N b0 b1 b2 b3 b4 b5 b6 b7 < 256 := by
  revert b0 b1 b2 b3 b4 b5 b6 b7; decide

lemma pack9N_lt (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : pack9N b0 b1 b2 b3 b4 b5 b6 b7 b8 < 512 := by
  cases b8
  · have h := pack8N_lt b0 b1 b2 b3 b4 b5 b6 b7; dsimp only [pack9N]; simp; omega
  · have h := pack8N_lt b0 b1 b2 b3 b4 b5 b6 b7; dsimp only [pack9N]; simp; omega

lemma bit_pack6N (b0 b1 b2 b3 b4 b5 : Bool) :
    bit (pack6N b0 b1 b2 b3 b4 b5) 0 = b0 ∧ bit (pack6N b0 b1 b2 b3 b4 b5) 1 = b1 ∧
    bit (pack6N b0 b1 b2 b3 b4 b5) 2 = b2 ∧ bit (pack6N b0 b1 b2 b3 b4 b5) 3 = b3 ∧
    bit (pack6N b0 b1 b2 b3 b4 b5) 4 = b4 ∧ bit (pack6N b0 b1 b2 b3 b4 b5) 5 = b5 := by
  revert b0 b1 b2 b3 b4 b5; decide

lemma bit_mask5N (b0 b1 b2 b3 b4 : Bool) :
    bit (mask5N b0 b1 b2 b3 b4) 0 = b0 ∧ bit (mask5N b0 b1 b2 b3 b4) 1 = b1 ∧
    bit (mask5N b0 b1 b2 b3 b4) 2 = b2 ∧ bit (mask5N b0 b1 b2 b3 b4) 3 = b3 ∧
    bit (mask5N b0 b1 b2 b3 b4) 4 = b4 := by
  revert b0 b1 b2 b3 b4; decide

lemma bit_mask3N (b0 b1 b2 : Bool) :
    bit (mask3N b0 b1 b2) 0 = b0 ∧ bit (mask3N b0 b1 b2) 1 = b1 ∧ bit (mask3N b0 b1 b2) 2 = b2 := by
  revert b0 b1 b2; decide

lemma bit_pack8N (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    bit (pack8N b0 b1 b2 b3 b4 b5 b6 b7) 0 = b0 ∧ bit (pack8N b0 b1 b2 b3 b4 b5 b6 b7) 1 = b1 ∧
    bit (pack8N b0 b1 b2 b3 b4 b5 b6 b7) 2 = b2 ∧ bit (pack8N b0 b1 b2 b3 b4 b5 b6 b7) 3 = b3 ∧
    bit (pack8N b0 b1 b2 b3 b4 b5 b6 b7) 4 = b4 ∧ bit (pack8N b0 b1 b2 b3 b4 b5 b6 b7) 5 = b5 ∧
    bit (pack8N b0 b1 b2 b3 b4 b5 b6 b7) 6 = b6 ∧ bit (pack8N b0 b1 b2 b3 b4 b5 b6 b7) 7 = b7 := by
  revert b0 b1 b2 b3 b4 b5 b6 b7; decide

lemma bit_pack9N (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) :
    bit (pack9N b0 b1 b2 b3 b4 b5 b6 b7 b8) 0 = b0 ∧ bit (pack9N b0 b1 b2 b3 b4 b5 b6 b7 b8) 1 = b1 ∧
    bit (pack9N b0 b1 b2 b3 b4 b5 b6 b7 b8) 2 = b2 ∧ bit (pack9N b0 b1 b2 b3 b4 b5 b6 b7 b8) 3 = b3 ∧
    bit (pack9N b0 b1 b2 b3 b4 b5 b6 b7 b8) 4 = b4 ∧ bit (pack9N b0 b1 b2 b3 b4 b5 b6 b7 b8) 5 = b5 ∧
    bit (pack9N b0 b1 b2 b3 b4 b5 b6 b7 b8) 6 = b6 ∧ bit (pack9N b0 b1 b2 b3 b4 b5 b6 b7 b8) 7 = b7 ∧
    bit (pack9N b0 b1 b2 b3 b4 b5 b6 b7 b8) 8 = b8 := by
  cases b8 <;> revert b0 b1 b2 b3 b4 b5 b6 b7 <;> decide

lemma bit_pack10N (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) :
    bit (pack10N b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 0 = b0 ∧
    bit (pack10N b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 1 = b1 ∧
    bit (pack10N b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 2 = b2 ∧
    bit (pack10N b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 3 = b3 ∧
    bit (pack10N b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 4 = b4 ∧
    bit (pack10N b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 5 = b5 ∧
    bit (pack10N b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 6 = b6 ∧
    bit (pack10N b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 7 = b7 ∧
    bit (pack10N b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 8 = b8 ∧
    bit (pack10N b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 9 = b9 := by
  cases b8 <;> cases b9 <;> revert b0 b1 b2 b3 b4 b5 b6 b7 <;> decide

lemma nbhdPerm0P7_spec (b1 b2 b3 b4 b5 b6 : Bool) :
    let p := nbhdPerm0P7 (pack6N b1 b2 b3 b4 b5 b6)
    let d := (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) +
             (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0)
    let get (i : Nat) : Bool :=
      match i with | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | _ => false
    get p.p1 = Nat.ble 1 d ∧ get p.p2 = Nat.ble 2 d ∧ get p.p3 = Nat.ble 3 d ∧
    get p.p4 = Nat.ble 4 d ∧ get p.p5 = Nat.ble 5 d ∧ get p.p6 = Nat.ble 6 d := by
  revert b1 b2 b3 b4 b5 b6; decide

/-- Permutation on `{4, 5, 6}` normalizing any triangle-free triple `(e45, e46, e56)` to
`(false,false,false)`, `(true,false,false)`, or `(true,true,false)`. -/
def norm456P (e45 e46 e56 : Bool) : Perm7 :=
  match e45, e46, e56 with
  | false, false, false => ⟨0,1,2,3,4,5,6⟩
  | true,  false, false => ⟨0,1,2,3,4,5,6⟩
  | false, true,  false => ⟨0,1,2,3,4,6,5⟩
  | false, false, true  => ⟨0,1,2,3,5,6,4⟩
  | true,  true,  false => ⟨0,1,2,3,4,5,6⟩
  | true,  false, true  => ⟨0,1,2,3,5,4,6⟩
  | false, true,  true  => ⟨0,1,2,3,6,4,5⟩
  | true,  true,  true  => ⟨0,1,2,3,4,5,6⟩

lemma norm456P_spec (e45 e46 e56 : Bool) (htf : (!(e45 && e46 && e56)) = true) :
    let p := norm456P e45 e46 e56
    p.isBij = true ∧ p.p0 = 0 ∧ p.p1 = 1 ∧ p.p2 = 2 ∧ p.p3 = 3 ∧
    let get (a b : Nat) : Bool :=
      match a, b with
      | 4, 5 | 5, 4 => e45 | 4, 6 | 6, 4 => e46 | 5, 6 | 6, 5 => e56 | _, _ => false
    get p.p5 p.p6 = false ∧ (get p.p4 p.p6 = false ∨ get p.p4 p.p5 = true) := by
  revert e45 e46 e56 htf; decide

theorem exists_canon7 (g : Graph7) (htf : isTF7 g = true) :
    ∃ σ : Equiv.Perm (Fin 7), ∃ idx : Fin 107, permGraph7 σ g = canonG7 idx := by
  obtain ⟨v0, _, hv0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 7)) (deg7 g) Finset.univ_nonempty
  let σ1 : Equiv.Perm (Fin 7) := Equiv.swap 0 v0
  let g1 : Graph7 := permGraph7 σ1 g
  have htf1 : isTF7 g1 = true := isTF7_permGraph7 σ1 g htf
  have hmax1 : ∀ i : Fin 7, deg7 g1 i ≤ deg7 g1 0 := fun i => by
    change deg7 (permGraph7 σ1 g) i ≤ deg7 (permGraph7 σ1 g) 0
    rw [deg7_permGraph7, deg7_permGraph7]
    have h0 : σ1 0 = v0 := Equiv.swap_apply_left 0 v0
    rw [h0]; exact hv0 (σ1 i) (Finset.mem_univ _)
  let m6 : Nat := pack6N g1.e01 g1.e02 g1.e03 g1.e04 g1.e05 g1.e06
  have hm6 : m6 < 64 := pack6N_lt _ _ _ _ _ _
  have hp2_all := List.all_eq_true.mp nbhdPerm0P7_bij m6 (List.mem_range.mpr hm6)
  simp only [Bool.and_eq_true, Nat.beq_eq] at hp2_all
  let σ2 : Equiv.Perm (Fin 7) := (nbhdPerm0P7 m6).toEquiv hp2_all.1
  let g2 : Graph7 := permGraph7 σ2 g1
  have htf2 : isTF7 g2 = true := isTF7_permGraph7 σ2 g1 htf1
  have hσ2_0 : σ2 0 = 0 := Fin.ext hp2_all.2
  have hmax2 : ∀ i : Fin 7, deg7 g2 i ≤ deg7 g2 0 := fun i => by
    change deg7 (permGraph7 σ2 g1) i ≤ deg7 (permGraph7 σ2 g1) 0
    rw [deg7_permGraph7 σ2 g1 i, deg7_permGraph7 σ2 g1 0, hσ2_0]; exact hmax1 (σ2 i)
  have hspec := nbhdPerm0P7_spec g1.e01 g1.e02 g1.e03 g1.e04 g1.e05 g1.e06
  have hdeg0_eq : deg7 g1 0 = (if g1.e01 then 1 else 0) + (if g1.e02 then 1 else 0) +
      (if g1.e03 then 1 else 0) + (if g1.e04 then 1 else 0) + (if g1.e05 then 1 else 0) +
      (if g1.e06 then 1 else 0) := deg7_0 g1
  have hdeg2_0 : deg7 g2 0 = deg7 g1 0 := by
    change deg7 (permGraph7 σ2 g1) 0 = deg7 g1 0
    rw [deg7_permGraph7, hσ2_0]
  have hget : ∀ k : Nat, adj7N g1 0 k =
      (match k with | 1 => g1.e01 | 2 => g1.e02 | 3 => g1.e03 | 4 => g1.e04 | 5 => g1.e05 | 6 => g1.e06 | _ => false) := by
    intro k; match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl
  have hg2_0 : g2.e01 = Nat.ble 1 (deg7 g2 0) ∧ g2.e02 = Nat.ble 2 (deg7 g2 0) ∧
      g2.e03 = Nat.ble 3 (deg7 g2 0) ∧ g2.e04 = Nat.ble 4 (deg7 g2 0) ∧
      g2.e05 = Nat.ble 5 (deg7 g2 0) ∧ g2.e06 = Nat.ble 6 (deg7 g2 0) := by
    have hpg : g2 = permGraph7P (nbhdPerm0P7 m6) g1 := permGraph7_toEquiv _ _ g1
    rw [hdeg2_0, hdeg0_eq, hpg]
    dsimp only [permGraph7P]; rw [hp2_all.2]
    simpa only [hget] using hspec
  suffices hfin : ∃ τ : Equiv.Perm (Fin 7), ∃ idx : Fin 107, permGraph7 τ g2 = canonG7 idx by
    rcases hfin with ⟨τ, idx, heq⟩
    refine ⟨σ1 * σ2 * τ, idx, ?_⟩
    rw [← permGraph7_mul, ← permGraph7_mul]; exact heq
  have hd_le : deg7 g2 0 ≤ 6 := by
    rw [hdeg2_0, hdeg0_eq]
    have h1 : ∀ b : Bool, (if b then 1 else 0) ≤ 1 := fun b => by cases b <;> decide
    have := h1 g1.e01; have := h1 g1.e02; have := h1 g1.e03
    have := h1 g1.e04; have := h1 g1.e05; have := h1 g1.e06; omega
  generalize g2 = gx at htf2 hmax2 hg2_0 hd_le ⊢
  set d := deg7 gx 0
  have hbit0 : ∀ b : Bool, (if b then 1 else 0) = 0 → b = false := fun b hb => by cases b <;> [rfl; simp at hb]
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases hg2_0 with ⟨he01, he02, he03, he04, he05, he06⟩
  rcases hd_cases with hd | hd | hd | hd | hd | hd | hd
  · -- d = 0: empty graph E_7 = canonG7 0
    have hall0 : ∀ i : Fin 7, deg7 gx i = 0 := fun i => Nat.eq_zero_of_le_zero (hd ▸ hmax2 i)
    have hno : ∀ i j : Fin 7, adj7 gx i j = false := fun i j => by
      by_contra hc
      have ht : adj7 gx i j = true := Bool.eq_true_of_not_eq_false hc
      have hge : 1 ≤ deg7 gx i := by
        dsimp only [deg7]
        calc 1 = (if adj7 gx i j then 1 else 0) := by simp [ht]
          _ ≤ ∑ k : Fin 7, if adj7 gx i k then 1 else 0 :=
            Finset.single_le_sum (f := fun k : Fin 7 => if adj7 gx i k then 1 else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have := hall0 i; omega
    have hgx : gx = canonG7 ⟨0, by decide⟩ :=
      Graph7.ext (hno 0 1) (hno 0 2) (hno 0 3) (hno 0 4) (hno 0 5) (hno 0 6)
        (hno 1 2) (hno 1 3) (hno 1 4) (hno 1 5) (hno 1 6)
        (hno 2 3) (hno 2 4) (hno 2 5) (hno 2 6)
        (hno 3 4) (hno 3 5) (hno 3 6) (hno 4 5) (hno 4 6) (hno 5 6)
    exact ⟨1, ⟨0, by decide⟩, by rw [permGraph7_one, hgx]⟩
  · -- d = 1: mkD1a or mkD1b
    rw [hd] at he01 he02 he03 he04 he05 he06
    change gx.e01 = true at he01; change gx.e02 = false at he02; change gx.e03 = false at he03
    change gx.e04 = false at he04; change gx.e05 = false at he05; change gx.e06 = false at he06
    have hdeg1 : deg7 gx 1 ≤ 1 := hd ▸ hmax2 1
    rw [deg7_1, he01] at hdeg1; simp only [↓reduceIte] at hdeg1
    have he12 : gx.e12 = false := hbit0 _ (by omega)
    have he13 : gx.e13 = false := hbit0 _ (by omega)
    have he14 : gx.e14 = false := hbit0 _ (by omega)
    have he15 : gx.e15 = false := hbit0 _ (by omega)
    have he16 : gx.e16 = false := hbit0 _ (by omega)
    have hdeg2 : deg7 gx 2 ≤ 1 := hd ▸ hmax2 2
    rw [deg7_2, he02, he12] at hdeg2; simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hdeg2
    -- Normalize vertex 2's at-most-one neighbor among {3,4,5,6} to position 3
    have hcase_d1 : ∃ σ3 : Equiv.Perm (Fin 7),
        let g3 := permGraph7 σ3 gx
        g3.e01 = true ∧ g3.e02 = false ∧ g3.e03 = false ∧ g3.e04 = false ∧ g3.e05 = false ∧ g3.e06 = false ∧
        g3.e12 = false ∧ g3.e13 = false ∧ g3.e14 = false ∧ g3.e15 = false ∧ g3.e16 = false ∧
        g3.e24 = false ∧ g3.e25 = false ∧ g3.e26 = false := by
      by_cases h23 : gx.e23 = true
      · rw [h23] at hdeg2; simp only [↓reduceIte] at hdeg2
        refine ⟨1, ?_⟩; rw [permGraph7_one]
        exact ⟨he01,he02,he03,he04,he05,he06,he12,he13,he14,he15,he16,hbit0 _ (by omega),hbit0 _ (by omega),hbit0 _ (by omega)⟩
      · have h23f : gx.e23 = false := Bool.eq_false_iff.mpr h23
        by_cases h24 : gx.e24 = true
        · rw [h23f, h24] at hdeg2; simp only [Bool.false_eq_true, ↓reduceIte] at hdeg2
          let p : Perm7 := ⟨0,1,2,4,3,5,6⟩
          refine ⟨p.toEquiv (by decide), ?_⟩; rw [permGraph7_toEquiv]
          exact ⟨he01,he02,he04,he03,he05,he06,he12,he14,he13,he15,he16,h23f,hbit0 gx.e25 (by omega),hbit0 gx.e26 (by omega)⟩
        · have h24f : gx.e24 = false := Bool.eq_false_iff.mpr h24
          by_cases h25 : gx.e25 = true
          · rw [h23f, h24f, h25] at hdeg2; simp only [Bool.false_eq_true, ↓reduceIte] at hdeg2
            let p : Perm7 := ⟨0,1,2,5,4,3,6⟩
            refine ⟨p.toEquiv (by decide), ?_⟩; rw [permGraph7_toEquiv]
            exact ⟨he01,he02,he05,he04,he03,he06,he12,he15,he14,he13,he16,h24f,h23f,hbit0 gx.e26 (by omega)⟩
          · have h25f : gx.e25 = false := Bool.eq_false_iff.mpr h25
            by_cases h26 : gx.e26 = true
            · let p : Perm7 := ⟨0,1,2,6,4,5,3⟩
              refine ⟨p.toEquiv (by decide), ?_⟩; rw [permGraph7_toEquiv]
              exact ⟨he01,he02,he06,he04,he05,he03,he12,he16,he14,he15,he13,h24f,h25f,h23f⟩
            · refine ⟨1, ?_⟩; rw [permGraph7_one]
              exact ⟨he01,he02,he03,he04,he05,he06,he12,he13,he14,he15,he16,h24f,h25f,Bool.eq_false_iff.mpr h26⟩
    rcases hcase_d1 with ⟨σ3, h01,h02,h03,h04,h05,h06,h12,h13,h14,h15,h16,h24,h25,h26⟩
    have htf3 : isTF7 (permGraph7 σ3 gx) = true := isTF7_permGraph7 σ3 gx htf2
    suffices hfin3 : ∃ τ : Equiv.Perm (Fin 7), ∃ idx : Fin 107, permGraph7 τ (permGraph7 σ3 gx) = canonG7 idx by
      rcases hfin3 with ⟨τ, idx, heq⟩; exact ⟨σ3 * τ, idx, by rw [← permGraph7_mul]; exact heq⟩
    generalize permGraph7 σ3 gx = g3 at htf3 h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h24 h25 h26 ⊢
    by_cases h23 : g3.e23 = true
    · have hmk : g3 = mkD1b (pack6N g3.e34 g3.e35 g3.e36 g3.e45 g3.e46 g3.e56) := by
        rcases bit_pack6N g3.e34 g3.e35 g3.e36 g3.e45 g3.e46 g3.e56 with ⟨b0,b1,b2,b3,b4,b5⟩
        exact Graph7.ext h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 b0.symm b1.symm b2.symm b3.symm b4.symm b5.symm
      rw [hmk] at htf3 ⊢
      exact checkZip7_sound mkD1b 0 witD1b t_d1b _ (Nat.zero_le _) (by change _ < 64; exact pack6N_lt _ _ _ _ _ _) htf3
    · have h23f : g3.e23 = false := Bool.eq_false_iff.mpr h23
      have hmk : g3 = mkD1a (pack6N g3.e34 g3.e35 g3.e36 g3.e45 g3.e46 g3.e56) := by
        rcases bit_pack6N g3.e34 g3.e35 g3.e36 g3.e45 g3.e46 g3.e56 with ⟨b0,b1,b2,b3,b4,b5⟩
        exact Graph7.ext h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23f h24 h25 h26 b0.symm b1.symm b2.symm b3.symm b4.symm b5.symm
      rw [hmk] at htf3 ⊢
      exact checkZip7_sound mkD1a 0 witD1a t_d1a _ (Nat.zero_le _) (by change _ < 64; exact pack6N_lt _ _ _ _ _ _) htf3
  · -- d = 2: mkD2_0 .. mkD2_5
    rw [hd] at he01 he02 he03 he04 he05 he06
    change gx.e01 = true at he01; change gx.e02 = true at he02; change gx.e03 = false at he03
    change gx.e04 = false at he04; change gx.e05 = false at he05; change gx.e06 = false at he06
    have he12 : gx.e12 = false := by
      by_contra hc
      exact (isTF7_iff gx).mp htf2 0 1 2 ⟨he01, he02, Bool.eq_true_of_not_eq_false hc⟩
    have hdeg1 : deg7 gx 1 ≤ 2 := hd ▸ hmax2 1
    rw [deg7_1, he01, he12] at hdeg1; simp only [Bool.false_eq_true, ↓reduceIte] at hdeg1
    -- Step 2a: permute {3,4,5,6} so vertex 1's at-most-one neighbor among {3,4,5,6} is at 3
    have hstep1 : ∃ σ3 : Equiv.Perm (Fin 7),
        let g3 := permGraph7 σ3 gx
        σ3 0 = 0 ∧ σ3 1 = 1 ∧ σ3 2 = 2 ∧
        g3.e01 = true ∧ g3.e02 = true ∧ g3.e03 = false ∧ g3.e04 = false ∧ g3.e05 = false ∧ g3.e06 = false ∧
        g3.e12 = false ∧ g3.e14 = false ∧ g3.e15 = false ∧ g3.e16 = false := by
      by_cases h13 : gx.e13 = true
      · rw [h13] at hdeg1; simp only [↓reduceIte] at hdeg1
        refine ⟨1, rfl, rfl, rfl, ?_⟩; rw [permGraph7_one]
        exact ⟨he01,he02,he03,he04,he05,he06,he12,hbit0 _ (by omega),hbit0 _ (by omega),hbit0 _ (by omega)⟩
      · have h13f : gx.e13 = false := Bool.eq_false_iff.mpr h13
        by_cases h14 : gx.e14 = true
        · rw [h13f, h14] at hdeg1; simp only [Bool.false_eq_true, ↓reduceIte] at hdeg1
          let p : Perm7 := ⟨0,1,2,4,3,5,6⟩
          refine ⟨p.toEquiv (by decide), rfl, rfl, rfl, ?_⟩; rw [permGraph7_toEquiv]
          exact ⟨he01,he02,he04,he03,he05,he06,he12,h13f,hbit0 gx.e15 (by omega),hbit0 gx.e16 (by omega)⟩
        · have h14f : gx.e14 = false := Bool.eq_false_iff.mpr h14
          by_cases h15 : gx.e15 = true
          · rw [h13f, h14f, h15] at hdeg1; simp only [Bool.false_eq_true, ↓reduceIte] at hdeg1
            let p : Perm7 := ⟨0,1,2,5,4,3,6⟩
            refine ⟨p.toEquiv (by decide), rfl, rfl, rfl, ?_⟩; rw [permGraph7_toEquiv]
            exact ⟨he01,he02,he05,he04,he03,he06,he12,h14f,h13f,hbit0 gx.e16 (by omega)⟩
          · have h15f : gx.e15 = false := Bool.eq_false_iff.mpr h15
            by_cases h16 : gx.e16 = true
            · let p : Perm7 := ⟨0,1,2,6,4,5,3⟩
              refine ⟨p.toEquiv (by decide), rfl, rfl, rfl, ?_⟩; rw [permGraph7_toEquiv]
              exact ⟨he01,he02,he06,he04,he05,he03,he12,h14f,h15f,h13f⟩
            · refine ⟨1, rfl, rfl, rfl, ?_⟩; rw [permGraph7_one]
              exact ⟨he01,he02,he03,he04,he05,he06,he12,h14f,h15f,Bool.eq_false_iff.mpr h16⟩
    rcases hstep1 with ⟨σ3, _, _, hσ3_2, h01,h02,h03,h04,h05,h06,h12,h14,h15,h16⟩
    have htf3 : isTF7 (permGraph7 σ3 gx) = true := isTF7_permGraph7 σ3 gx htf2
    have hdeg2_g3 : deg7 (permGraph7 σ3 gx) 2 ≤ 2 := by
      rw [deg7_permGraph7, hσ3_2]; exact hd ▸ hmax2 2
    suffices hfin3 : ∃ τ : Equiv.Perm (Fin 7), ∃ idx : Fin 107, permGraph7 τ (permGraph7 σ3 gx) = canonG7 idx by
      rcases hfin3 with ⟨τ, idx, heq⟩; exact ⟨σ3 * τ, idx, by rw [← permGraph7_mul]; exact heq⟩
    generalize permGraph7 σ3 gx = g3 at htf3 hdeg2_g3 h01 h02 h03 h04 h05 h06 h12 h14 h15 h16 ⊢
    rw [deg7_2, h02, h12] at hdeg2_g3; simp only [Bool.false_eq_true, ↓reduceIte] at hdeg2_g3
    -- Step 2b: permute {4,5,6} (fixing 0,1,2,3!) so g4.e25 = false ∧ g4.e26 = false ∧ ¬(g4.e23 && g4.e24)
    have hstep2 : ∃ σ4 : Equiv.Perm (Fin 7),
        let g4 := permGraph7 σ4 g3
        g4.e01 = true ∧ g4.e02 = true ∧ g4.e03 = false ∧ g4.e04 = false ∧ g4.e05 = false ∧ g4.e06 = false ∧
        g4.e12 = false ∧ g4.e14 = false ∧ g4.e15 = false ∧ g4.e16 = false ∧
        g4.e25 = false ∧ g4.e26 = false ∧ (g4.e23 = false ∨ g4.e24 = false) := by
      by_cases h23 : g3.e23 = true
      · rw [h23] at hdeg2_g3; simp only [↓reduceIte] at hdeg2_g3
        have h24f : g3.e24 = false := hbit0 _ (by omega)
        refine ⟨1, ?_⟩; rw [permGraph7_one]
        exact ⟨h01,h02,h03,h04,h05,h06,h12,h14,h15,h16,hbit0 _ (by omega),hbit0 _ (by omega),Or.inr h24f⟩
      · have h23f : g3.e23 = false := Bool.eq_false_iff.mpr h23
        by_cases h24 : g3.e24 = true
        · rw [h23f, h24] at hdeg2_g3; simp only [Bool.false_eq_true, ↓reduceIte] at hdeg2_g3
          refine ⟨1, ?_⟩; rw [permGraph7_one]
          exact ⟨h01,h02,h03,h04,h05,h06,h12,h14,h15,h16,hbit0 _ (by omega),hbit0 _ (by omega),Or.inl h23f⟩
        · have h24f : g3.e24 = false := Bool.eq_false_iff.mpr h24
          by_cases h25 : g3.e25 = true
          · rw [h23f, h24f, h25] at hdeg2_g3; simp only [Bool.false_eq_true, ↓reduceIte] at hdeg2_g3
            let p : Perm7 := ⟨0,1,2,3,5,4,6⟩
            refine ⟨p.toEquiv (by decide), ?_⟩; rw [permGraph7_toEquiv]
            exact ⟨h01,h02,h03,h05,h04,h06,h12,h15,h14,h16,h24f,hbit0 g3.e26 (by omega),Or.inl h23f⟩
          · have h25f : g3.e25 = false := Bool.eq_false_iff.mpr h25
            by_cases h26 : g3.e26 = true
            · let p : Perm7 := ⟨0,1,2,3,6,5,4⟩
              refine ⟨p.toEquiv (by decide), ?_⟩; rw [permGraph7_toEquiv]
              exact ⟨h01,h02,h03,h06,h05,h04,h12,h16,h15,h14,h25f,h24f,Or.inl h23f⟩
            · refine ⟨1, ?_⟩; rw [permGraph7_one]
              exact ⟨h01,h02,h03,h04,h05,h06,h12,h14,h15,h16,h25f,Bool.eq_false_iff.mpr h26,Or.inl h23f⟩
    rcases hstep2 with ⟨σ4, h01,h02,h03,h04,h05,h06,h12,h14,h15,h16,h25,h26,h23_24⟩
    have htf4 : isTF7 (permGraph7 σ4 g3) = true := isTF7_permGraph7 σ4 g3 htf3
    suffices hfin4 : ∃ τ : Equiv.Perm (Fin 7), ∃ idx : Fin 107, permGraph7 τ (permGraph7 σ4 g3) = canonG7 idx by
      rcases hfin4 with ⟨τ, idx, heq⟩; exact ⟨σ4 * τ, idx, by rw [← permGraph7_mul]; exact heq⟩
    generalize permGraph7 σ4 g3 = g4 at htf4 h01 h02 h03 h04 h05 h06 h12 h14 h15 h16 h25 h26 h23_24 ⊢
    rcases bit_pack6N g4.e34 g4.e35 g4.e36 g4.e45 g4.e46 g4.e56 with ⟨b0,b1,b2,b3,b4,b5⟩
    have hlt64 : pack6N g4.e34 g4.e35 g4.e36 g4.e45 g4.e46 g4.e56 < 64 := pack6N_lt _ _ _ _ _ _
    cases h13 : g4.e13 <;> cases h23 : g4.e23 <;> cases h24 : g4.e24
    · have hmk : g4 = mkD2_0 (pack6N g4.e34 g4.e35 g4.e36 g4.e45 g4.e46 g4.e56) :=
        Graph7.ext h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 b0.symm b1.symm b2.symm b3.symm b4.symm b5.symm
      rw [hmk] at htf4 ⊢; exact checkZip7_sound mkD2_0 0 witD2_0 t_d2_0 _ (Nat.zero_le _) hlt64 htf4
    · have hmk : g4 = mkD2_2 (pack6N g4.e34 g4.e35 g4.e36 g4.e45 g4.e46 g4.e56) :=
        Graph7.ext h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 b0.symm b1.symm b2.symm b3.symm b4.symm b5.symm
      rw [hmk] at htf4 ⊢; exact checkZip7_sound mkD2_2 0 witD2_2 t_d2_2 _ (Nat.zero_le _) hlt64 htf4
    · have hmk : g4 = mkD2_1 (pack6N g4.e34 g4.e35 g4.e36 g4.e45 g4.e46 g4.e56) :=
        Graph7.ext h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 b0.symm b1.symm b2.symm b3.symm b4.symm b5.symm
      rw [hmk] at htf4 ⊢; exact checkZip7_sound mkD2_1 0 witD2_1 t_d2_1 _ (Nat.zero_le _) hlt64 htf4
    · rcases h23_24 with hf | hf <;> [rw [h23] at hf; rw [h24] at hf] <;> cases hf
    · have hmk : g4 = mkD2_3 (pack6N g4.e34 g4.e35 g4.e36 g4.e45 g4.e46 g4.e56) :=
        Graph7.ext h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 b0.symm b1.symm b2.symm b3.symm b4.symm b5.symm
      rw [hmk] at htf4 ⊢; exact checkZip7_sound mkD2_3 0 witD2_3 t_d2_3 _ (Nat.zero_le _) hlt64 htf4
    · have hmk : g4 = mkD2_5 (pack6N g4.e34 g4.e35 g4.e36 g4.e45 g4.e46 g4.e56) :=
        Graph7.ext h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 b0.symm b1.symm b2.symm b3.symm b4.symm b5.symm
      rw [hmk] at htf4 ⊢; exact checkZip7_sound mkD2_5 0 witD2_5 t_d2_5 _ (Nat.zero_le _) hlt64 htf4
    · have hmk : g4 = mkD2_4 (pack6N g4.e34 g4.e35 g4.e36 g4.e45 g4.e46 g4.e56) :=
        Graph7.ext h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 b0.symm b1.symm b2.symm b3.symm b4.symm b5.symm
      rw [hmk] at htf4 ⊢; exact checkZip7_sound mkD2_4 0 witD2_4 t_d2_4 _ (Nat.zero_le _) hlt64 htf4
    · rcases h23_24 with hf | hf <;> [rw [h23] at hf; rw [h24] at hf] <;> cases hf
  · -- d = 3: mkD3_0, mkD3_1, mkD3_2
    rw [hd] at he01 he02 he03 he04 he05 he06
    change gx.e01 = true at he01; change gx.e02 = true at he02; change gx.e03 = true at he03
    change gx.e04 = false at he04; change gx.e05 = false at he05; change gx.e06 = false at he06
    have he12 : gx.e12 = false := by by_contra hc; exact (isTF7_iff gx).mp htf2 0 1 2 ⟨he01, he02, Bool.eq_true_of_not_eq_false hc⟩
    have he13 : gx.e13 = false := by by_contra hc; exact (isTF7_iff gx).mp htf2 0 1 3 ⟨he01, he03, Bool.eq_true_of_not_eq_false hc⟩
    have he23 : gx.e23 = false := by by_contra hc; exact (isTF7_iff gx).mp htf2 0 2 3 ⟨he02, he03, Bool.eq_true_of_not_eq_false hc⟩
    have htf456 : (!(gx.e45 && gx.e46 && gx.e56)) = true := by
      cases h45 : gx.e45 <;> cases h46 : gx.e46 <;> cases h56 : gx.e56 <;>
        first | rfl | exact absurd ⟨h45, h46, h56⟩ ((isTF7_iff gx).mp htf2 4 5 6)
    have hns := norm456P_spec gx.e45 gx.e46 gx.e56 htf456
    rcases hns with ⟨hnbij, hp0, hp1, hp2, hp3, h56f, h46_45⟩
    let σ3 : Equiv.Perm (Fin 7) := (norm456P gx.e45 gx.e46 gx.e56).toEquiv hnbij
    have htf3 : isTF7 (permGraph7 σ3 gx) = true := isTF7_permGraph7 σ3 gx htf2
    suffices hfin3 : ∃ τ : Equiv.Perm (Fin 7), ∃ idx : Fin 107, permGraph7 τ (permGraph7 σ3 gx) = canonG7 idx by
      rcases hfin3 with ⟨τ, idx, heq⟩; exact ⟨σ3 * τ, idx, by rw [← permGraph7_mul]; exact heq⟩
    have hg3_props :
        let g3 := permGraph7 σ3 gx
        g3.e01 = true ∧ g3.e02 = true ∧ g3.e03 = true ∧ g3.e04 = false ∧ g3.e05 = false ∧ g3.e06 = false ∧
        g3.e12 = false ∧ g3.e13 = false ∧ g3.e23 = false ∧
        g3.e56 = false ∧ (g3.e46 = false ∨ g3.e45 = true) := by
      dsimp only [σ3]; rw [permGraph7_toEquiv]
      cases hx45 : gx.e45 <;> cases hx46 : gx.e46 <;> cases hx56 : gx.e56
      all_goals
        rw [hx45, hx46, hx56] at htf456 h56f h46_45
        try cases htf456
      all_goals
        dsimp only [norm456P, permGraph7P, adj7N] at h56f h46_45 ⊢
        exact ⟨he01,he02,he03, by first | exact he04 | exact he05 | exact he06,
               by first | exact he04 | exact he05 | exact he06,
               by first | exact he04 | exact he05 | exact he06,
               he12, he13, he23, by simp [hx45, hx46, hx56], by simp [hx45, hx46, hx56]⟩
    generalize permGraph7 σ3 gx = g3 at htf3 hg3_props ⊢
    rcases hg3_props with ⟨h01,h02,h03,h04,h05,h06,h12,h13,h23,h56,h46_45⟩
    let m9 := pack9N g3.e14 g3.e15 g3.e16 g3.e24 g3.e25 g3.e26 g3.e34 g3.e35 g3.e36
    have hm9 : m9 < 512 := pack9N_lt _ _ _ _ _ _ _ _ _
    rcases bit_pack9N g3.e14 g3.e15 g3.e16 g3.e24 g3.e25 g3.e26 g3.e34 g3.e35 g3.e36 with ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8⟩
    cases h45 : g3.e45 <;> cases h46 : g3.e46
    · have hmk : g3 = mkD3_0 m9 :=
        Graph7.ext h01 h02 h03 h04 h05 h06 h12 h13 b0.symm b1.symm b2.symm h23 b3.symm b4.symm b5.symm b6.symm b7.symm b8.symm h45 h46 h56
      rw [hmk] at htf3 ⊢
      by_cases hlo : m9 < 256
      · exact checkZip7_sound mkD3_0 0 witD3_0a t_d3_0a m9 (Nat.zero_le _) hlo htf3
      · exact checkZip7_sound mkD3_0 256 witD3_0b t_d3_0b m9 (by omega) (by change m9 < 256 + 256; omega) htf3
    · rcases h46_45 with hf | ht
      · rw [h46] at hf; cases hf
      · rw [h45] at ht; cases ht
    · have hmk : g3 = mkD3_1 m9 :=
        Graph7.ext h01 h02 h03 h04 h05 h06 h12 h13 b0.symm b1.symm b2.symm h23 b3.symm b4.symm b5.symm b6.symm b7.symm b8.symm h45 h46 h56
      rw [hmk] at htf3 ⊢
      by_cases hlo : m9 < 256
      · exact checkZip7_sound mkD3_1 0 witD3_1a t_d3_1a m9 (Nat.zero_le _) hlo htf3
      · exact checkZip7_sound mkD3_1 256 witD3_1b t_d3_1b m9 (by omega) (by change m9 < 256 + 256; omega) htf3
    · have hmk : g3 = mkD3_2 m9 :=
        Graph7.ext h01 h02 h03 h04 h05 h06 h12 h13 b0.symm b1.symm b2.symm h23 b3.symm b4.symm b5.symm b6.symm b7.symm b8.symm h45 h46 h56
      rw [hmk] at htf3 ⊢
      by_cases hlo : m9 < 256
      · exact checkZip7_sound mkD3_2 0 witD3_2a t_d3_2a m9 (Nat.zero_le _) hlo htf3
      · exact checkZip7_sound mkD3_2 256 witD3_2b t_d3_2b m9 (by omega) (by change m9 < 256 + 256; omega) htf3
  · -- d = 4: mkD4a or mkD4b
    rw [hd] at he01 he02 he03 he04 he05 he06
    change gx.e01 = true at he01; change gx.e02 = true at he02; change gx.e03 = true at he03
    change gx.e04 = true at he04; change gx.e05 = false at he05; change gx.e06 = false at he06
    have he12 : gx.e12 = false := by by_contra hc; exact (isTF7_iff gx).mp htf2 0 1 2 ⟨he01, he02, Bool.eq_true_of_not_eq_false hc⟩
    have he13 : gx.e13 = false := by by_contra hc; exact (isTF7_iff gx).mp htf2 0 1 3 ⟨he01, he03, Bool.eq_true_of_not_eq_false hc⟩
    have he14 : gx.e14 = false := by by_contra hc; exact (isTF7_iff gx).mp htf2 0 1 4 ⟨he01, he04, Bool.eq_true_of_not_eq_false hc⟩
    have he23 : gx.e23 = false := by by_contra hc; exact (isTF7_iff gx).mp htf2 0 2 3 ⟨he02, he03, Bool.eq_true_of_not_eq_false hc⟩
    have he24 : gx.e24 = false := by by_contra hc; exact (isTF7_iff gx).mp htf2 0 2 4 ⟨he02, he04, Bool.eq_true_of_not_eq_false hc⟩
    have he34 : gx.e34 = false := by by_contra hc; exact (isTF7_iff gx).mp htf2 0 3 4 ⟨he03, he04, Bool.eq_true_of_not_eq_false hc⟩
    let m8 := pack8N gx.e15 gx.e16 gx.e25 gx.e26 gx.e35 gx.e36 gx.e45 gx.e46
    have hm8 : m8 < 256 := pack8N_lt _ _ _ _ _ _ _ _
    rcases bit_pack8N gx.e15 gx.e16 gx.e25 gx.e26 gx.e35 gx.e36 gx.e45 gx.e46 with ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩
    cases h56 : gx.e56
    · have hmk : gx = mkD4a m8 :=
        Graph7.ext he01 he02 he03 he04 he05 he06 he12 he13 he14 b0.symm b1.symm he23 he24 b2.symm b3.symm he34 b4.symm b5.symm b6.symm b7.symm h56
      rw [hmk] at htf2 ⊢; exact checkZip7_sound mkD4a 0 witD4a t_d4a m8 (Nat.zero_le _) hm8 htf2
    · have hmk : gx = mkD4b m8 :=
        Graph7.ext he01 he02 he03 he04 he05 he06 he12 he13 he14 b0.symm b1.symm he23 he24 b2.symm b3.symm he34 b4.symm b5.symm b6.symm b7.symm h56
      rw [hmk] at htf2 ⊢; exact checkZip7_sound mkD4b 0 witD4b t_d4b m8 (Nat.zero_le _) hm8 htf2
  · -- d = 5: mkD5
    rw [hd] at he01 he02 he03 he04 he05 he06
    change gx.e01 = true at he01; change gx.e02 = true at he02; change gx.e03 = true at he03
    change gx.e04 = true at he04; change gx.e05 = true at he05; change gx.e06 = false at he06
    have he12 : gx.e12 = false := by by_contra hc; exact (isTF7_iff gx).mp htf2 0 1 2 ⟨he01, he02, Bool.eq_true_of_not_eq_false hc⟩
    have he13 : gx.e13 = false := by by_contra hc; exact (isTF7_iff gx).mp htf2 0 1 3 ⟨he01, he03, Bool.eq_true_of_not_eq_false hc⟩
    have he14 : gx.e14 = false := by by_contra hc; exact (isTF7_iff gx).mp htf2 0 1 4 ⟨he01, he04, Bool.eq_true_of_not_eq_false hc⟩
    have he15 : gx.e15 = false := by by_contra hc; exact (isTF7_iff gx).mp htf2 0 1 5 ⟨he01, he05, Bool.eq_true_of_not_eq_false hc⟩
    have he23 : gx.e23 = false := by by_contra hc; exact (isTF7_iff gx).mp htf2 0 2 3 ⟨he02, he03, Bool.eq_true_of_not_eq_false hc⟩
    have he24 : gx.e24 = false := by by_contra hc; exact (isTF7_iff gx).mp htf2 0 2 4 ⟨he02, he04, Bool.eq_true_of_not_eq_false hc⟩
    have he25 : gx.e25 = false := by by_contra hc; exact (isTF7_iff gx).mp htf2 0 2 5 ⟨he02, he05, Bool.eq_true_of_not_eq_false hc⟩
    have he34 : gx.e34 = false := by by_contra hc; exact (isTF7_iff gx).mp htf2 0 3 4 ⟨he03, he04, Bool.eq_true_of_not_eq_false hc⟩
    have he35 : gx.e35 = false := by by_contra hc; exact (isTF7_iff gx).mp htf2 0 3 5 ⟨he03, he05, Bool.eq_true_of_not_eq_false hc⟩
    have he45 : gx.e45 = false := by by_contra hc; exact (isTF7_iff gx).mp htf2 0 4 5 ⟨he04, he05, Bool.eq_true_of_not_eq_false hc⟩
    let m5 := mask5N gx.e16 gx.e26 gx.e36 gx.e46 gx.e56
    have hm5 : m5 < 32 := mask5N_lt _ _ _ _ _
    rcases bit_mask5N gx.e16 gx.e26 gx.e36 gx.e46 gx.e56 with ⟨b0,b1,b2,b3,b4⟩
    have hmk : gx = mkD5 m5 :=
      Graph7.ext he01 he02 he03 he04 he05 he06 he12 he13 he14 he15 b0.symm he23 he24 he25 b1.symm he34 he35 b2.symm he45 b3.symm b4.symm
    rw [hmk] at htf2 ⊢; exact checkZip7_sound mkD5 0 witD5 t_d5 m5 (Nat.zero_le _) hm5 htf2
  · -- d = 6: star K_{1,6} = canonG7 38
    rw [hd] at he01 he02 he03 he04 he05 he06
    change gx.e01 = true at he01; change gx.e02 = true at he02; change gx.e03 = true at he03
    change gx.e04 = true at he04; change gx.e05 = true at he05; change gx.e06 = true at he06
    have hno : ∀ i j : Fin 7, 0 < i → i < j → adj7 gx i j = false := fun i j hi hij => by
      by_contra hc
      have h0i : adj7 gx 0 i = true := by
        fin_cases i
        · exact absurd hi (lt_irrefl 0)
        all_goals assumption
      have h0j : adj7 gx 0 j = true := by
        have h0ltj : 0 < j := lt_trans hi hij
        fin_cases j
        · exact absurd h0ltj (lt_irrefl 0)
        all_goals assumption
      exact (isTF7_iff gx).mp htf2 0 i j ⟨h0i, h0j, Bool.eq_true_of_not_eq_false hc⟩
    have hgx : gx = canonG7 ⟨38, by decide⟩ :=
      Graph7.ext he01 he02 he03 he04 he05 he06
        (hno 1 2 (by decide) (by decide)) (hno 1 3 (by decide) (by decide))
        (hno 1 4 (by decide) (by decide)) (hno 1 5 (by decide) (by decide)) (hno 1 6 (by decide) (by decide))
        (hno 2 3 (by decide) (by decide)) (hno 2 4 (by decide) (by decide))
        (hno 2 5 (by decide) (by decide)) (hno 2 6 (by decide) (by decide))
        (hno 3 4 (by decide) (by decide)) (hno 3 5 (by decide) (by decide)) (hno 3 6 (by decide) (by decide))
        (hno 4 5 (by decide) (by decide)) (hno 4 6 (by decide) (by decide)) (hno 5 6 (by decide) (by decide))
    exact ⟨1, ⟨38, by decide⟩, by rw [permGraph7_one, hgx]⟩

/-! ### Exact `S_7` Coset Decompositions (`21×240`, `70×72`, `105×48`, `210×24 = 5040`) -/

def perm21 (k : Fin 21) : Equiv.Perm (Fin 7) :=
  (perm21P k.1).toEquiv (List.all_eq_true.mp perm21P_bij k.1 (List.mem_range.mpr k.2))

def perm70 (k : Fin 70) : Equiv.Perm (Fin 7) :=
  (perm70P k.1).toEquiv (List.all_eq_true.mp perm70P_bij k.1 (List.mem_range.mpr k.2))

def permH72 (h : Fin 72) : Equiv.Perm (Fin 7) :=
  (permH72P h.1).toEquiv (List.all_eq_true.mp permH72P_bij h.1 (List.mem_range.mpr h.2))

def perm105 (k : Fin 105) : Equiv.Perm (Fin 7) :=
  (perm105P k.1).toEquiv (List.all_eq_true.mp perm105P_bij k.1 (List.mem_range.mpr k.2))

def permH8 (h : Fin 8) : Equiv.Perm (Fin 7) :=
  (permH8P h.1).toEquiv (List.all_eq_true.mp permH8P_bij h.1 (List.mem_range.mpr h.2))

def perm210 (k : Fin 210) : Equiv.Perm (Fin 7) :=
  (perm210P k.1).toEquiv (List.all_eq_true.mp perm210P_bij k.1 (List.mem_range.mpr k.2))

def permH24 (h : Fin 24) : Equiv.Perm (Fin 7) :=
  (permH24P h.1).toEquiv (List.all_eq_true.mp permH24P_bij h.1 (List.mem_range.mpr h.2))

def perm5 (qi : Fin 120) : Equiv.Perm (Fin 5) :=
  (perm5P qi.1).toEquiv (List.all_eq_true.mp perm5P_bij qi.1 (List.mem_range.mpr qi.2))

def perm5Equiv : Fin 120 ≃ Equiv.Perm (Fin 5) :=
  Equiv.ofBijective perm5 ((Fintype.bijective_iff_injective_and_card perm5).mpr ⟨by
    intro i j heq
    have hinv : ∀ k : Fin 120,
        let q := Perm5.ofEquiv (perm5 k)
        p5Idx q.q0 q.q1 q.q2 q.q3 = k.1 := fun k => by
      dsimp only [perm5]; rw [Perm5.ofEquiv_toEquiv]
      exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp t_perm5_inv k.1 (List.mem_range.mpr k.2))
    exact Fin.ext (by rw [← hinv i, ← hinv j, heq]),
    by simp [Fintype.card_perm, Nat.factorial]⟩)

def perm3 (qi : Fin 6) : Equiv.Perm (Fin 3) :=
  (perm3P qi.1).toEquiv (List.all_eq_true.mp perm3P_bij qi.1 (List.mem_range.mpr qi.2))

def perm3Equiv : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective perm3 ((Fintype.bijective_iff_injective_and_card perm3).mpr ⟨by
    intro i j heq
    have hinv : ∀ k : Fin 6,
        let q := Perm3.ofEquiv (perm3 k)
        p3Idx q.q0 q.q1 = k.1 := fun k => by
      dsimp only [perm3]; rw [Perm3.ofEquiv_toEquiv]
      exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp t_perm3_inv k.1 (List.mem_range.mpr k.2))
    exact Fin.ext (by rw [← hinv i, ← hinv j, heq]),
    by simp [Fintype.card_perm, Nat.factorial]⟩)

def liftPerm5 (q : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 7) where
  toFun i := if h : i.1 < 5 then ⟨(q ⟨i.1, h⟩).1, by omega⟩ else i
  invFun i := if h : i.1 < 5 then ⟨(q.symm ⟨i.1, h⟩).1, by omega⟩ else i
  left_inv i := by
    by_cases h : i.1 < 5
    · have h2 : (q ⟨i.1, h⟩).1 < 5 := (q ⟨i.1, h⟩).2
      simp only [h, h2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    · simp only [h, ↓reduceDIte]
  right_inv i := by
    by_cases h : i.1 < 5
    · have h2 : (q.symm ⟨i.1, h⟩).1 < 5 := (q.symm ⟨i.1, h⟩).2
      simp only [h, h2, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte]

def swap56 (sw : Bool) : Equiv.Perm (Fin 7) := if sw then Equiv.swap 5 6 else 1

def liftPerm3 (q : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 7) where
  toFun i := if h : i.1 < 3 then ⟨(q ⟨i.1, h⟩).1, by omega⟩ else i
  invFun i := if h : i.1 < 3 then ⟨(q.symm ⟨i.1, h⟩).1, by omega⟩ else i
  left_inv i := by
    by_cases h : i.1 < 3
    · have h2 : (q ⟨i.1, h⟩).1 < 3 := (q ⟨i.1, h⟩).2
      simp only [h, h2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    · simp only [h, ↓reduceDIte]
  right_inv i := by
    by_cases h : i.1 < 3
    · have h2 : (q.symm ⟨i.1, h⟩).1 < 3 := (q.symm ⟨i.1, h⟩).2
      simp only [h, h2, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte]

lemma ofEquiv_liftPerm3_perm3 (qi : Fin 6) :
    Perm7.ofEquiv (liftPerm3 (perm3 qi)) = liftPerm3To7P (perm3P qi.1) := by
  dsimp only [Perm7.ofEquiv, liftPerm3, liftPerm3To7P, perm3]
  simp only [Equiv.coe_fn_mk, show (0 : Fin 7).1 < 3 by decide, show (1 : Fin 7).1 < 3 by decide,
    show (2 : Fin 7).1 < 3 by decide, show ¬(3 : Fin 7).1 < 3 by decide,
    show ¬(4 : Fin 7).1 < 3 by decide, show ¬(5 : Fin 7).1 < 3 by decide,
    show ¬(6 : Fin 7).1 < 3 by decide, ↓reduceDIte, Perm3.toEquiv_apply]
  rfl

lemma sum_perm7_eq_sum70 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 7) → M) :
    ∑ σ : Equiv.Perm (Fin 7), f σ = ∑ k : Fin 70, ∑ h : Fin 72, f (perm70 k * permH72 h) := by
  let g : Fin 70 × Fin 72 → Equiv.Perm (Fin 7) := fun x => perm70 x.1 * permH72 x.2
  have hinv : ∀ (k : Fin 70) (h : Fin 72),
      inv70K (Perm7.ofEquiv (g (k, h))) = k.1 ∧ inv70H (Perm7.ofEquiv (g (k, h))) = h.1 := by
    intro k h
    have h1 := List.all_eq_true.mp t_coset70_inv k.1 (List.mem_range.mpr k.2)
    have h2 := List.all_eq_true.mp h1 h.1 (List.mem_range.mpr h.2)
    simp only [Bool.and_eq_true, Nat.beq_eq] at h2
    have hof : Perm7.ofEquiv (g (k, h)) = (perm70P k.1).comp (permH72P h.1) := by
      dsimp only [g, perm70, permH72]
      rw [Perm7.ofEquiv_mul, Perm7.ofEquiv_toEquiv, Perm7.ofEquiv_toEquiv]
    rw [hof]; exact h2
  have hinj : Function.Injective g := by
    intro ⟨k1, h1⟩ ⟨k2, h2⟩ heq
    have hk : k1 = k2 := Fin.ext (by rw [← (hinv k1 h1).1, ← (hinv k2 h2).1, heq])
    have hh : h1 = h2 := Fin.ext (by rw [← (hinv k1 h1).2, ← (hinv k2 h2).2, heq])
    subst hk hh; rfl
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, by simp [Fintype.card_perm, Nat.factorial]⟩
  rw [← Fintype.sum_equiv (Equiv.ofBijective g hbij) (fun x => f (g x)) f (fun _ => rfl),
      Fintype.sum_prod_type]

lemma sum_perm7_eq_sum210 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 7) → M) :
    ∑ σ : Equiv.Perm (Fin 7), f σ = ∑ k : Fin 210, ∑ h : Fin 24, f (perm210 k * permH24 h) := by
  let g : Fin 210 × Fin 24 → Equiv.Perm (Fin 7) := fun x => perm210 x.1 * permH24 x.2
  have hinv : ∀ (k : Fin 210) (h : Fin 24),
      inv210K (Perm7.ofEquiv (g (k, h))) = k.1 ∧ inv210H (Perm7.ofEquiv (g (k, h))) = h.1 := by
    intro k h
    have h1 := List.all_eq_true.mp t_coset210_inv k.1 (List.mem_range.mpr k.2)
    have h2 := List.all_eq_true.mp h1 h.1 (List.mem_range.mpr h.2)
    simp only [Bool.and_eq_true, Nat.beq_eq] at h2
    have hof : Perm7.ofEquiv (g (k, h)) = (perm210P k.1).comp (permH24P h.1) := by
      dsimp only [g, perm210, permH24]
      rw [Perm7.ofEquiv_mul, Perm7.ofEquiv_toEquiv, Perm7.ofEquiv_toEquiv]
    rw [hof]; exact h2
  have hinj : Function.Injective g := by
    intro ⟨k1, h1⟩ ⟨k2, h2⟩ heq
    have hk : k1 = k2 := Fin.ext (by rw [← (hinv k1 h1).1, ← (hinv k2 h2).1, heq])
    have hh : h1 = h2 := Fin.ext (by rw [← (hinv k1 h1).2, ← (hinv k2 h2).2, heq])
    subst hk hh; rfl
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, by simp [Fintype.card_perm, Nat.factorial]⟩
  rw [← Fintype.sum_equiv (Equiv.ofBijective g hbij) (fun x => f (g x)) f (fun _ => rfl),
      Fintype.sum_prod_type]

lemma sum_perm7_eq_sum105 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 7) → M) :
    ∑ σ : Equiv.Perm (Fin 7), f σ =
      ∑ k : Fin 105, ∑ q : Equiv.Perm (Fin 3), ∑ h : Fin 8, f (perm105 k * liftPerm3 q * permH8 h) := by
  let g : Fin 105 × Fin 6 × Fin 8 → Equiv.Perm (Fin 7) :=
    fun x => perm105 x.1 * liftPerm3 (perm3 x.2.1) * permH8 x.2.2
  have hinv : ∀ (k : Fin 105) (qi : Fin 6) (h : Fin 8),
      inv105K (Perm7.ofEquiv (g (k, qi, h))) = k.1 ∧
      inv105Q3 (Perm7.ofEquiv (g (k, qi, h))) = qi.1 ∧
      inv105H8 (Perm7.ofEquiv (g (k, qi, h))) = h.1 := by
    intro k qi h
    have h1 := List.all_eq_true.mp t_coset105_inv k.1 (List.mem_range.mpr k.2)
    have h2 := List.all_eq_true.mp h1 qi.1 (List.mem_range.mpr qi.2)
    have h3 := List.all_eq_true.mp h2 h.1 (List.mem_range.mpr h.2)
    simp only [Bool.and_eq_true, Nat.beq_eq] at h3
    have hof : Perm7.ofEquiv (g (k, qi, h)) =
        ((perm105P k.1).comp (liftPerm3To7P (perm3P qi.1))).comp (permH8P h.1) := by
      dsimp only [g, perm105, permH8]
      rw [Perm7.ofEquiv_mul, Perm7.ofEquiv_mul, Perm7.ofEquiv_toEquiv,
          ofEquiv_liftPerm3_perm3, Perm7.ofEquiv_toEquiv]
    rw [hof]; exact ⟨h3.1.1, h3.1.2, h3.2⟩
  have hinj : Function.Injective g := by
    intro ⟨k1, q1, h1⟩ ⟨k2, q2, h2⟩ heq
    have hk : k1 = k2 := Fin.ext (by rw [← (hinv k1 q1 h1).1, ← (hinv k2 q2 h2).1, heq])
    have hq : q1 = q2 := Fin.ext (by rw [← (hinv k1 q1 h1).2.1, ← (hinv k2 q2 h2).2.1, heq])
    have hh : h1 = h2 := Fin.ext (by rw [← (hinv k1 q1 h1).2.2, ← (hinv k2 q2 h2).2.2, heq])
    subst hk hq hh; rfl
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, by simp [Fintype.card_perm, Nat.factorial]⟩
  rw [← Fintype.sum_equiv (Equiv.ofBijective g hbij) (fun x => f (g x)) f (fun _ => rfl),
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  exact Fintype.sum_equiv perm3Equiv _ _ fun _ => rfl

lemma sum_perm7_eq_sum21 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 7) → M) :
    ∑ σ : Equiv.Perm (Fin 7), f σ =
      ∑ k : Fin 21, ∑ q : Equiv.Perm (Fin 5), ∑ sw : Bool, f (perm21 k * liftPerm5 q * swap56 sw) := by
  let g : Fin 21 × Equiv.Perm (Fin 5) × Bool → Equiv.Perm (Fin 7) :=
    fun x => perm21 x.1 * liftPerm5 x.2.1 * swap56 x.2.2
  have hinj : Function.Injective g := by
    intro ⟨k1, q1, sw1⟩ ⟨k2, q2, sw2⟩ heq
    have hord : ∀ k : Fin 21, (perm21 k 5).1 < (perm21 k 6).1 ∧ pair7Idx (perm21 k 5).1 (perm21 k 6).1 = k.1 := fun k => by
      have ho := List.all_eq_true.mp t_perm21_inv k.1 (List.mem_range.mpr k.2)
      simp only [Bool.and_eq_true] at ho
      exact ⟨lt_of_blt ho.1, Nat.eq_of_beq_eq_true ho.2⟩
    have heval : ∀ (k : Fin 21) (q : Equiv.Perm (Fin 5)) (sw : Bool),
        (g (k, q, sw) 5, g (k, q, sw) 6) =
          if sw then (perm21 k 6, perm21 k 5) else (perm21 k 5, perm21 k 6) := fun k q sw => by
      cases sw
      · simp [g, swap56, liftPerm5]
      · simp [g, swap56, liftPerm5, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have h56 : (if sw1 then (perm21 k1 6, perm21 k1 5) else (perm21 k1 5, perm21 k1 6)) =
        (if sw2 then (perm21 k2 6, perm21 k2 5) else (perm21 k2 5, perm21 k2 6)) := by
      rw [← heval k1 q1 sw1, ← heval k2 q2 sw2, heq]
    have hsw : sw1 = sw2 := by
      have ho1 := (hord k1).1; have ho2 := (hord k2).1
      cases sw1 <;> cases sw2 <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h56
      · rfl
      · exfalso; have h1 := congrArg Fin.val h56.1; have h2 := congrArg Fin.val h56.2; omega
      · exfalso; have h1 := congrArg Fin.val h56.1; have h2 := congrArg Fin.val h56.2; omega
      · rfl
    subst hsw
    have hk : k1 = k2 := by
      have hp : perm21 k1 5 = perm21 k2 5 ∧ perm21 k1 6 = perm21 k2 6 := by
        cases sw1 <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h56
        · exact h56
        · exact ⟨h56.2, h56.1⟩
      exact Fin.ext (by rw [← (hord k1).2, ← (hord k2).2, hp.1, hp.2])
    subst hk
    have hlift : liftPerm5 q1 = liftPerm5 q2 := mul_left_cancel (mul_right_cancel heq)
    have hq : q1 = q2 := by
      ext i
      have hi := congrArg (fun σ => (σ ⟨i.1, by omega⟩).1) hlift
      simpa [liftPerm5, i.2] using hi
    subst hq; rfl
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, by simp [Fintype.card_perm, Nat.factorial]⟩
  rw [← Fintype.sum_equiv (Equiv.ofBijective g hbij) (fun x => f (g x)) f (fun _ => rfl),
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Fintype.sum_prod_type _

/-! ### `Root5` (`Fin 14`) and `Root3` (`Fin 3`) Canonicalization & Automorphism Orbits -/

lemma listNodupNat_sound : ∀ l : List Nat, listNodupNat l = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro h
    simp only [listNodupNat, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

def adjR5 (r : Root5) (i j : Fin 5) : Bool := adjR5N r i.1 j.1

lemma adjR5_symm (r : Root5) (i j : Fin 5) : adjR5 r i j = adjR5 r j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma adjR5_irrefl (r : Root5) (i : Fin 5) : adjR5 r i i = false := by
  fin_cases i <;> rfl

def permRoot5 (q : Equiv.Perm (Fin 5)) (r : Root5) : Root5 :=
  ⟨adjR5 r (q 0) (q 1), adjR5 r (q 0) (q 2), adjR5 r (q 0) (q 3), adjR5 r (q 0) (q 4),
   adjR5 r (q 1) (q 2), adjR5 r (q 1) (q 3), adjR5 r (q 1) (q 4),
   adjR5 r (q 2) (q 3), adjR5 r (q 2) (q 4), adjR5 r (q 3) (q 4)⟩

lemma permRoot5_eq_P (q : Equiv.Perm (Fin 5)) (r : Root5) :
    permRoot5 q r = permRoot5P (Perm5.ofEquiv q) r := rfl

lemma adjR5_permRoot5 (q : Equiv.Perm (Fin 5)) (r : Root5) (i j : Fin 5) :
    adjR5 (permRoot5 q r) i j = adjR5 r (q i) (q j) := by
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact adjR5_symm r _ _ | exact (adjR5_irrefl r _).symm

lemma permRoot5_mul (p q : Equiv.Perm (Fin 5)) (r : Root5) :
    permRoot5 p (permRoot5 q r) = permRoot5 (q * p) r := by
  apply Root5.ext <;> exact adjR5_permRoot5 q r _ _

lemma permRoot5_one (r : Root5) : permRoot5 1 r = r := by
  rcases r with ⟨a,b,c,d,e,f,g,h,i,j⟩; rfl

lemma isTFR5_of_isTF7 (g : Graph7) (h : isTF7 g = true) : isTFR5 (root5Of g) = true := by
  rcases g with ⟨e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56⟩
  simp only [isTF7, isTFR5, root5Of, Bool.and_eq_true] at h ⊢; tauto

def root5Target (b : Fin 14) : Root5 := root5TargetP b.1

lemma mkR5_packR5N (r : Root5) : mkR5 (packR5N r) = r := by
  rcases r with ⟨a,b,c,d,e,f,g,h,i,j⟩
  have hb := bit_pack10N a b c d e f g h i j
  dsimp only [mkR5, packR5N] at hb ⊢; simp [hb]

def canonR5Type (r : Root5) : Fin 14 :=
  let info := canonR5InfoP (packR5N r)
  if h : info.1 < 14 then ⟨info.1, h⟩ else ⟨0, by decide⟩

def canonR5Perm (r : Root5) : Equiv.Perm (Fin 5) :=
  let info := canonR5InfoP (packR5N r)
  if h : info.2 < 120 then perm5 ⟨info.2, h⟩ else 1

def autR5List (b : Fin 14) : List (Equiv.Perm (Fin 5)) :=
  (autR5IdxList b.1).attach.map fun ⟨qi, hmem⟩ =>
    perm5 ⟨qi, lt_of_blt
      (List.all_eq_true.mp (List.all_eq_true.mp t_r5_aut_bounds b.1 (List.mem_range.mpr b.2)) qi hmem)⟩

lemma canonR5_spec (r : Root5) (hr : isTFR5 r = true) :
    permRoot5 (canonR5Perm r) r = root5Target (canonR5Type r) := by
  have hm : packR5N r < 1024 := pack10N_lt _ _ _ _ _ _ _ _ _ _
  have hok := List.all_eq_true.mp t_r5_canon (packR5N r) (List.mem_range.mpr hm)
  rw [mkR5_packR5N] at hok
  simp only [hr, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨h1, h2⟩, heq⟩
  have h1' : (canonR5InfoP (packR5N r)).1 < 14 := lt_of_blt h1
  have h2' : (canonR5InfoP (packR5N r)).2 < 120 := lt_of_blt h2
  dsimp only [canonR5Perm, canonR5Type, root5Target]
  simp only [h1', h2', ↓reduceDIte]
  rw [permRoot5_eq_P, perm5, Perm5.ofEquiv_toEquiv]
  exact (Root5.eqb_eq_true_iff _ _).mp heq

lemma permRoot5_target_iff (c b : Fin 14) (π : Equiv.Perm (Fin 5)) :
    permRoot5 π (root5Target c) = root5Target b ↔ (c = b ∧ π ∈ autR5List b) := by
  obtain ⟨qi, rfl⟩ := perm5Equiv.surjective π
  have h1 := List.all_eq_true.mp t_r5_aut_char c.1 (List.mem_range.mpr c.2)
  have h2 := List.all_eq_true.mp h1 qi.1 (List.mem_range.mpr qi.2)
  have h3 := beqB_eq_true (List.all_eq_true.mp h2 b.1 (List.mem_range.mpr b.2))
  have hl : permRoot5 (perm5Equiv qi) (root5Target c) = root5Target b ↔
      (permRoot5P (perm5P qi.1) (root5TargetP c.1)).eqb (root5TargetP b.1) = true := by
    rw [Root5.eqb_eq_true_iff, permRoot5_eq_P]
    change permRoot5P (Perm5.ofEquiv (perm5 qi)) (root5TargetP c.1) = root5TargetP b.1 ↔ _
    dsimp only [perm5]; rw [Perm5.ofEquiv_toEquiv]
  rw [hl, h3, Bool.and_eq_true, Nat.beq_eq, List.elem_eq_mem, decide_eq_true_eq]
  constructor
  · rintro ⟨hcb, hmem⟩
    refine ⟨Fin.ext hcb, ?_⟩
    dsimp only [autR5List]; rw [List.mem_map]
    exact ⟨⟨qi.1, hmem⟩, List.mem_attach _ _, rfl⟩
  · rintro ⟨hcb, hmem⟩
    refine ⟨congrArg Fin.val hcb, ?_⟩
    dsimp only [autR5List] at hmem; rw [List.mem_map] at hmem
    rcases hmem with ⟨⟨qj, _⟩, _, heq⟩
    have hqj : (⟨qj, _⟩ : Fin 120) = qi := perm5Equiv.injective heq
    cases hqj; assumption

lemma permRoot5_aut_fix (b : Fin 14) (π : Equiv.Perm (Fin 5)) (hπ : π ∈ autR5List b) :
    permRoot5 π (root5Target b) = root5Target b :=
  (permRoot5_target_iff b b π).mpr ⟨rfl, hπ⟩

lemma filter_permRoot5_eq (r : Root5) (hr : isTFR5 r = true) (b : Fin 14) :
    (Finset.univ.filter fun q : Equiv.Perm (Fin 5) => permRoot5 q r = root5Target b) =
      if b = canonR5Type r then
        ((autR5List b).map fun π => canonR5Perm r * π).toFinset
      else ∅ := by
  ext q
  have hsp := canonR5_spec r hr
  have hiff : permRoot5 q r = root5Target b ↔
      canonR5Type r = b ∧ (canonR5Perm r)⁻¹ * q ∈ autR5List b := by
    rw [← permRoot5_target_iff (canonR5Type r) b ((canonR5Perm r)⁻¹ * q),
        ← hsp, permRoot5_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  by_cases hb : b = canonR5Type r
  · subst hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte,
      List.mem_toFinset, List.mem_map, hiff]
    constructor
    · intro hmem; exact ⟨(canonR5Perm r)⁻¹ * q, hmem, mul_inv_cancel_left _ _⟩
    · rintro ⟨π, hmem, rfl⟩; simpa using hmem
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb, ↓reduceIte, Finset.notMem_empty,
      iff_false, hiff]
    rintro ⟨hcb, _⟩; exact hb hcb.symm

lemma autR5List_nodup (b : Fin 14) : (autR5List b).Nodup := by
  have hnd := listNodupNat_sound _ (List.all_eq_true.mp t_r5_aut_nodup b.1 (List.mem_range.mpr b.2))
  dsimp only [autR5List]
  refine List.Nodup.map (fun ⟨a, _⟩ ⟨c, _⟩ heq => ?_) (List.nodup_attach.mpr hnd)
  have hfin : (⟨a, _⟩ : Fin 120) = ⟨c, _⟩ := perm5Equiv.injective heq
  exact Subtype.ext (congrArg Fin.val hfin)

lemma adj7_liftPerm5_eq_adjR5 (g : Graph7) (a b : Fin 5) :
    adj7 g ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = adjR5 (root5Of g) a b := by
  fin_cases a <;> fin_cases b <;> rfl

lemma root5Of_permGraph7_lift5 (q : Equiv.Perm (Fin 5)) (g : Graph7) :
    root5Of (permGraph7 (liftPerm5 q) g) = permRoot5 q (root5Of g) := by
  simp only [root5Of, permGraph7, permRoot5, liftPerm5]
  congr 1 <;> exact adj7_liftPerm5_eq_adjR5 g _ _

/-! #### `Root3` (`Fin 3`) -/

def adjR3 (r : Root3) (i j : Fin 3) : Bool := adjR3N r i.1 j.1

lemma adjR3_symm (r : Root3) (i j : Fin 3) : adjR3 r i j = adjR3 r j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma adjR3_irrefl (r : Root3) (i : Fin 3) : adjR3 r i i = false := by
  fin_cases i <;> rfl

def permRoot3 (q : Equiv.Perm (Fin 3)) (r : Root3) : Root3 :=
  ⟨adjR3 r (q 0) (q 1), adjR3 r (q 0) (q 2), adjR3 r (q 1) (q 2)⟩

lemma permRoot3_eq_P (q : Equiv.Perm (Fin 3)) (r : Root3) :
    permRoot3 q r = permRoot3P (Perm3.ofEquiv q) r := rfl

lemma adjR3_permRoot3 (q : Equiv.Perm (Fin 3)) (r : Root3) (i j : Fin 3) :
    adjR3 (permRoot3 q r) i j = adjR3 r (q i) (q j) := by
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact adjR3_symm r _ _ | exact (adjR3_irrefl r _).symm

lemma permRoot3_mul (p q : Equiv.Perm (Fin 3)) (r : Root3) :
    permRoot3 p (permRoot3 q r) = permRoot3 (q * p) r := by
  apply Root3.ext <;> exact adjR3_permRoot3 q r _ _

lemma permRoot3_one (r : Root3) : permRoot3 1 r = r := by
  rcases r with ⟨a,b,c⟩; rfl

lemma isTFR3_of_isTF7 (g : Graph7) (h : isTF7 g = true) : isTFR3 (root3Of g) = true := by
  rcases g with ⟨e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56⟩
  simp only [isTF7, isTFR3, root3Of, Bool.and_eq_true] at h ⊢; tauto

def root3Target (b : Fin 3) : Root3 := root3TargetP b.1

lemma mkR3_packR3N (r : Root3) : mkR3 (packR3N r) = r := by
  rcases r with ⟨a,b,c⟩
  have hb := bit_mask3N a b c
  dsimp only [mkR3, packR3N] at hb ⊢; simp [hb]

def canonR3Type (r : Root3) : Fin 3 :=
  let info := canonR3InfoP (packR3N r)
  if h : info.1 < 3 then ⟨info.1, h⟩ else ⟨0, by decide⟩

def canonR3Perm (r : Root3) : Equiv.Perm (Fin 3) :=
  let info := canonR3InfoP (packR3N r)
  if h : info.2 < 6 then perm3 ⟨info.2, h⟩ else 1

def autR3List (b : Fin 3) : List (Equiv.Perm (Fin 3)) :=
  (autR3IdxList b.1).attach.map fun ⟨qi, hmem⟩ =>
    perm3 ⟨qi, lt_of_blt
      (List.all_eq_true.mp (List.all_eq_true.mp t_r3_aut_bounds b.1 (List.mem_range.mpr b.2)) qi hmem)⟩

lemma canonR3_spec (r : Root3) (hr : isTFR3 r = true) :
    permRoot3 (canonR3Perm r) r = root3Target (canonR3Type r) := by
  have hm : packR3N r < 8 := mask3N_lt _ _ _
  have hok := List.all_eq_true.mp t_r3_canon (packR3N r) (List.mem_range.mpr hm)
  rw [mkR3_packR3N] at hok
  simp only [hr, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨h1, h2⟩, heq⟩
  have h1' : (canonR3InfoP (packR3N r)).1 < 3 := lt_of_blt h1
  have h2' : (canonR3InfoP (packR3N r)).2 < 6 := lt_of_blt h2
  dsimp only [canonR3Perm, canonR3Type, root3Target]
  simp only [h1', h2', ↓reduceDIte]
  rw [permRoot3_eq_P, perm3, Perm3.ofEquiv_toEquiv]
  exact (Root3.eqb_eq_true_iff _ _).mp heq

lemma permRoot3_target_iff (c b : Fin 3) (π : Equiv.Perm (Fin 3)) :
    permRoot3 π (root3Target c) = root3Target b ↔ (c = b ∧ π ∈ autR3List b) := by
  obtain ⟨qi, rfl⟩ := perm3Equiv.surjective π
  have h1 := List.all_eq_true.mp t_r3_aut_char c.1 (List.mem_range.mpr c.2)
  have h2 := List.all_eq_true.mp h1 qi.1 (List.mem_range.mpr qi.2)
  have h3 := beqB_eq_true (List.all_eq_true.mp h2 b.1 (List.mem_range.mpr b.2))
  have hl : permRoot3 (perm3Equiv qi) (root3Target c) = root3Target b ↔
      (permRoot3P (perm3P qi.1) (root3TargetP c.1)).eqb (root3TargetP b.1) = true := by
    rw [Root3.eqb_eq_true_iff, permRoot3_eq_P]
    change permRoot3P (Perm3.ofEquiv (perm3 qi)) (root3TargetP c.1) = root3TargetP b.1 ↔ _
    dsimp only [perm3]; rw [Perm3.ofEquiv_toEquiv]
  rw [hl, h3, Bool.and_eq_true, Nat.beq_eq, List.elem_eq_mem, decide_eq_true_eq]
  constructor
  · rintro ⟨hcb, hmem⟩
    refine ⟨Fin.ext hcb, ?_⟩
    dsimp only [autR3List]; rw [List.mem_map]
    exact ⟨⟨qi.1, hmem⟩, List.mem_attach _ _, rfl⟩
  · rintro ⟨hcb, hmem⟩
    refine ⟨congrArg Fin.val hcb, ?_⟩
    dsimp only [autR3List] at hmem; rw [List.mem_map] at hmem
    rcases hmem with ⟨⟨qj, _⟩, _, heq⟩
    have hqj : (⟨qj, _⟩ : Fin 6) = qi := perm3Equiv.injective heq
    cases hqj; assumption

lemma permRoot3_aut_fix (b : Fin 3) (π : Equiv.Perm (Fin 3)) (hπ : π ∈ autR3List b) :
    permRoot3 π (root3Target b) = root3Target b :=
  (permRoot3_target_iff b b π).mpr ⟨rfl, hπ⟩

lemma filter_permRoot3_eq (r : Root3) (hr : isTFR3 r = true) (b : Fin 3) :
    (Finset.univ.filter fun q : Equiv.Perm (Fin 3) => permRoot3 q r = root3Target b) =
      if b = canonR3Type r then
        ((autR3List b).map fun π => canonR3Perm r * π).toFinset
      else ∅ := by
  ext q
  have hsp := canonR3_spec r hr
  have hiff : permRoot3 q r = root3Target b ↔
      canonR3Type r = b ∧ (canonR3Perm r)⁻¹ * q ∈ autR3List b := by
    rw [← permRoot3_target_iff (canonR3Type r) b ((canonR3Perm r)⁻¹ * q),
        ← hsp, permRoot3_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  by_cases hb : b = canonR3Type r
  · subst hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte,
      List.mem_toFinset, List.mem_map, hiff]
    constructor
    · intro hmem; exact ⟨(canonR3Perm r)⁻¹ * q, hmem, mul_inv_cancel_left _ _⟩
    · rintro ⟨π, hmem, rfl⟩; simpa using hmem
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb, ↓reduceIte, Finset.notMem_empty,
      iff_false, hiff]
    rintro ⟨hcb, _⟩; exact hb hcb.symm

lemma autR3List_nodup (b : Fin 3) : (autR3List b).Nodup := by
  have hnd := listNodupNat_sound _ (List.all_eq_true.mp t_r3_aut_nodup b.1 (List.mem_range.mpr b.2))
  dsimp only [autR3List]
  refine List.Nodup.map (fun ⟨a, _⟩ ⟨c, _⟩ heq => ?_) (List.nodup_attach.mpr hnd)
  have hfin : (⟨a, _⟩ : Fin 6) = ⟨c, _⟩ := perm3Equiv.injective heq
  exact Subtype.ext (congrArg Fin.val hfin)

lemma adj7_liftPerm3_eq_adjR3 (g : Graph7) (a b : Fin 3) :
    adj7 g ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = adjR3 (root3Of g) a b := by
  fin_cases a <;> fin_cases b <;> rfl

lemma root3Of_permGraph7_lift3 (q : Equiv.Perm (Fin 3)) (g : Graph7) :
    root3Of (permGraph7 (liftPerm3 q) g) = permRoot3 q (root3Of g) := by
  simp only [root3Of, permGraph7, permRoot3, liftPerm3]
  congr 1 <;> exact adj7_liftPerm3_eq_adjR3 g _ _

end

end Erdos128Flag7
