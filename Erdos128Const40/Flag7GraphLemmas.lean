module

public import Erdos128Const40.Erdos128Base
public import Erdos128Const40.Flag7Defs

@[expose] public section

namespace Erdos128Flag7

open Erdos128

/-- Scale any fractional `n/2`-weighting `y : V → [0, 1]` down by `2 * ⌊n/2⌋ / n ≤ 1` to obtain an
actual `⌊n/2⌋`-element subset `S` with `2 * e(G[S]) ≤ y^T A y` (exact for BOTH even and odd `n ≥ 1`,
zero `O(1/n)` error). -/
lemma exists_half_two_mul_edges_le_weighted_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (y : V → ℚ) (hy : ∀ v, 0 ≤ y v ∧ y v ≤ 1)
    (hsum : ∑ v : V, y v = (Fintype.card V : ℚ) / 2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0 := by
  set n := Fintype.card V
  set k := n / 2
  set s : ℚ := (2 * (k : ℚ)) / (n : ℚ)
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have h2k_le : (2 * (k : ℚ)) ≤ (n : ℚ) := by exact_mod_cast (by omega : 2 * k ≤ n)
  have hs_nn : 0 ≤ s := div_nonneg (by positivity) (le_of_lt hn_pos)
  have hs_le : s ≤ 1 := (div_le_one hn_pos).mpr h2k_le
  let x : V → ℚ := fun v => s * y v
  have hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := fun v =>
    ⟨mul_nonneg hs_nn (hy v).1,
      calc s * y v ≤ 1 * 1 := mul_le_mul hs_le (hy v).2 (hy v).1 zero_le_one
        _ = 1 := one_mul 1⟩
  have hx_sum : ∑ v : V, x v = (k : ℚ) := by
    dsimp only [x]
    rw [← Finset.mul_sum, hsum]
    dsimp only [s]
    field_simp [ne_of_gt hn_pos]
  obtain ⟨S, hScard, hSle⟩ := exists_finset_card_two_mul_edges_le_weighted G x (fun v => (hx v).1) (fun v => (hx v).2) hx_sum
  push_cast at hSle
  refine ⟨S, hScard, le_trans hSle ?_⟩
  have hfactor : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
      (s * s) * (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : G.Adj u v
    · simp [h, x]; ring
    · simp [h]
  have hquad_nn : 0 ≤ ∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
      by_cases h : G.Adj u v
      · simp [h]; exact mul_nonneg (hy u).1 (hy v).1
      · simp [h]
  have hs2_le : s * s ≤ 1 := by nlinarith
  rw [hfactor]
  nlinarith

/-- Uniform `1/2` weighting gives `4 * c * n^2 ≤ E` for any lower bound `c` on `⌊n/2⌋`-subgraphs. -/
lemma four_mul_le_edge_density {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V) {c : ℚ}
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      c * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ)) :
    4 * c * (Fintype.card V : ℚ) ^ 2 ≤ (G.edgeSet.ncard : ℚ) := by
  obtain ⟨S, hScard, hSle⟩ := exists_half_two_mul_edges_le_weighted_half G hn (fun _ => (1 / 2 : ℚ))
    (fun _ => ⟨by norm_num, by norm_num⟩) (by simp; ring)
  have h2E : (∑ u : V, ∑ v : V, if G.Adj u v then (1 / 2 : ℚ) * (1 / 2 : ℚ) else 0) =
      (G.edgeSet.ncard : ℚ) / 2 := by
    have htw : (2 * G.edgeSet.ncard : ℚ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℚ) else 0 := by
      have h1 := twice_edgeSet_ncard G
      have h2 : ∑ u : V, ((Finset.univ.filter (G.Adj u)).card : ℚ) =
          ∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_filter]; push_cast; rfl
      rw [← h2]; exact_mod_cast h1
    have hmul : (∑ u : V, ∑ v : V, if G.Adj u v then (1 / 2 : ℚ) * (1 / 2 : ℚ) else 0) =
        (1 / 4 : ℚ) * (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℚ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by by_cases h : G.Adj u v <;> simp [h]; norm_num
    rw [hmul, ← htw]; ring
  have hSc := hmin S hScard
  linarith

/-- Pure rational cut-combination lemma (`S_B + (3 - 4u) S_A`). -/
lemma arith_cut_combine {u c p eU eUW eW : ℚ}
    (_hu0 : 0 ≤ u) (hu1 : 2 * u ≤ 1) (htot : eU + eUW + eW = p)
    (hA : 4 * (1 - u) ^ 2 * c ≤ eW)
    (hB : 4 * (1 - u) ^ 2 * c ≤ 4 * (1 - u) ^ 2 * eU + 2 * (1 - 2 * u) * (1 - u) * eUW + (1 - 2 * u) ^ 2 * eW) :
    8 * (1 - u) ^ 2 * c + eUW ≤ 2 * (1 - u) * p := by
  have h1u : 0 < 1 - u := by linarith
  have h34 : 0 ≤ 3 - 4 * u := by linarith
  have hA' : (3 - 4 * u) * (4 * (1 - u) ^ 2 * c) ≤ (3 - 4 * u) * eW :=
    mul_le_mul_of_nonneg_left hA h34
  have hsum : 4 * (1 - u) ^ 2 * (4 * (1 - u) * c) ≤
      4 * (1 - u) ^ 2 * (eU + eW) + 2 * (1 - 2 * u) * (1 - u) * eUW := by
    have hl : 4 * (1 - u) ^ 2 * c + (3 - 4 * u) * (4 * (1 - u) ^ 2 * c) =
        4 * (1 - u) ^ 2 * (4 * (1 - u) * c) := by ring
    have hr : (4 * (1 - u) ^ 2 * eU + 2 * (1 - 2 * u) * (1 - u) * eUW + (1 - 2 * u) ^ 2 * eW) +
        (3 - 4 * u) * eW =
        4 * (1 - u) ^ 2 * (eU + eW) + 2 * (1 - 2 * u) * (1 - u) * eUW := by ring
    linarith
  have hmul : (2 * (1 - u)) * (8 * (1 - u) ^ 2 * c + eUW) ≤ (2 * (1 - u)) * (2 * (1 - u) * p) := by
    have h1 : (2 * (1 - u)) * (8 * (1 - u) ^ 2 * c + eUW) =
        4 * (1 - u) ^ 2 * (4 * (1 - u) * c) + 2 * (1 - u) * eUW := by ring
    have h2 : (2 * (1 - u)) * (2 * (1 - u) * p) =
        4 * (1 - u) ^ 2 * (eU + eW) + 4 * (1 - u) ^ 2 * eUW := by rw [← htot]; ring
    have h3 : 4 * (1 - u) ^ 2 * eUW - 2 * (1 - u) * eUW = 2 * (1 - 2 * u) * (1 - u) * eUW := by ring
    linarith
  exact le_of_mul_le_mul_left hmul (by linarith)

/-- Pure rational polynomialization of `8 * max(u, 1-u)^2 * c + eUW ≤ 2 * max(u, 1-u) * p`. -/
lemma arith_cut_poly {u c p pmax al eUW : ℚ}
    (hal : 0 < al) (h4c : 4 * c ≤ p) (hpmax : p ≤ pmax)
    (hcut : (2 * u ≤ 1 ∧ 8 * (1 - u) ^ 2 * c + eUW ≤ 2 * (1 - u) * p) ∨
            (1 ≤ 2 * u ∧ 8 * u ^ 2 * c + eUW ≤ 2 * u * p)) :
    c * ((2 + 2 * al) + (2 + 2 / al) * (2 * u - 1) ^ 2) ≤
      p - eUW + (al / 2 + (2 * u - 1) ^ 2 / (2 * al)) * pmax := by
  have hmain : ∀ s : ℚ, 0 ≤ s → s ^ 2 = (2 * u - 1) ^ 2 →
      2 * (1 + s ^ 2) * c - p + eUW ≤ s * (p - 4 * c) →
      c * ((2 + 2 * al) + (2 + 2 / al) * (2 * u - 1) ^ 2) ≤
        p - eUW + (al / 2 + (2 * u - 1) ^ 2 / (2 * al)) * pmax := by
    intro s hs hsq hle
    have h1 : s * (p - 4 * c) ≤ s * (pmax - 4 * c) :=
      mul_le_mul_of_nonneg_left (by linarith) hs
    have h2 : s ≤ al / 2 + s ^ 2 / (2 * al) := by
      have hnn : 0 ≤ (s - al) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ (s - al) ^ 2 / (2 * al) := div_nonneg hnn (by linarith)
      have hid : (s - al) ^ 2 / (2 * al) = al / 2 + s ^ 2 / (2 * al) - s := by
        field_simp [ne_of_gt hal]; ring
      linarith
    have h3 : s * (pmax - 4 * c) ≤ (al / 2 + s ^ 2 / (2 * al)) * (pmax - 4 * c) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    rw [hsq] at hle h3
    have halg : c * ((2 + 2 * al) + (2 + 2 / al) * (2 * u - 1) ^ 2) -
        (p - eUW + (al / 2 + (2 * u - 1) ^ 2 / (2 * al)) * pmax) =
        (2 * (1 + (2 * u - 1) ^ 2) * c - p + eUW) -
          (al / 2 + (2 * u - 1) ^ 2 / (2 * al)) * (pmax - 4 * c) := by
      field_simp [ne_of_gt hal]; ring
    linarith
  rcases hcut with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine hmain (1 - 2 * u) (by linarith) (by ring) ?_
    have : 8 * (1 - u) ^ 2 = 2 * (1 + (1 - 2 * u) ^ 2) + 4 * (1 - 2 * u) := by ring
    have : 2 * (1 - u) = 1 + (1 - 2 * u) := by ring
    linarith
  · refine hmain (2 * u - 1) (by linarith) (by ring) ?_
    have : 8 * u ^ 2 = 2 * (1 + (2 * u - 1) ^ 2) + 4 * (2 * u - 1) := by ring
    have : 2 * u = 1 + (2 * u - 1) := by ring
    linarith

/-- Helper: quadratic form `∑ u, ∑ v, if G.Adj u v then y u * y v else 0` for a 2-valued function
constant `a` on `U` and `b` on `W = univ \ U`. -/
lemma quad_two_part {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (a b : ℚ) :
    let W := Finset.univ \ U
    let e2U : ℕ := ∑ u ∈ U, (U.filter (G.Adj u)).card
    let eUW : ℕ := ∑ u ∈ U, (W.filter (G.Adj u)).card
    let e2W : ℕ := ∑ u ∈ W, (W.filter (G.Adj u)).card
    (∑ u : V, ∑ v : V, if G.Adj u v then (if u ∈ U then a else b) * (if v ∈ U then a else b) else 0) =
      a * a * (e2U : ℚ) + 2 * a * b * (eUW : ℚ) + b * b * (e2W : ℚ) := by
  intro W e2U eUW e2W
  have hd : Disjoint U W := Finset.sdiff_disjoint.symm
  have hu : U ∪ W = Finset.univ := by ext x; simp [W]
  have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then (if u ∈ U then a else b) * (if v ∈ U then a else b) else 0) =
      (if u ∈ U then a else b) * (a * ((U.filter (G.Adj u)).card : ℚ) + b * ((W.filter (G.Adj u)).card : ℚ)) := by
    intro u
    have hsplit : ∑ v : V, (if G.Adj u v then (if u ∈ U then a else b) * (if v ∈ U then a else b) else 0) =
        ∑ v ∈ U ∪ W, (if G.Adj u v then (if u ∈ U then a else b) * (if v ∈ U then a else b) else 0) := by
      rw [hu]
    rw [hsplit, Finset.sum_union hd]
    have hU : ∑ v ∈ U, (if G.Adj u v then (if u ∈ U then a else b) * (if v ∈ U then a else b) else 0) =
        (if u ∈ U then a else b) * (a * ((U.filter (G.Adj u)).card : ℚ)) := by
      rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => by by_cases h : G.Adj u v <;> simp [h, hv]
    have hW : ∑ v ∈ W, (if G.Adj u v then (if u ∈ U then a else b) * (if v ∈ U then a else b) else 0) =
        (if u ∈ U then a else b) * (b * ((W.filter (G.Adj u)).card : ℚ)) := by
      rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => by
        have hnotU : v ∉ U := (Finset.mem_sdiff.mp hv).2
        by_cases h : G.Adj u v <;> simp [h, hnotU]
    rw [hU, hW]; ring
  simp_rw [hinner]
  have houter : ∑ u : V, (if u ∈ U then a else b) * (a * ((U.filter (G.Adj u)).card : ℚ) + b * ((W.filter (G.Adj u)).card : ℚ)) =
      ∑ u ∈ U ∪ W, (if u ∈ U then a else b) * (a * ((U.filter (G.Adj u)).card : ℚ) + b * ((W.filter (G.Adj u)).card : ℚ)) := by
    rw [hu]
  rw [houter, Finset.sum_union hd]
  have hU_out : ∑ u ∈ U, (if u ∈ U then a else b) * (a * ((U.filter (G.Adj u)).card : ℚ) + b * ((W.filter (G.Adj u)).card : ℚ)) =
      a * a * (e2U : ℚ) + a * b * (eUW : ℚ) := by
    dsimp only [e2U, eUW]; push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu' => by simp [hu']; ring
  have hW_out : ∑ u ∈ W, (if u ∈ U then a else b) * (a * ((U.filter (G.Adj u)).card : ℚ) + b * ((W.filter (G.Adj u)).card : ℚ)) =
      a * b * (eUW : ℚ) + b * b * (e2W : ℚ) := by
    have hcomm : (∑ u ∈ W, (U.filter (G.Adj u)).card) = eUW := (sum_filter_adj_comm G U W).symm
    rw [← hcomm]; dsimp only [e2W]; push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu' => by
      have hnotU : u ∉ U := (Finset.mem_sdiff.mp hu').2
      simp [hnotU]; ring
  rw [hU_out, hW_out]; ring

/-- Edge total decomposition across `(U, univ \ U)`. -/
lemma twice_edges_two_part {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    let W := Finset.univ \ U
    (∑ u ∈ U, (U.filter (G.Adj u)).card) + 2 * (∑ u ∈ U, (W.filter (G.Adj u)).card) +
      (∑ u ∈ W, (W.filter (G.Adj u)).card) = 2 * G.edgeSet.ncard := by
  intro W
  have hd : Disjoint U W := Finset.sdiff_disjoint.symm
  have hu : U ∪ W = Finset.univ := by ext x; simp [W]
  rw [twice_edgeSet_ncard G]
  have hdeg : ∀ u : V, (Finset.univ.filter (G.Adj u)).card =
      (U.filter (G.Adj u)).card + (W.filter (G.Adj u)).card := by
    intro u
    have hf : Finset.univ.filter (G.Adj u) = U.filter (G.Adj u) ∪ W.filter (G.Adj u) := by
      ext x; simp [W]; tauto
    rw [hf, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd)]
  have hsum : ∑ u : V, (Finset.univ.filter (G.Adj u)).card =
      ∑ u ∈ U ∪ W, (Finset.univ.filter (G.Adj u)).card := by rw [hu]
  rw [hsum, Finset.sum_union hd]
  simp_rw [hdeg, Finset.sum_add_distrib]
  rw [sum_filter_adj_comm G W U]
  omega

/-- Fundamental two-part fractional-half bounds (`Weighting A` and `Weighting B`) when `2 * |U| ≤ n`. -/
lemma two_part_bounds_of_le_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V) {c : ℚ}
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      c * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (U : Finset V) (hU : 2 * U.card ≤ Fintype.card V) :
    let n : ℚ := Fintype.card V
    let W := Finset.univ \ U
    let u : ℚ := (U.card : ℚ) / n
    let p : ℚ := (G.edgeSet.ncard : ℚ) / n ^ 2
    let eU : ℚ := ((∑ x ∈ U, (U.filter (G.Adj x)).card : ℕ) : ℚ) / (2 * n ^ 2)
    let eUW : ℚ := ((∑ x ∈ U, (W.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    let eW : ℚ := ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ) / (2 * n ^ 2)
    eU + eUW + eW = p ∧
    4 * (1 - u) ^ 2 * c ≤ eW ∧
    4 * (1 - u) ^ 2 * c ≤ 4 * (1 - u) ^ 2 * eU + 2 * (1 - 2 * u) * (1 - u) * eUW + (1 - 2 * u) ^ 2 * eW := by
  intro n W u p eU eUW eW
  have hWcard : W.card = Fintype.card V - U.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hn_pos : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  have hW_pos : (0 : ℚ) < (W.card : ℚ) := by
    have : 0 < W.card := by omega
    exact_mod_cast this
  have hW_eq : (W.card : ℚ) = n * (1 - u) := by
    have : (W.card : ℚ) = n - (U.card : ℚ) := by rw [hWcard, Nat.cast_sub (by omega)]
    rw [this]; dsimp only [u]; field_simp [ne_of_gt hn_pos]
  let bA : ℚ := n / (2 * (W.card : ℚ))
  have hbA0 : 0 ≤ bA := div_nonneg (le_of_lt hn_pos) (by linarith)
  have hbA1 : bA ≤ 1 := by
    dsimp only [bA]; rw [div_le_one (by linarith)]
    have : Fintype.card V ≤ 2 * W.card := by omega
    dsimp only [n]; exact_mod_cast this
  have hsumA : ∑ v : V, (if v ∈ U then (0 : ℚ) else bA) = n / 2 := by
    have hd : Disjoint U W := Finset.sdiff_disjoint.symm
    have hu_eq : U ∪ W = Finset.univ := by ext x; simp [W]
    have hs : ∑ v : V, (if v ∈ U then (0 : ℚ) else bA) = ∑ v ∈ U ∪ W, (if v ∈ U then (0 : ℚ) else bA) := by rw [hu_eq]
    rw [hs, Finset.sum_union hd]
    have h1 : ∑ v ∈ U, (if v ∈ U then (0 : ℚ) else bA) = 0 := Finset.sum_eq_zero fun v hv => by simp [hv]
    have h2 : ∑ v ∈ W, (if v ∈ U then (0 : ℚ) else bA) = (W.card : ℚ) * bA := by
      calc ∑ v ∈ W, (if v ∈ U then (0 : ℚ) else bA)
          = ∑ _v ∈ W, bA := Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_sdiff.mp hv).2]
        _ = (W.card : ℚ) * bA := by simp
    rw [h1, zero_add, h2]; dsimp only [bA]; field_simp [ne_of_gt hW_pos]
  obtain ⟨SA, hSAcard, hSAle⟩ := exists_half_two_mul_edges_le_weighted_half G hn
    (fun v => if v ∈ U then (0 : ℚ) else bA)
    (fun v => by by_cases hv : v ∈ U <;> simp [hv, hbA0, hbA1]) hsumA
  rw [quad_two_part G U 0 bA] at hSAle
  let bB : ℚ := (n / 2 - (U.card : ℚ)) / (W.card : ℚ)
  have hbB0 : 0 ≤ bB := div_nonneg (by
    have : (2 * U.card : ℚ) ≤ n := by dsimp only [n]; exact_mod_cast hU
    linarith) (le_of_lt hW_pos)
  have hbB1 : bB ≤ 1 := by
    dsimp only [bB]; rw [div_le_one hW_pos, hW_eq]
    dsimp only [u]; field_simp [ne_of_gt hn_pos]; linarith
  have hsumB : ∑ v : V, (if v ∈ U then (1 : ℚ) else bB) = n / 2 := by
    have hd : Disjoint U W := Finset.sdiff_disjoint.symm
    have hu_eq : U ∪ W = Finset.univ := by ext x; simp [W]
    have hs : ∑ v : V, (if v ∈ U then (1 : ℚ) else bB) = ∑ v ∈ U ∪ W, (if v ∈ U then (1 : ℚ) else bB) := by rw [hu_eq]
    rw [hs, Finset.sum_union hd]
    have h1 : ∑ v ∈ U, (if v ∈ U then (1 : ℚ) else bB) = (U.card : ℚ) := by
      calc ∑ v ∈ U, (if v ∈ U then (1 : ℚ) else bB) = ∑ _v ∈ U, (1 : ℚ) :=
            Finset.sum_congr rfl fun v hv => by simp [hv]
        _ = (U.card : ℚ) := by simp
    have h2 : ∑ v ∈ W, (if v ∈ U then (1 : ℚ) else bB) = (W.card : ℚ) * bB := by
      calc ∑ v ∈ W, (if v ∈ U then (1 : ℚ) else bB) = ∑ _v ∈ W, bB :=
            Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_sdiff.mp hv).2]
        _ = (W.card : ℚ) * bB := by simp
    rw [h1, h2]; dsimp only [bB]; field_simp [ne_of_gt hW_pos]; ring
  obtain ⟨SB, hSBcard, hSBle⟩ := exists_half_two_mul_edges_le_weighted_half G hn
    (fun v => if v ∈ U then (1 : ℚ) else bB)
    (fun v => by by_cases hv : v ∈ U <;> simp [hv, hbB0, hbB1]) hsumB
  rw [quad_two_part G U 1 bB] at hSBle
  have htot : eU + eUW + eW = p := by
    have h2 := twice_edges_two_part G U
    have h2q : ((∑ x ∈ U, (U.filter (G.Adj x)).card : ℕ) : ℚ) +
        2 * ((∑ x ∈ U, (W.filter (G.Adj x)).card : ℕ) : ℚ) +
        ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ) = 2 * (G.edgeSet.ncard : ℚ) := by
      exact_mod_cast h2
    dsimp only [eU, eUW, eW, p]
    field_simp [ne_of_gt hn_pos]; linarith
  have hu1 : 2 * u ≤ 1 := by
    dsimp only [u, n]; rw [← mul_div_assoc, div_le_one (by dsimp only [n] at hn_pos; exact hn_pos)]; exact_mod_cast hU
  have h1u_pos : 0 < 1 - u := by linarith
  have hbA_eq : bA = 1 / (2 * (1 - u)) := by
    dsimp only [bA]; rw [hW_eq]; field_simp [ne_of_gt hn_pos, ne_of_gt h1u_pos]
  have hbB_eq : bB = (1 - 2 * u) / (2 * (1 - u)) := by
    dsimp only [bB]; rw [hW_eq]; dsimp only [u]
    field_simp [ne_of_gt hn_pos, ne_of_gt h1u_pos]
  have hdiv2 : ∀ x : ℚ, x = 2 * n ^ 2 * (x / (2 * n ^ 2)) := fun x => by
    rw [mul_div_cancel₀ _ (by positivity)]
  have hdiv1 : ∀ x : ℚ, x = n ^ 2 * (x / n ^ 2) := fun x => by
    rw [mul_div_cancel₀ _ (by positivity)]
  have hA_fin : 4 * (1 - u) ^ 2 * c ≤ eW := by
    have hSAc := hmin SA hSAcard
    have h1 : 2 * (c * n ^ 2) ≤ bA * bA * ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ) := by linarith
    rw [hbA_eq, hdiv2 ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ)] at h1
    change 2 * (c * n ^ 2) ≤ 1 / (2 * (1 - u)) * (1 / (2 * (1 - u))) * (2 * n ^ 2 * eW) at h1
    have h3 : (2 * n ^ 2) * (4 * (1 - u) ^ 2 * c) ≤ (2 * n ^ 2) * eW := by
      have hm := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ 4 * (1 - u) ^ 2 by positivity)
      have hne : (2 * (1 - u) : ℚ) ≠ 0 := by linarith
      have hr : 4 * (1 - u) ^ 2 * (1 / (2 * (1 - u)) * (1 / (2 * (1 - u))) * (2 * n ^ 2 * eW)) = 2 * n ^ 2 * eW := by
        have hsq : 4 * (1 - u) ^ 2 = (2 * (1 - u)) * (2 * (1 - u)) := by ring
        rw [hsq]; field_simp [hne]
      linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hB_fin : 4 * (1 - u) ^ 2 * c ≤
      4 * (1 - u) ^ 2 * eU + 2 * (1 - 2 * u) * (1 - u) * eUW + (1 - 2 * u) ^ 2 * eW := by
    have hSBc := hmin SB hSBcard
    have h1 : 2 * (c * n ^ 2) ≤
        ((∑ x ∈ U, (U.filter (G.Adj x)).card : ℕ) : ℚ) +
        2 * bB * ((∑ x ∈ U, (W.filter (G.Adj x)).card : ℕ) : ℚ) +
        bB * bB * ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ) := by linarith
    rw [hbB_eq,
        hdiv2 ((∑ x ∈ U, (U.filter (G.Adj x)).card : ℕ) : ℚ),
        hdiv1 ((∑ x ∈ U, (W.filter (G.Adj x)).card : ℕ) : ℚ),
        hdiv2 ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ)] at h1
    change 2 * (c * n ^ 2) ≤ 2 * n ^ 2 * eU +
        2 * ((1 - 2 * u) / (2 * (1 - u))) * (n ^ 2 * eUW) +
        (1 - 2 * u) / (2 * (1 - u)) * ((1 - 2 * u) / (2 * (1 - u))) * (2 * n ^ 2 * eW) at h1
    have hm := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ 4 * (1 - u) ^ 2 by positivity)
    have h3 : (2 * n ^ 2) * (4 * (1 - u) ^ 2 * c) ≤
        (2 * n ^ 2) * (4 * (1 - u) ^ 2 * eU + 2 * (1 - 2 * u) * (1 - u) * eUW + (1 - 2 * u) ^ 2 * eW) := by
      have hne : (1 - u : ℚ) ≠ 0 := ne_of_gt h1u_pos
      have hr : 4 * (1 - u) ^ 2 * (2 * n ^ 2 * eU + 2 * ((1 - 2 * u) / (2 * (1 - u))) * (n ^ 2 * eUW) +
          (1 - 2 * u) / (2 * (1 - u)) * ((1 - 2 * u) / (2 * (1 - u))) * (2 * n ^ 2 * eW)) =
          2 * n ^ 2 * (4 * (1 - u) ^ 2 * eU + 2 * (1 - 2 * u) * (1 - u) * eUW + (1 - 2 * u) ^ 2 * eW) := by
        field_simp [hne]; ring
      linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  exact ⟨htot, hA_fin, hB_fin⟩

/-- Exact finite-`n` cut bound when `2 * |U| ≤ n`. -/
lemma cut_bound_of_le_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V) {c : ℚ}
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      c * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (U : Finset V) (hU : 2 * U.card ≤ Fintype.card V) :
    let n : ℚ := Fintype.card V
    let u : ℚ := (U.card : ℚ) / n
    let p : ℚ := (G.edgeSet.ncard : ℚ) / n ^ 2
    let eUW : ℚ := ((∑ x ∈ U, ((Finset.univ \ U).filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    8 * (1 - u) ^ 2 * c + eUW ≤ 2 * (1 - u) * p := by
  intro n u p eUW
  have hn_pos : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)
  have hu1 : 2 * u ≤ 1 := by
    dsimp only [u, n]; rw [← mul_div_assoc, div_le_one (by dsimp only [n] at hn_pos; exact hn_pos)]; exact_mod_cast hU
  rcases two_part_bounds_of_le_half G hn hmin U hU with ⟨htot, hA, hB⟩
  exact arith_cut_combine hu0 hu1 htot hA hB

/-- When `n ≤ 2 * |U|`, scaling `1 / (2u)` on `U` and `0` on `V \ U` gives `4 * u^2 * c ≤ e_U`. -/
lemma internal_bound_of_ge_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V) {c : ℚ}
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      c * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (U : Finset V) (hU : Fintype.card V ≤ 2 * U.card) :
    let n : ℚ := Fintype.card V
    let u : ℚ := (U.card : ℚ) / n
    let eU : ℚ := ((∑ x ∈ U, (U.filter (G.Adj x)).card : ℕ) : ℚ) / (2 * n ^ 2)
    4 * u ^ 2 * c ≤ eU := by
  intro n u eU
  set W := Finset.univ \ U
  have hWcard : W.card = Fintype.card V - U.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hUle : U.card ≤ Fintype.card V := Finset.card_le_univ U
  have hWle : 2 * W.card ≤ Fintype.card V := by omega
  rcases two_part_bounds_of_le_half G hn hmin W hWle with ⟨_, hA_W, _⟩
  have hWU : Finset.univ \ W = U := by ext x; simp [W]
  have hn_pos : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  have h1w : 1 - (W.card : ℚ) / n = u := by
    have : (W.card : ℚ) = n - (U.card : ℚ) := by rw [hWcard, Nat.cast_sub hUle]
    rw [this]; dsimp only [u]; field_simp [ne_of_gt hn_pos]; ring
  rw [hWU] at hA_W
  change 4 * (1 - (W.card : ℚ) / n) ^ 2 * c ≤ eU at hA_W
  rwa [h1w] at hA_W

/-- **Exact Finite-`n` Polynomial Cut-Subset Inequality:** for EVERY subset `U : Finset V` (any size!),
every `α > 0`, and every `pmax ≥ E / n^2`. -/
lemma cut_poly_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V) {c pmax al : ℚ}
    (hal : 0 < al)
    (hpmax : (G.edgeSet.ncard : ℚ) ≤ pmax * (Fintype.card V : ℚ) ^ 2)
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      c * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (U : Finset V) :
    let n : ℚ := Fintype.card V
    let u : ℚ := (U.card : ℚ) / n
    let p : ℚ := (G.edgeSet.ncard : ℚ) / n ^ 2
    let eUW : ℚ := ((∑ x ∈ U, ((Finset.univ \ U).filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    c * ((2 + 2 * al) + (2 + 2 / al) * (2 * u - 1) ^ 2) ≤
      p - eUW + (al / 2 + (2 * u - 1) ^ 2 / (2 * al)) * pmax := by
  intro n u p eUW
  have hn_pos : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  have h4c : 4 * c ≤ p := by
    have h := four_mul_le_edge_density G hn hmin
    dsimp only [p]; rw [le_div_iff₀ (by positivity)]; linarith
  have hp_le : p ≤ pmax := by
    dsimp only [p]; rw [div_le_iff₀ (by positivity)]; exact hpmax
  refine arith_cut_poly hal h4c hp_le ?_
  by_cases hU : 2 * U.card ≤ Fintype.card V
  · left
    refine ⟨?_, cut_bound_of_le_half G hn hmin U hU⟩
    dsimp only [u, n]; rw [← mul_div_assoc, div_le_one (by dsimp only [n] at hn_pos; exact hn_pos)]; exact_mod_cast hU
  · right
    set W := Finset.univ \ U
    have hWcard : W.card = Fintype.card V - U.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have hWle : 2 * W.card ≤ Fintype.card V := by omega
    have hcb := cut_bound_of_le_half G hn hmin W hWle
    have hWU : Finset.univ \ W = U := by ext x; simp [W]
    have hcomm : ∑ x ∈ W, ((Finset.univ \ W).filter (G.Adj x)).card =
        ∑ x ∈ U, (W.filter (G.Adj x)).card := by
      rw [hWU]; exact sum_filter_adj_comm G W U
    have hUle : U.card ≤ Fintype.card V := Finset.card_le_univ U
    have h1w : 1 - (W.card : ℚ) / n = u := by
      have : (W.card : ℚ) = n - (U.card : ℚ) := by rw [hWcard, Nat.cast_sub hUle]
      rw [this]; dsimp only [u]; field_simp [ne_of_gt hn_pos]; ring
    dsimp only at hcb; rw [hcomm] at hcb
    change 8 * (1 - (W.card : ℚ) / n) ^ 2 * c + eUW ≤ 2 * (1 - (W.card : ℚ) / n) * p at hcb
    rw [h1w] at hcb
    refine ⟨?_, hcb⟩
    dsimp only [u, n]; rw [← mul_div_assoc, one_le_div (by dsimp only [n] at hn_pos; exact hn_pos)]
    exact_mod_cast (by omega : Fintype.card V ≤ 2 * U.card)

/-- Zero-`pmax` exact-`p` cut-subset inequality (used on 3-roots in `V^7`). -/
lemma cut_poly_exact_p_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V) {c al : ℚ}
    (hal : 0 < al)
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      c * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (U : Finset V) :
    let n : ℚ := Fintype.card V
    let u : ℚ := (U.card : ℚ) / n
    let p : ℚ := (G.edgeSet.ncard : ℚ) / n ^ 2
    let eUW : ℚ := ((∑ x ∈ U, ((Finset.univ \ U).filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    c * ((2 + 2 * al) + (2 + 2 / al) * (2 * u - 1) ^ 2) ≤
      (1 + al / 2 + (2 * u - 1) ^ 2 / (2 * al)) * p - eUW := by
  intro n u p eUW
  have hn_pos : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  have hp_self : (G.edgeSet.ncard : ℚ) ≤ p * n ^ 2 := by
    dsimp only [p]; rw [div_mul_cancel₀ _ (by positivity)]
  have h := cut_poly_of_subset G hn hal hp_self hmin U
  dsimp only at h
  linarith

/-! ### Exact Two-Sided Internal-Edge Subset Inequalities (3-Root `(I-A)`, `(I-B)` & 5-Root `f1`, `f2`, `f3`) -/

private lemma arith_internal_3A_le {u c a eU eUW eW : ℚ}
    (hc : 0 ≤ c) (ha : 0 < a) (hu0 : 0 ≤ u) (hu1 : 2 * u ≤ 1)
    (heUW : 0 ≤ eUW) (heW : 0 ≤ eW)
    (hB : 4 * (1 - u) ^ 2 * c ≤ 4 * (1 - u) ^ 2 * eU + 2 * (1 - 2 * u) * (1 - u) * eUW + (1 - 2 * u) ^ 2 * eW) :
    4 * u ^ 2 * c ≤ eU + ((1 / 2 - u + a) ^ 2 / (2 * a)) * eUW + 4 * (1 / 2 - u) ^ 2 * eW := by
  have h4u2 : 4 * u ^ 2 ≤ 1 := by nlinarith
  have h1u_sq : 1 ≤ 4 * (1 - u) ^ 2 := by nlinarith
  have h_lhs : 4 * (1 - u) ^ 2 * (4 * u ^ 2 * c) ≤ 4 * (1 - u) ^ 2 * c :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have h_amgm : 2 * (1 - 2 * u) * (1 - u) ≤ 4 * (1 - u) ^ 2 * ((1 / 2 - u + a) ^ 2 / (2 * a)) := by
    have hsq : 4 * a * (1 / 2 - u) ≤ (1 / 2 - u + a) ^ 2 := by
      have : (1 / 2 - u + a) ^ 2 - 4 * a * (1 / 2 - u) = (1 / 2 - u - a) ^ 2 := by ring
      nlinarith [sq_nonneg (1 / 2 - u - a)]
    have hdiv : 2 * (1 / 2 - u) ≤ (1 / 2 - u + a) ^ 2 / (2 * a) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hle1 : 2 * (1 - 2 * u) * (1 - u) ≤ 4 * (1 - u) ^ 2 * (2 * (1 / 2 - u)) := by
      have : 4 * (1 - u) ^ 2 * (2 * (1 / 2 - u)) - 2 * (1 - 2 * u) * (1 - u) =
          4 * (1 - u) * (1 - 2 * u) * (1 / 2 - u) := by ring
      nlinarith
    exact le_trans hle1 (mul_le_mul_of_nonneg_left hdiv (by positivity))
  have h_w : (1 - 2 * u) ^ 2 ≤ 4 * (1 - u) ^ 2 * (4 * (1 / 2 - u) ^ 2) := by
    have : 4 * (1 - u) ^ 2 * (4 * (1 / 2 - u) ^ 2) - (1 - 2 * u) ^ 2 =
        (4 * (1 - u) ^ 2 - 1) * (1 - 2 * u) ^ 2 := by ring
    nlinarith [sq_nonneg (1 - 2 * u)]
  have hcomb : 4 * (1 - u) ^ 2 * (4 * u ^ 2 * c) ≤
      4 * (1 - u) ^ 2 * (eU + ((1 / 2 - u + a) ^ 2 / (2 * a)) * eUW + 4 * (1 / 2 - u) ^ 2 * eW) := by
    have hm1 := mul_le_mul_of_nonneg_right h_amgm heUW
    have hm2 := mul_le_mul_of_nonneg_right h_w heW
    linarith
  exact le_of_mul_le_mul_left hcomb (by linarith)

/-- 3-root exact internal-edge inequality `(I-A)`: valid unconditionally for ALL `U ⊆ V` and `a > 0`. -/
lemma subset_internal_bound_3A {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V) {c a : ℚ}
    (hc : 0 ≤ c) (ha : 0 < a)
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      c * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (U : Finset V) :
    let n : ℚ := Fintype.card V
    let W := Finset.univ \ U
    let u : ℚ := (U.card : ℚ) / n
    let eU : ℚ := ((∑ x ∈ U, (U.filter (G.Adj x)).card : ℕ) : ℚ) / (2 * n ^ 2)
    let eUW : ℚ := ((∑ x ∈ U, (W.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    let eW : ℚ := ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ) / (2 * n ^ 2)
    4 * u ^ 2 * c ≤ eU + ((1 / 2 - u + a) ^ 2 / (2 * a)) * eUW + 4 * (1 / 2 - u) ^ 2 * eW := by
  intro n W u eU eUW eW
  have hn_pos : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  have heUW_nn : 0 ≤ eUW := div_nonneg (Nat.cast_nonneg _) (sq_nonneg n)
  have heW_nn : 0 ≤ eW := div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg n))
  by_cases hU : 2 * U.card ≤ Fintype.card V
  · rcases two_part_bounds_of_le_half G hn hmin U hU with ⟨_, _, hB⟩
    have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)
    have hu1 : 2 * u ≤ 1 := by
      dsimp only [u, n]; rw [← mul_div_assoc, div_le_one (by dsimp only [n] at hn_pos; exact hn_pos)]; exact_mod_cast hU
    exact arith_internal_3A_le hc ha hu0 hu1 heUW_nn heW_nn hB
  · have hge := internal_bound_of_ge_half G hn hmin U (by omega)
    have ht1 : 0 ≤ ((1 / 2 - u + a) ^ 2 / (2 * a)) * eUW :=
      mul_nonneg (div_nonneg (sq_nonneg _) (by linarith)) heUW_nn
    have ht2 : 0 ≤ 4 * (1 / 2 - u) ^ 2 * eW :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) heW_nn
    change 4 * u ^ 2 * c ≤ eU at hge
    linarith

private lemma arith_internal_3B_le {u c a eU eUW eW : ℚ}
    (ha : 0 < a) (heUW : 0 ≤ eUW)
    (hB : 4 * (1 - u) ^ 2 * c ≤ 4 * (1 - u) ^ 2 * eU + 2 * (1 - 2 * u) * (1 - u) * eUW + (1 - 2 * u) ^ 2 * eW) :
    (1 - u) ^ 2 * c ≤
      (1 - u) ^ 2 * eU + ((1 / 2 - u + a) ^ 2 / (8 * a) + (1 / 2 - u) ^ 2) * eUW + (1 / 2 - u) ^ 2 * eW := by
  have h_amgm : 2 * (1 - 2 * u) * (1 - u) ≤ 4 * ((1 / 2 - u + a) ^ 2 / (8 * a) + (1 / 2 - u) ^ 2) := by
    have hsq : 4 * a * (1 / 2 - u) ≤ (1 / 2 - u + a) ^ 2 := by
      have : (1 / 2 - u + a) ^ 2 - 4 * a * (1 / 2 - u) = (1 / 2 - u - a) ^ 2 := by ring
      nlinarith [sq_nonneg (1 / 2 - u - a)]
    have hdiv : 2 * (1 / 2 - u) ≤ 4 * ((1 / 2 - u + a) ^ 2 / (8 * a)) := by
      have h1 : 4 * ((1 / 2 - u + a) ^ 2 / (8 * a)) = (1 / 2 - u + a) ^ 2 / (2 * a) := by ring
      rw [h1, le_div_iff₀ (by linarith)]; linarith
    have hid : 2 * (1 - 2 * u) * (1 - u) = 2 * (1 / 2 - u) + 4 * (1 / 2 - u) ^ 2 := by ring
    linarith
  have hm1 := mul_le_mul_of_nonneg_right h_amgm heUW
  have hw_eq : (1 - 2 * u) ^ 2 = 4 * (1 / 2 - u) ^ 2 := by ring
  linarith

/-- 3-root exact internal-edge inequality `(I-B)`: valid unconditionally for ALL `U ⊆ V` and `a > 0`. -/
lemma subset_internal_bound_3B {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V) {c a : ℚ}
    (hc : 0 ≤ c) (ha : 0 < a)
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      c * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (U : Finset V) :
    let n : ℚ := Fintype.card V
    let W := Finset.univ \ U
    let u : ℚ := (U.card : ℚ) / n
    let eU : ℚ := ((∑ x ∈ U, (U.filter (G.Adj x)).card : ℕ) : ℚ) / (2 * n ^ 2)
    let eUW : ℚ := ((∑ x ∈ U, (W.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    let eW : ℚ := ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ) / (2 * n ^ 2)
    (1 - u) ^ 2 * c ≤
      (1 - u) ^ 2 * eU + ((1 / 2 - u + a) ^ 2 / (8 * a) + (1 / 2 - u) ^ 2) * eUW + (1 / 2 - u) ^ 2 * eW := by
  intro n W u eU eUW eW
  have hn_pos : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  have heUW_nn : 0 ≤ eUW := div_nonneg (Nat.cast_nonneg _) (sq_nonneg n)
  have heW_nn : 0 ≤ eW := div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg n))
  by_cases hU : 2 * U.card ≤ Fintype.card V
  · rcases two_part_bounds_of_le_half G hn hmin U hU with ⟨_, _, hB⟩
    exact arith_internal_3B_le ha heUW_nn hB
  · have hge := internal_bound_of_ge_half G hn hmin U (by omega)
    change 4 * u ^ 2 * c ≤ eU at hge
    have hu_half : 1 ≤ 2 * u := by
      dsimp only [u, n]; rw [← mul_div_assoc, one_le_div (by dsimp only [n] at hn_pos; exact hn_pos)]
      exact_mod_cast (by omega : Fintype.card V ≤ 2 * U.card)
    have h4u2 : 1 ≤ 4 * u ^ 2 := by nlinarith
    have h1 : (1 - u) ^ 2 * c ≤ (1 - u) ^ 2 * (4 * u ^ 2 * c) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    have h2 : (1 - u) ^ 2 * (4 * u ^ 2 * c) ≤ (1 - u) ^ 2 * eU :=
      mul_le_mul_of_nonneg_left hge (sq_nonneg _)
    have ht1 : 0 ≤ ((1 / 2 - u + a) ^ 2 / (8 * a) + (1 / 2 - u) ^ 2) * eUW :=
      mul_nonneg (add_nonneg (div_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)) heUW_nn
    have ht2 : 0 ≤ (1 / 2 - u) ^ 2 * eW := mul_nonneg (sq_nonneg _) heW_nn
    linarith

private lemma arith_div_two_sq {s1 s2 nq uq D : ℚ} (hn : 0 < nq)
    (hsum : s1 + s2 ≤ (nq * (1 - uq)) * (D * nq)) :
    s1 / nq ^ 2 + 2 * (s2 / (2 * nq ^ 2)) ≤ (1 - uq) * D := by
  have hne : nq ≠ 0 := ne_of_gt hn
  have hdiv := div_le_div_of_nonneg_right hsum (sq_nonneg nq)
  have hl : (s1 + s2) / nq ^ 2 = s1 / nq ^ 2 + 2 * (s2 / (2 * nq ^ 2)) := by
    field_simp [hne]
  have hr : ((nq * (1 - uq)) * (D * nq)) / nq ^ 2 = (1 - uq) * D := by
    field_simp [hne]
  linarith

private lemma arith_internal_5_deg_le {u c D a eU eUW eW : ℚ}
    (hc : 0 ≤ c) (hD : 0 ≤ D) (ha : 0 < a) (hu0 : 0 ≤ u) (hu1 : 2 * u ≤ 1)
    (heW : 0 ≤ eW) (hW_deg : eUW + 2 * eW ≤ (1 - u) * D)
    (hB : 4 * (1 - u) ^ 2 * c ≤ 4 * (1 - u) ^ 2 * eU + 2 * (1 - 2 * u) * (1 - u) * eUW + (1 - 2 * u) ^ 2 * eW) :
    c ≤ eU + (D / (4 * a)) * (1 / 2 - u + a) ^ 2 ∧
    4 * u ^ 2 * c ≤ eU + (D / (4 * a)) * (1 / 2 - u + a) ^ 2 := by
  have h1 : 2 * (1 - 2 * u) * (1 - u) * eUW + (1 - 2 * u) ^ 2 * eW ≤
      2 * (1 - 2 * u) * (1 - u) * (eUW + 2 * eW) := by
    have : 2 * (1 - 2 * u) * (1 - u) * (eUW + 2 * eW) -
        (2 * (1 - 2 * u) * (1 - u) * eUW + (1 - 2 * u) ^ 2 * eW) =
        (1 - 2 * u) * (3 - 2 * u) * eW := by ring
    nlinarith
  have h2 : 2 * (1 - 2 * u) * (1 - u) * (eUW + 2 * eW) ≤ 4 * (1 - u) ^ 2 * ((1 / 2 - u) * D) := by
    have hm := mul_le_mul_of_nonneg_left hW_deg (show (0 : ℚ) ≤ 2 * (1 - 2 * u) * (1 - u) by nlinarith)
    have hid : 2 * (1 - 2 * u) * (1 - u) * ((1 - u) * D) = 4 * (1 - u) ^ 2 * ((1 / 2 - u) * D) := by ring
    linarith
  have hc_le : c ≤ eU + (1 / 2 - u) * D := by
    have hmul : 4 * (1 - u) ^ 2 * c ≤ 4 * (1 - u) ^ 2 * (eU + (1 / 2 - u) * D) := by linarith
    exact le_of_mul_le_mul_left hmul (by nlinarith)
  have h_amgm : (1 / 2 - u) * D ≤ (D / (4 * a)) * (1 / 2 - u + a) ^ 2 := by
    have hsq : 4 * a * (1 / 2 - u) ≤ (1 / 2 - u + a) ^ 2 := by
      have : (1 / 2 - u + a) ^ 2 - 4 * a * (1 / 2 - u) = (1 / 2 - u - a) ^ 2 := by ring
      nlinarith [sq_nonneg (1 / 2 - u - a)]
    have hm := mul_le_mul_of_nonneg_left hsq hD
    have hdiv := div_le_div_of_nonneg_right hm (show (0 : ℚ) ≤ 4 * a by linarith)
    have hl : (D * (4 * a * (1 / 2 - u))) / (4 * a) = (1 / 2 - u) * D := by field_simp [ne_of_gt ha]
    have hr : (D * (1 / 2 - u + a) ^ 2) / (4 * a) = (D / (4 * a)) * (1 / 2 - u + a) ^ 2 := by ring
    linarith
  have hf1 : c ≤ eU + (D / (4 * a)) * (1 / 2 - u + a) ^ 2 := by linarith
  have h4u2 : 4 * u ^ 2 ≤ 1 := by nlinarith
  exact ⟨hf1, le_trans (by nlinarith) hf1⟩

/-- 5-root degree-capped internal-edge inequality (`Form 1` & `Form 2`): when every vertex has
`(deg(v) : ℚ) ≤ D * n` (`D ≥ 0`), BOTH `c ≤ e_U + (D / (4a)) * (1/2 - u + a)^2` AND
`4 * u^2 * c ≤ e_U + (D / (4a)) * (1/2 - u + a)^2` hold for all `U ⊆ V` and `a > 0`. -/
lemma subset_internal_bound_5_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V) {c D a : ℚ}
    (hc : 0 ≤ c) (hD : 0 ≤ D) (ha : 0 < a)
    (hdeg : ∀ v : V, ((Finset.univ.filter (G.Adj v)).card : ℚ) ≤ D * (Fintype.card V : ℚ))
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      c * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (U : Finset V) :
    let n : ℚ := Fintype.card V
    let u : ℚ := (U.card : ℚ) / n
    let eU : ℚ := ((∑ x ∈ U, (U.filter (G.Adj x)).card : ℕ) : ℚ) / (2 * n ^ 2)
    c ≤ eU + (D / (4 * a)) * (1 / 2 - u + a) ^ 2 ∧
    4 * u ^ 2 * c ≤ eU + (D / (4 * a)) * (1 / 2 - u + a) ^ 2 := by
  intro n u eU
  have hn_pos : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  by_cases hU : 2 * U.card ≤ Fintype.card V
  · rcases two_part_bounds_of_le_half G hn hmin U hU with ⟨_, _, hB⟩
    set W := Finset.univ \ U
    set eUW : ℚ := ((∑ x ∈ U, (W.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    set eW : ℚ := ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ) / (2 * n ^ 2)
    have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)
    have hu1 : 2 * u ≤ 1 := by
      dsimp only [u, n]; rw [← mul_div_assoc, div_le_one (by dsimp only [n] at hn_pos; exact hn_pos)]; exact_mod_cast hU
    have hW_deg : eUW + 2 * eW ≤ (1 - u) * D := by
      have hd : Disjoint U W := Finset.sdiff_disjoint.symm
      have hper : ∀ v ∈ W, ((U.filter (G.Adj v)).card : ℚ) + ((W.filter (G.Adj v)).card : ℚ) ≤ D * n := by
        intro v _
        have hdisj : Disjoint (U.filter (G.Adj v)) (W.filter (G.Adj v)) :=
          Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd
        have hun : U.filter (G.Adj v) ∪ W.filter (G.Adj v) = Finset.univ.filter (G.Adj v) := by
          ext z; simp [W]; tauto
        have hc_eq : (U.filter (G.Adj v)).card + (W.filter (G.Adj v)).card = (Finset.univ.filter (G.Adj v)).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hun]
        exact le_trans (by exact_mod_cast le_of_eq hc_eq) (hdeg v)
      have hsumW : (∑ v ∈ W, (((U.filter (G.Adj v)).card : ℚ) + ((W.filter (G.Adj v)).card : ℚ))) ≤
          (W.card : ℚ) * (D * n) := by
        calc ∑ v ∈ W, (((U.filter (G.Adj v)).card : ℚ) + ((W.filter (G.Adj v)).card : ℚ))
            ≤ ∑ _v ∈ W, (D * n) := Finset.sum_le_sum hper
          _ = (W.card : ℚ) * (D * n) := by simp only [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_add_distrib] at hsumW
      have hcomm : (∑ v ∈ W, ((U.filter (G.Adj v)).card : ℚ)) = ((∑ x ∈ U, (W.filter (G.Adj x)).card : ℕ) : ℚ) := by
        rw [← Nat.cast_sum, sum_filter_adj_comm G W U]
      have hW2 : (∑ v ∈ W, ((W.filter (G.Adj v)).card : ℚ)) = ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ) := by
        rw [← Nat.cast_sum]
      rw [hcomm, hW2] at hsumW
      have hWcard : (W.card : ℚ) = n * (1 - u) := by
        have h1 : W.card = Fintype.card V - U.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        have h2 : (W.card : ℚ) = n - (U.card : ℚ) := by rw [h1, Nat.cast_sub (by omega)]
        rw [h2]; dsimp only [u]; field_simp [ne_of_gt hn_pos]
      rw [hWcard] at hsumW
      exact arith_div_two_sq hn_pos hsumW
    have heW_nn : 0 ≤ eW := div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg n))
    exact arith_internal_5_deg_le hc hD ha hu0 hu1 heW_nn hW_deg hB
  · have hge := internal_bound_of_ge_half G hn hmin U (by omega)
    change 4 * u ^ 2 * c ≤ eU at hge
    have hu_half : 1 ≤ 2 * u := by
      dsimp only [u, n]; rw [← mul_div_assoc, one_le_div (by dsimp only [n] at hn_pos; exact hn_pos)]
      exact_mod_cast (by omega : Fintype.card V ≤ 2 * U.card)
    have h4u2 : 1 ≤ 4 * u ^ 2 := by nlinarith
    have hpen_nn : 0 ≤ (D / (4 * a)) * (1 / 2 - u + a) ^ 2 :=
      mul_nonneg (div_nonneg hD (by linarith)) (sq_nonneg _)
    have hf2 : 4 * u ^ 2 * c ≤ eU + (D / (4 * a)) * (1 / 2 - u + a) ^ 2 := by linarith
    exact ⟨le_trans (by nlinarith) hf2, hf2⟩

/-- 5-root sharp kink internal-edge inequality (`Form 3`): whenever `0 ≤ kink` and `2 * p - 6 * c ≤ kink`
(e.g. `kink = max(0, 2 * p_1 - 6 * c)` when `p ≤ p_1`), `(4 * u - 1) * c ≤ e_U + (kink / (4a)) * (1/2 - u + a)^2`
holds for ALL `U ⊆ V` and `a > 0`. -/
lemma subset_internal_bound_5_kink {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V) {c kink a : ℚ}
    (hc : 0 ≤ c) (hk0 : 0 ≤ kink) (ha : 0 < a)
    (hkink : 2 * ((G.edgeSet.ncard : ℚ) / (Fintype.card V : ℚ) ^ 2) - 6 * c ≤ kink)
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      c * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (U : Finset V) :
    let n : ℚ := Fintype.card V
    let u : ℚ := (U.card : ℚ) / n
    let eU : ℚ := ((∑ x ∈ U, (U.filter (G.Adj x)).card : ℕ) : ℚ) / (2 * n ^ 2)
    (4 * u - 1) * c ≤ eU + (kink / (4 * a)) * (1 / 2 - u + a) ^ 2 := by
  intro n u eU
  have hn_pos : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  by_cases hU : 2 * U.card ≤ Fintype.card V
  · rcases two_part_bounds_of_le_half G hn hmin U hU with ⟨htot, hA, hB⟩
    set p : ℚ := (G.edgeSet.ncard : ℚ) / n ^ 2
    set W := Finset.univ \ U
    set eUW : ℚ := ((∑ x ∈ U, (W.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    set eW : ℚ := ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ) / (2 * n ^ 2)
    have hu1 : 2 * u ≤ 1 := by
      dsimp only [u, n]; rw [← mul_div_assoc, div_le_one (by dsimp only [n] at hn_pos; exact hn_pos)]; exact_mod_cast hU
    set t : ℚ := 1 / 2 - u
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith
    have h1u_pos : 0 < 1 - u := by linarith
    -- Eliminate `eUW = p - eU - eW` and use `hA : 4*(1-u)^2*c ≤ eW` inside `hB`!
    have hcomb : 2 * (1 - u) * ((1 + 2 * t) ^ 2 * c) ≤ 2 * (1 - u) * (eU + 2 * t * p) := by
      have hid1 : 4 * (1 - u) ^ 2 * eU + 2 * (1 - 2 * u) * (1 - u) * (p - eU - eW) + (1 - 2 * u) ^ 2 * eW =
          2 * (1 - u) * (eU + 2 * t * p) - 2 * t * eW := by
        dsimp only [t]; ring
      have heUW_eq : eUW = p - eU - eW := by linarith
      rw [heUW_eq, hid1] at hB
      have hA_t : 2 * t * (4 * (1 - u) ^ 2 * c) ≤ 2 * t * eW :=
        mul_le_mul_of_nonneg_left hA (by linarith)
      have hid2 : 4 * (1 - u) ^ 2 * c + 2 * t * (4 * (1 - u) ^ 2 * c) =
          2 * (1 - u) * ((1 + 2 * t) ^ 2 * c) := by
        dsimp only [t]; ring
      linarith
    have hstep1 : (1 + 2 * t) ^ 2 * c ≤ eU + 2 * t * p :=
      le_of_mul_le_mul_left hcomb (by linarith)
    have hstep2 : (4 * u - 1) * c ≤ eU + (2 * p - 6 * c) * t := by
      have : (1 + 2 * t) ^ 2 - (4 * u - 1) - 6 * t = 4 * t ^ 2 + 2 * t := by
        dsimp only [t]; ring
      nlinarith [sq_nonneg t]
    have hstep3 : (2 * p - 6 * c) * t ≤ kink * t :=
      mul_le_mul_of_nonneg_right hkink ht0
    have h_amgm : kink * t ≤ (kink / (4 * a)) * (t + a) ^ 2 := by
      have hsq : 4 * a * t ≤ (t + a) ^ 2 := by
        have : (t + a) ^ 2 - 4 * a * t = (t - a) ^ 2 := by ring
        nlinarith [sq_nonneg (t - a)]
      have hm := mul_le_mul_of_nonneg_left hsq hk0
      have hdiv := div_le_div_of_nonneg_right hm (show (0 : ℚ) ≤ 4 * a by linarith)
      have hl : (kink * (4 * a * t)) / (4 * a) = kink * t := by field_simp [ne_of_gt ha]
      have hr : (kink * (t + a) ^ 2) / (4 * a) = (kink / (4 * a)) * (t + a) ^ 2 := by ring
      linarith
    linarith
  · have hge := internal_bound_of_ge_half G hn hmin U (by omega)
    dsimp only at hge
    have h4u : 4 * u - 1 ≤ 4 * u ^ 2 := by
      have : 4 * u ^ 2 - (4 * u - 1) = (2 * u - 1) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * u - 1)]
    have hpen_nn : 0 ≤ (kink / (4 * a)) * (1 / 2 - u + a) ^ 2 := by positivity
    nlinarith

/-! ### Universal Fractional-Half Soundness on Edges (`A, B, W`) and Pairs (`A', B', I, W`) -/

/-- For ANY edge `p ~ q` in a triangle-free graph `G` and ANY valid fractional half `(α, β, γ) ∈ [0, 1]^3`
with `α * d_0 + β * d_1 + γ * w = 1/2`, `c ≤ α * β * e_AB + α * γ * e_AW + β * γ * e_BW + γ^2 * e_W`. -/
lemma edge_quad_of_fractional_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    {c : ℚ}
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      c * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    {p q : V} (hpq : G.Adj p q)
    {al be ga : ℚ} (hal : 0 ≤ al ∧ al ≤ 1) (hbe : 0 ≤ be ∧ be ≤ 1) (hga : 0 ≤ ga ∧ ga ≤ 1)
    (hsum :
      let n : ℚ := Fintype.card V
      let A := Finset.univ.filter (G.Adj p)
      let B := Finset.univ.filter (G.Adj q)
      let W := Finset.univ \ (A ∪ B)
      al * ((A.card : ℚ) / n) + be * ((B.card : ℚ) / n) + ga * ((W.card : ℚ) / n) = 1 / 2) :
    let n : ℚ := Fintype.card V
    let A := Finset.univ.filter (G.Adj p)
    let B := Finset.univ.filter (G.Adj q)
    let W := Finset.univ \ (A ∪ B)
    let eAB : ℚ := ((∑ x ∈ A, (B.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    let eAW : ℚ := ((∑ x ∈ A, (W.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    let eBW : ℚ := ((∑ x ∈ B, (W.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    let eW : ℚ := ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ) / (2 * n ^ 2)
    c ≤ al * be * eAB + al * ga * eAW + be * ga * eBW + ga ^ 2 * eW := by
  intro n A B W eAB eAW eBW eW
  have hn_pos : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro z hzA hzB
    exact false_of_triangle_of_cliqueFree_three hcf hpq
      (Finset.mem_filter.mp hzA).2 (Finset.mem_filter.mp hzB).2
  have hABW : Disjoint (A ∪ B) W := Finset.sdiff_disjoint.symm
  have hAW : Disjoint A W := Disjoint.mono_left Finset.subset_union_left hABW
  have hBW : Disjoint B W := Disjoint.mono_left Finset.subset_union_right hABW
  have hun : (A ∪ B) ∪ W = Finset.univ := by ext z; simp [W]
  have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := isIndep_filter_adj_of_cliqueFree_three hcf p
  have hBind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := isIndep_filter_adj_of_cliqueFree_three hcf q
  let y : V → ℚ := fun v => if v ∈ A then al else if v ∈ B then be else ga
  have hy : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := fun v => by
    dsimp only [y]; split_ifs <;> assumption
  have hyA : ∀ v ∈ A, y v = al := fun v hv => by simp [y, hv]
  have hyB : ∀ v ∈ B, y v = be := fun v hv => by simp [y, Finset.disjoint_right.mp hAB hv, hv]
  have hyW : ∀ v ∈ W, y v = ga := fun v hv => by
    simp [y, Finset.disjoint_right.mp hAW hv, Finset.disjoint_right.mp hBW hv]
  have hysum : ∑ v : V, y v = n / 2 := by
    have hs : ∑ v : V, y v = ∑ v ∈ (A ∪ B) ∪ W, y v := by rw [hun]
    rw [hs, Finset.sum_union hABW, Finset.sum_union hAB]
    rw [Finset.sum_congr rfl hyA, Finset.sum_congr rfl hyB, Finset.sum_congr rfl hyW]
    simp only [Finset.sum_const, nsmul_eq_mul]
    dsimp only at hsum
    have hm := congrArg (fun z => n * z) hsum
    have hl : n * (al * ((A.card : ℚ) / n) + be * ((B.card : ℚ) / n) + ga * ((W.card : ℚ) / n)) =
        (A.card : ℚ) * al + (B.card : ℚ) * be + (W.card : ℚ) * ga := by
      field_simp [ne_of_gt hn_pos]
    linarith
  obtain ⟨S, hScard, hSle⟩ := exists_half_two_mul_edges_le_weighted_half G hn y hy hysum
  have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then y u * y v else 0) =
      y u * (al * ((A.filter (G.Adj u)).card : ℚ) + be * ((B.filter (G.Adj u)).card : ℚ) +
             ga * ((W.filter (G.Adj u)).card : ℚ)) := by
    intro u
    have hs : (∑ v : V, if G.Adj u v then y u * y v else 0) =
        ∑ v ∈ (A ∪ B) ∪ W, if G.Adj u v then y u * y v else 0 := by rw [hun]
    rw [hs, Finset.sum_union hABW, Finset.sum_union hAB]
    have fPart : ∀ (P : Finset V) (cP : ℚ), (∀ v ∈ P, y v = cP) →
        (∑ v ∈ P, if G.Adj u v then y u * y v else 0) = y u * (cP * ((P.filter (G.Adj u)).card : ℚ)) := by
      intro P cP hP
      rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => by by_cases h : G.Adj u v <;> simp [h, hP v hv]
    rw [fPart A al hyA, fPart B be hyB, fPart W ga hyW]; ring
  simp_rw [hinner] at hSle
  have houter : (∑ u : V, y u * (al * ((A.filter (G.Adj u)).card : ℚ) +
      be * ((B.filter (G.Adj u)).card : ℚ) + ga * ((W.filter (G.Adj u)).card : ℚ))) =
      2 * n ^ 2 * (al * be * eAB + al * ga * eAW + be * ga * eBW + ga ^ 2 * eW) := by
    have hs : (∑ u : V, y u * (al * ((A.filter (G.Adj u)).card : ℚ) +
        be * ((B.filter (G.Adj u)).card : ℚ) + ga * ((W.filter (G.Adj u)).card : ℚ))) =
        ∑ u ∈ (A ∪ B) ∪ W, y u * (al * ((A.filter (G.Adj u)).card : ℚ) +
          be * ((B.filter (G.Adj u)).card : ℚ) + ga * ((W.filter (G.Adj u)).card : ℚ)) := by rw [hun]
    rw [hs, Finset.sum_union hABW, Finset.sum_union hAB]
    have h0_ind : ∀ (P : Finset V), (∀ x ∈ P, ∀ z ∈ P, ¬ G.Adj x z) → ∀ u ∈ P, (P.filter (G.Adj u)).card = 0 :=
      fun P hP u hu => Finset.card_eq_zero.mpr (by
        ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact fun hPz hz => hP u hu z hPz hz)
    have hpartA : (∑ u ∈ A, y u * (al * ((A.filter (G.Adj u)).card : ℚ) +
        be * ((B.filter (G.Adj u)).card : ℚ) + ga * ((W.filter (G.Adj u)).card : ℚ))) =
        al * be * ((∑ u ∈ A, (B.filter (G.Adj u)).card : ℕ) : ℚ) +
        al * ga * ((∑ u ∈ A, (W.filter (G.Adj u)).card : ℕ) : ℚ) := by
      push_cast; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => by simp [hyA u hu, h0_ind A hAind u hu]; ring
    have hpartB : (∑ u ∈ B, y u * (al * ((A.filter (G.Adj u)).card : ℚ) +
        be * ((B.filter (G.Adj u)).card : ℚ) + ga * ((W.filter (G.Adj u)).card : ℚ))) =
        al * be * ((∑ u ∈ A, (B.filter (G.Adj u)).card : ℕ) : ℚ) +
        be * ga * ((∑ u ∈ B, (W.filter (G.Adj u)).card : ℕ) : ℚ) := by
      rw [← sum_filter_adj_comm G B A]; push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => by simp [hyB u hu, h0_ind B hBind u hu]; ring
    have hpartW : (∑ u ∈ W, y u * (al * ((A.filter (G.Adj u)).card : ℚ) +
        be * ((B.filter (G.Adj u)).card : ℚ) + ga * ((W.filter (G.Adj u)).card : ℚ))) =
        al * ga * ((∑ u ∈ A, (W.filter (G.Adj u)).card : ℕ) : ℚ) +
        be * ga * ((∑ u ∈ B, (W.filter (G.Adj u)).card : ℕ) : ℚ) +
        ga ^ 2 * ((∑ u ∈ W, (W.filter (G.Adj u)).card : ℕ) : ℚ) := by
      rw [← sum_filter_adj_comm G W A, ← sum_filter_adj_comm G W B]; push_cast
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => by simp [hyW u hu]; ring
    rw [hpartA, hpartB, hpartW]
    dsimp only [eAB, eAW, eBW, eW]; field_simp [ne_of_gt hn_pos]; ring
  rw [houter] at hSle
  have hSc := hmin S hScard
  have hm : 2 * n ^ 2 * c ≤ 2 * n ^ 2 * (al * be * eAB + al * ga * eAW + be * ga * eBW + ga ^ 2 * eW) := by
    linarith
  exact le_of_mul_le_mul_left hm (by positivity)

/-- For ANY pair `(p, q) : V × V` (including `p = q`!) in a triangle-free graph `G` and ANY valid
4-part fractional half `(yA, yB, yI, yW) ∈ [0, 1]^4` on `(A', B', I, W)` with
`yA * a' + yB * b' + yI * i + yW * w = 1/2`,
`c ≤ yA * yB * e_AB + yA * yW * e_AW + yB * yW * e_BW + yI * yW * e_IW + yW^2 * e_W`. -/
lemma nonedge_quad_of_fractional_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    {c : ℚ}
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      c * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (p q : V)
    {yA yB yI yW : ℚ}
    (hyA01 : 0 ≤ yA ∧ yA ≤ 1) (hyB01 : 0 ≤ yB ∧ yB ≤ 1)
    (hyI01 : 0 ≤ yI ∧ yI ≤ 1) (hyW01 : 0 ≤ yW ∧ yW ≤ 1)
    (hsum :
      let n : ℚ := Fintype.card V
      let Ap := Finset.univ.filter fun v => G.Adj p v ∧ ¬ G.Adj q v
      let Bp := Finset.univ.filter fun v => G.Adj q v ∧ ¬ G.Adj p v
      let Ip := Finset.univ.filter fun v => G.Adj p v ∧ G.Adj q v
      let Wp := Finset.univ.filter fun v => ¬ G.Adj p v ∧ ¬ G.Adj q v
      yA * ((Ap.card : ℚ) / n) + yB * ((Bp.card : ℚ) / n) +
        yI * ((Ip.card : ℚ) / n) + yW * ((Wp.card : ℚ) / n) = 1 / 2) :
    let n : ℚ := Fintype.card V
    let Ap := Finset.univ.filter fun v => G.Adj p v ∧ ¬ G.Adj q v
    let Bp := Finset.univ.filter fun v => G.Adj q v ∧ ¬ G.Adj p v
    let Ip := Finset.univ.filter fun v => G.Adj p v ∧ G.Adj q v
    let Wp := Finset.univ.filter fun v => ¬ G.Adj p v ∧ ¬ G.Adj q v
    let eAB : ℚ := ((∑ x ∈ Ap, (Bp.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    let eAW : ℚ := ((∑ x ∈ Ap, (Wp.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    let eBW : ℚ := ((∑ x ∈ Bp, (Wp.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    let eIW : ℚ := ((∑ x ∈ Ip, (Wp.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    let eW : ℚ := ((∑ x ∈ Wp, (Wp.filter (G.Adj x)).card : ℕ) : ℚ) / (2 * n ^ 2)
    c ≤ yA * yB * eAB + yA * yW * eAW + yB * yW * eBW + yI * yW * eIW + yW ^ 2 * eW := by
  intro n Ap Bp Ip Wp eAB eAW eBW eIW eW
  have hn_pos : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  have hAB : Disjoint Ap Bp := by rw [Finset.disjoint_left]; intro z h1 h2; simp [Ap, Bp] at h1 h2; tauto
  have hAI : Disjoint Ap Ip := by rw [Finset.disjoint_left]; intro z h1 h2; simp [Ap, Ip] at h1 h2; tauto
  have hBI : Disjoint Bp Ip := by rw [Finset.disjoint_left]; intro z h1 h2; simp [Bp, Ip] at h1 h2; tauto
  have hAW : Disjoint Ap Wp := by rw [Finset.disjoint_left]; intro z h1 h2; simp [Ap, Wp] at h1 h2; tauto
  have hBW : Disjoint Bp Wp := by rw [Finset.disjoint_left]; intro z h1 h2; simp [Bp, Wp] at h1 h2; tauto
  have hIW : Disjoint Ip Wp := by rw [Finset.disjoint_left]; intro z h1 h2; simp [Ip, Wp] at h1 h2; tauto
  have hABI : Disjoint (Ap ∪ Bp) Ip := Finset.disjoint_union_left.mpr ⟨hAI, hBI⟩
  have hABIW : Disjoint ((Ap ∪ Bp) ∪ Ip) Wp :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAW, hBW⟩, hIW⟩
  have hun : ((Ap ∪ Bp) ∪ Ip) ∪ Wp = Finset.univ := by
    ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Ap, Bp, Ip, Wp]
    by_cases hp : G.Adj p z <;> by_cases hq : G.Adj q z <;> tauto
  -- Both `Ap ∪ Ip ⊆ N(p)` and `Bp ∪ Ip ⊆ N(q)` are independent sets!
  have hNp_ind := isIndep_filter_adj_of_cliqueFree_three hcf p
  have hNq_ind := isIndep_filter_adj_of_cliqueFree_three hcf q
  have hsub_pA : ∀ x ∈ Ap, x ∈ Finset.univ.filter (G.Adj p) := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩
  have hsub_pI : ∀ x ∈ Ip, x ∈ Finset.univ.filter (G.Adj p) := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩
  have hsub_qB : ∀ x ∈ Bp, x ∈ Finset.univ.filter (G.Adj q) := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩
  have hsub_qI : ∀ x ∈ Ip, x ∈ Finset.univ.filter (G.Adj q) := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.2⟩
  have hzero_pair : ∀ (P Q : Finset V), (∀ x ∈ P, ∀ z ∈ Q, ¬ G.Adj x z) →
      ∀ u ∈ P, (Q.filter (G.Adj u)).card = 0 := fun P Q hno u hu =>
    Finset.card_eq_zero.mpr (by
      ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun hQ hz => hno u hu z hQ hz)
  have h0_AA : ∀ u ∈ Ap, (Ap.filter (G.Adj u)).card = 0 :=
    hzero_pair Ap Ap (fun x hx z hz => hNp_ind x (hsub_pA x hx) z (hsub_pA z hz))
  have h0_AI : ∀ u ∈ Ap, (Ip.filter (G.Adj u)).card = 0 :=
    hzero_pair Ap Ip (fun x hx z hz => hNp_ind x (hsub_pA x hx) z (hsub_pI z hz))
  have h0_IA : ∀ u ∈ Ip, (Ap.filter (G.Adj u)).card = 0 :=
    hzero_pair Ip Ap (fun x hx z hz => hNp_ind x (hsub_pI x hx) z (hsub_pA z hz))
  have h0_II : ∀ u ∈ Ip, (Ip.filter (G.Adj u)).card = 0 :=
    hzero_pair Ip Ip (fun x hx z hz => hNp_ind x (hsub_pI x hx) z (hsub_pI z hz))
  have h0_BB : ∀ u ∈ Bp, (Bp.filter (G.Adj u)).card = 0 :=
    hzero_pair Bp Bp (fun x hx z hz => hNq_ind x (hsub_qB x hx) z (hsub_qB z hz))
  have h0_BI : ∀ u ∈ Bp, (Ip.filter (G.Adj u)).card = 0 :=
    hzero_pair Bp Ip (fun x hx z hz => hNq_ind x (hsub_qB x hx) z (hsub_qI z hz))
  have h0_IB : ∀ u ∈ Ip, (Bp.filter (G.Adj u)).card = 0 :=
    hzero_pair Ip Bp (fun x hx z hz => hNq_ind x (hsub_qI x hx) z (hsub_qB z hz))
  let y : V → ℚ := fun v => if v ∈ Ap then yA else if v ∈ Bp then yB else if v ∈ Ip then yI else yW
  have hy : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := fun v => by dsimp only [y]; split_ifs <;> assumption
  have hy_A : ∀ v ∈ Ap, y v = yA := fun v hv => by simp [y, hv]
  have hy_B : ∀ v ∈ Bp, y v = yB := fun v hv => by simp [y, Finset.disjoint_right.mp hAB hv, hv]
  have hy_I : ∀ v ∈ Ip, y v = yI := fun v hv => by
    simp [y, Finset.disjoint_right.mp hAI hv, Finset.disjoint_right.mp hBI hv, hv]
  have hy_W : ∀ v ∈ Wp, y v = yW := fun v hv => by
    simp [y, Finset.disjoint_right.mp hAW hv, Finset.disjoint_right.mp hBW hv, Finset.disjoint_right.mp hIW hv]
  have hysum : ∑ v : V, y v = n / 2 := by
    have hs : ∑ v : V, y v = ∑ v ∈ ((Ap ∪ Bp) ∪ Ip) ∪ Wp, y v := by rw [hun]
    rw [hs, Finset.sum_union hABIW, Finset.sum_union hABI, Finset.sum_union hAB]
    rw [Finset.sum_congr rfl hy_A, Finset.sum_congr rfl hy_B, Finset.sum_congr rfl hy_I, Finset.sum_congr rfl hy_W]
    simp only [Finset.sum_const, nsmul_eq_mul]
    dsimp only at hsum
    have hm := congrArg (fun z => n * z) hsum
    have hl : n * (yA * ((Ap.card : ℚ) / n) + yB * ((Bp.card : ℚ) / n) +
        yI * ((Ip.card : ℚ) / n) + yW * ((Wp.card : ℚ) / n)) =
        (Ap.card : ℚ) * yA + (Bp.card : ℚ) * yB + (Ip.card : ℚ) * yI + (Wp.card : ℚ) * yW := by
      field_simp [ne_of_gt hn_pos]
    linarith
  obtain ⟨S, hScard, hSle⟩ := exists_half_two_mul_edges_le_weighted_half G hn y hy hysum
  have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then y u * y v else 0) =
      y u * (yA * ((Ap.filter (G.Adj u)).card : ℚ) + yB * ((Bp.filter (G.Adj u)).card : ℚ) +
             yI * ((Ip.filter (G.Adj u)).card : ℚ) + yW * ((Wp.filter (G.Adj u)).card : ℚ)) := by
    intro u
    have hs : (∑ v : V, if G.Adj u v then y u * y v else 0) =
        ∑ v ∈ ((Ap ∪ Bp) ∪ Ip) ∪ Wp, if G.Adj u v then y u * y v else 0 := by rw [hun]
    rw [hs, Finset.sum_union hABIW, Finset.sum_union hABI, Finset.sum_union hAB]
    have fPart : ∀ (P : Finset V) (cP : ℚ), (∀ v ∈ P, y v = cP) →
        (∑ v ∈ P, if G.Adj u v then y u * y v else 0) = y u * (cP * ((P.filter (G.Adj u)).card : ℚ)) := by
      intro P cP hP
      rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => by by_cases h : G.Adj u v <;> simp [h, hP v hv]
    rw [fPart Ap yA hy_A, fPart Bp yB hy_B, fPart Ip yI hy_I, fPart Wp yW hy_W]; ring
  simp_rw [hinner] at hSle
  have houter : (∑ u : V, y u * (yA * ((Ap.filter (G.Adj u)).card : ℚ) +
      yB * ((Bp.filter (G.Adj u)).card : ℚ) + yI * ((Ip.filter (G.Adj u)).card : ℚ) +
      yW * ((Wp.filter (G.Adj u)).card : ℚ))) =
      2 * n ^ 2 * (yA * yB * eAB + yA * yW * eAW + yB * yW * eBW + yI * yW * eIW + yW ^ 2 * eW) := by
    have hs : (∑ u : V, y u * (yA * ((Ap.filter (G.Adj u)).card : ℚ) +
        yB * ((Bp.filter (G.Adj u)).card : ℚ) + yI * ((Ip.filter (G.Adj u)).card : ℚ) +
        yW * ((Wp.filter (G.Adj u)).card : ℚ))) =
        ∑ u ∈ ((Ap ∪ Bp) ∪ Ip) ∪ Wp, y u * (yA * ((Ap.filter (G.Adj u)).card : ℚ) +
          yB * ((Bp.filter (G.Adj u)).card : ℚ) + yI * ((Ip.filter (G.Adj u)).card : ℚ) +
          yW * ((Wp.filter (G.Adj u)).card : ℚ)) := by rw [hun]
    rw [hs, Finset.sum_union hABIW, Finset.sum_union hABI, Finset.sum_union hAB]
    have hpA : (∑ u ∈ Ap, y u * (yA * ((Ap.filter (G.Adj u)).card : ℚ) +
        yB * ((Bp.filter (G.Adj u)).card : ℚ) + yI * ((Ip.filter (G.Adj u)).card : ℚ) +
        yW * ((Wp.filter (G.Adj u)).card : ℚ))) =
        yA * yB * ((∑ u ∈ Ap, (Bp.filter (G.Adj u)).card : ℕ) : ℚ) +
        yA * yW * ((∑ u ∈ Ap, (Wp.filter (G.Adj u)).card : ℕ) : ℚ) := by
      push_cast; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => by simp [hy_A u hu, h0_AA u hu, h0_AI u hu]; ring
    have hpB : (∑ u ∈ Bp, y u * (yA * ((Ap.filter (G.Adj u)).card : ℚ) +
        yB * ((Bp.filter (G.Adj u)).card : ℚ) + yI * ((Ip.filter (G.Adj u)).card : ℚ) +
        yW * ((Wp.filter (G.Adj u)).card : ℚ))) =
        yA * yB * ((∑ u ∈ Ap, (Bp.filter (G.Adj u)).card : ℕ) : ℚ) +
        yB * yW * ((∑ u ∈ Bp, (Wp.filter (G.Adj u)).card : ℕ) : ℚ) := by
      rw [← sum_filter_adj_comm G Bp Ap]; push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => by simp [hy_B u hu, h0_BB u hu, h0_BI u hu]; ring
    have hpI : (∑ u ∈ Ip, y u * (yA * ((Ap.filter (G.Adj u)).card : ℚ) +
        yB * ((Bp.filter (G.Adj u)).card : ℚ) + yI * ((Ip.filter (G.Adj u)).card : ℚ) +
        yW * ((Wp.filter (G.Adj u)).card : ℚ))) =
        yI * yW * ((∑ u ∈ Ip, (Wp.filter (G.Adj u)).card : ℕ) : ℚ) := by
      push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => by simp [hy_I u hu, h0_IA u hu, h0_IB u hu, h0_II u hu]; ring
    have hpW : (∑ u ∈ Wp, y u * (yA * ((Ap.filter (G.Adj u)).card : ℚ) +
        yB * ((Bp.filter (G.Adj u)).card : ℚ) + yI * ((Ip.filter (G.Adj u)).card : ℚ) +
        yW * ((Wp.filter (G.Adj u)).card : ℚ))) =
        yA * yW * ((∑ u ∈ Ap, (Wp.filter (G.Adj u)).card : ℕ) : ℚ) +
        yB * yW * ((∑ u ∈ Bp, (Wp.filter (G.Adj u)).card : ℕ) : ℚ) +
        yI * yW * ((∑ u ∈ Ip, (Wp.filter (G.Adj u)).card : ℕ) : ℚ) +
        yW ^ 2 * ((∑ u ∈ Wp, (Wp.filter (G.Adj u)).card : ℕ) : ℚ) := by
      rw [← sum_filter_adj_comm G Wp Ap, ← sum_filter_adj_comm G Wp Bp, ← sum_filter_adj_comm G Wp Ip]
      push_cast; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => by simp [hy_W u hu]; ring
    rw [hpA, hpB, hpI, hpW]
    dsimp only [eAB, eAW, eBW, eIW, eW]; field_simp [ne_of_gt hn_pos]; ring
  rw [houter] at hSle
  have hSc := hmin S hScard
  have hm : 2 * n ^ 2 * c ≤
      2 * n ^ 2 * (yA * yB * eAB + yA * yW * eAW + yB * yW * eBW + yI * yW * eIW + yW ^ 2 * eW) := by
    linarith
  exact le_of_mul_le_mul_left hm (by positivity)

/-! ### Simplicial Mesh Covering Lemmas (`Δ_+` into `M^2` triangles & `T_+` into `K^3` Kuhn-Freudenthal tetrahedra) -/

/-- Self-contained non-negative rational floor `ratFloor (X : ℚ) : ℕ := X.num.toNat / X.den`. -/
private def ratFloor (X : ℚ) : ℕ := X.num.toNat / X.den

private lemma ratFloor_spec {X : ℚ} (hX : 0 ≤ X) :
    (ratFloor X : ℚ) ≤ X ∧ X < ((ratFloor X + 1 : ℕ) : ℚ) := by
  have hden_pos : 0 < X.den := X.den_pos
  have hden_q : (0 : ℚ) < (X.den : ℚ) := by exact_mod_cast hden_pos
  have hnum_nn : 0 ≤ X.num := Rat.num_nonneg.mpr hX
  have htoNat : ((X.num.toNat : ℤ) : ℚ) = (X.num : ℚ) := by
    have : (X.num.toNat : ℤ) = X.num := Int.toNat_of_nonneg hnum_nn
    exact_mod_cast this
  have hX_eq : X = (X.num.toNat : ℚ) / (X.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den X]
    rw [← htoNat]; push_cast; rfl
  have hle_nat : ratFloor X * X.den ≤ X.num.toNat := Nat.div_mul_le_self _ _
  have hlt_nat : X.num.toNat < (ratFloor X + 1) * X.den := by
    dsimp only [ratFloor]
    have hmod := Nat.mod_lt X.num.toNat hden_pos
    have hdiv := Nat.div_add_mod X.num.toNat X.den
    nlinarith
  constructor
  · calc (ratFloor X : ℚ) ≤ (X.num.toNat : ℚ) / (X.den : ℚ) :=
          (le_div_iff₀ hden_q).mpr (by exact_mod_cast hle_nat)
      _ = X := hX_eq.symm
  · calc X = (X.num.toNat : ℚ) / (X.den : ℚ) := hX_eq
      _ < ((ratFloor X + 1 : ℕ) : ℚ) :=
          (div_lt_iff₀ hden_q).mpr (by exact_mod_cast hlt_nat)

private lemma ratFloor_mono {X Y : ℚ} (hX : 0 ≤ X) (hXY : X ≤ Y) :
    ratFloor X ≤ ratFloor Y := by
  by_contra hlt
  have h1 : ((ratFloor Y + 1 : ℕ) : ℚ) ≤ (ratFloor X : ℚ) := by
    exact_mod_cast (by omega : ratFloor Y + 1 ≤ ratFloor X)
  have h2 := (ratFloor_spec hX).1
  have h3 := (ratFloor_spec (le_trans hX hXY)).2
  linarith

/-- Constructive simplicial covering of the 2D triangle `0 ≤ d1 ≤ d0 ≤ D` into `M^2` sub-triangles:
every point `(d0, d1)` with `0 ≤ d1 ≤ d0 ≤ D` (`M > 0`, `D > 0`) is a convex combination of the
3 vertices of one of the `M^2` sub-triangles `(s, t)`. -/
lemma cover_tri_submesh {D d0 d1 : ℚ} {M : ℕ} (hD : 0 < D) (hM : 0 < M)
    (hd1 : 0 ≤ d1) (h10 : d1 ≤ d0) (hd0 : d0 ≤ D) :
    ∃ (s t : ℕ) (upper : Bool) (l0 l1 l2 : ℚ),
      s < M ∧ t ≤ s ∧ (upper = true → t < s) ∧
      0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ l0 + l1 + l2 = 1 ∧
      let h : ℚ := D / (M : ℚ)
      let p0 : ℚ × ℚ := ((s : ℚ) * h, (t : ℚ) * h)
      let p1 : ℚ × ℚ := if upper then (((s + 1 : ℕ) : ℚ) * h, ((t + 1 : ℕ) : ℚ) * h)
                         else (((s + 1 : ℕ) : ℚ) * h, (t : ℚ) * h)
      let p2 : ℚ × ℚ := if upper then ((s : ℚ) * h, ((t + 1 : ℕ) : ℚ) * h)
                         else (((s + 1 : ℕ) : ℚ) * h, ((t + 1 : ℕ) : ℚ) * h)
      d0 = l0 * p0.1 + l1 * p1.1 + l2 * p2.1 ∧
      d1 = l0 * p0.2 + l1 * p1.2 + l2 * p2.2 := by
  have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  set h : ℚ := D / (M : ℚ)
  have hh_pos : 0 < h := div_pos hD hM_pos
  set X : ℚ := d0 / h
  set Y : ℚ := d1 / h
  have hY0 : 0 ≤ Y := div_nonneg hd1 (le_of_lt hh_pos)
  have hYX : Y ≤ X := div_le_div_of_nonneg_right h10 (le_of_lt hh_pos)
  have hX0 : 0 ≤ X := le_trans hY0 hYX
  have hXM : X ≤ (M : ℚ) := by
    dsimp only [X, h]; rw [div_div_eq_mul_div, div_le_iff₀ hD]
    linarith [mul_le_mul_of_nonneg_right hd0 (le_of_lt hM_pos)]
  let s : ℕ := min (ratFloor X) (M - 1)
  let t : ℕ := min (ratFloor Y) s
  have hs_lt : s < M := by omega
  have ht_le : t ≤ s := Nat.min_le_right _ _
  have hu0 : (s : ℚ) ≤ X := by
    have h1 : (s : ℚ) ≤ (ratFloor X : ℚ) := by exact_mod_cast Nat.min_le_left (ratFloor X) (M - 1)
    exact le_trans h1 (ratFloor_spec hX0).1
  have hu1 : X ≤ ((s + 1 : ℕ) : ℚ) := by
    by_cases hlt : ratFloor X ≤ M - 1
    · have hs_eq : s = ratFloor X := Nat.min_eq_left hlt
      rw [hs_eq]; exact le_of_lt (ratFloor_spec hX0).2
    · have hs_eq : s + 1 = M := by dsimp only [s]; omega
      rw [hs_eq]; exact hXM
  have hv0 : (t : ℚ) ≤ Y := by
    have hfl : ratFloor Y ≤ ratFloor X := ratFloor_mono hY0 hYX
    by_cases hYlt : ratFloor Y ≤ s
    · have ht_eq : t = ratFloor Y := Nat.min_eq_left hYlt
      rw [ht_eq]; exact (ratFloor_spec hY0).1
    · have hs_eq : s = M - 1 := by dsimp only [s] at hYlt ⊢; omega
      have ht_eq : t = M - 1 := by dsimp only [t]; omega
      have hYM : (M : ℚ) ≤ Y := by
        have : M ≤ ratFloor Y := by omega
        exact le_trans (by exact_mod_cast this) (ratFloor_spec hY0).1
      have : ((M - 1 : ℕ) : ℚ) ≤ (M : ℚ) := by exact_mod_cast Nat.sub_le M 1
      rw [ht_eq]; linarith
  have hv1 : Y ≤ ((t + 1 : ℕ) : ℚ) := by
    by_cases hlt : ratFloor Y ≤ s
    · have ht_eq : t = ratFloor Y := Nat.min_eq_left hlt
      rw [ht_eq]; exact le_of_lt (ratFloor_spec hY0).2
    · have ht_eq : t = s := Nat.min_eq_right (by omega)
      rw [ht_eq]; exact le_trans hYX hu1
  set u : ℚ := X - (s : ℚ)
  set v : ℚ := Y - (t : ℚ)
  have hd0_eq : d0 = ((s : ℚ) + u) * h := by dsimp only [u, X]; rw [add_sub_cancel, div_mul_cancel₀ _ (ne_of_gt hh_pos)]
  have hd1_eq : d1 = ((t : ℚ) + v) * h := by dsimp only [v, Y]; rw [add_sub_cancel, div_mul_cancel₀ _ (ne_of_gt hh_pos)]
  by_cases huv : v ≤ u
  · refine ⟨s, t, false, 1 - u, u - v, v, hs_lt, ht_le, (fun hc => by cases hc),
      by push_cast at hu1; linarith, by linarith, by linarith, by ring, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; rw [hd0_eq]; ring
    · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; rw [hd1_eq]; ring
  · have hts : t < s := by
      by_contra hge
      have hteq : t = s := by omega
      rw [hteq] at hv0
      have : v ≤ u := by dsimp only [u, v]; rw [hteq]; linarith
      exact huv this
    refine ⟨s, t, true, 1 - v, u, v - u, hs_lt, ht_le, (fun _ => hts),
      by push_cast at hv1; linarith, by linarith, by linarith, by ring, ?_, ?_⟩
    · simp only [↓reduceIte]; push_cast; rw [hd0_eq]; ring
    · simp only [↓reduceIte]; push_cast; rw [hd1_eq]; ring

/-- Constructive Kuhn-Freudenthal covering of the 3D tetrahedron `T_+ = {0 ≤ b ≤ a ≤ D - i, 0 ≤ i}`
into `K^3` sub-tetrahedra indexed by base grid point `(x, y, z)` and permutation `π ∈ S_3`. -/
lemma cover_tet_submesh {D a b iv : ℚ} {K : ℕ} (hD : 0 < D) (hK : 0 < K)
    (hb0 : 0 ≤ b) (hba : b ≤ a) (hai : a ≤ D - iv) (hi0 : 0 ≤ iv) :
    ∃ (x y z : ℕ) (f0 f1 f2 : ℚ),
      x < K ∧ y ≤ x ∧ z ≤ y ∧
      0 ≤ f0 ∧ f0 ≤ 1 ∧ 0 ≤ f1 ∧ f1 ≤ 1 ∧ 0 ≤ f2 ∧ f2 ≤ 1 ∧
      (y = x → f1 ≤ f0) ∧ (z = y → f2 ≤ f1) ∧
      let h : ℚ := D / (K : ℚ)
      a + iv = ((x : ℚ) + f0) * h ∧
      b + iv = ((y : ℚ) + f1) * h ∧
      iv = ((z : ℚ) + f2) * h := by
  have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
  set h : ℚ := D / (K : ℚ)
  have hh_pos : 0 < h := div_pos hD hK_pos
  set X : ℚ := (a + iv) / h
  set Y : ℚ := (b + iv) / h
  set Z : ℚ := iv / h
  have hZ0 : 0 ≤ Z := div_nonneg hi0 (le_of_lt hh_pos)
  have hZY : Z ≤ Y := div_le_div_of_nonneg_right (by linarith) (le_of_lt hh_pos)
  have hYX : Y ≤ X := div_le_div_of_nonneg_right (by linarith) (le_of_lt hh_pos)
  have hXK : X ≤ (K : ℚ) := by
    dsimp only [X, h]; rw [div_div_eq_mul_div, div_le_iff₀ hD]
    have : a + iv ≤ D := by linarith
    linarith [mul_le_mul_of_nonneg_right this (le_of_lt hK_pos)]
  let x : ℕ := min (ratFloor X) (K - 1)
  let y : ℕ := min (ratFloor Y) x
  let z : ℕ := min (ratFloor Z) y
  have hx_lt : x < K := by omega
  have hy_le : y ≤ x := Nat.min_le_right _ _
  have hz_le : z ≤ y := Nat.min_le_right _ _
  have hX0 : 0 ≤ X := le_trans hZ0 (le_trans hZY hYX)
  have hY0 : 0 ≤ Y := le_trans hZ0 hZY
  have hx0 : (x : ℚ) ≤ X := le_trans (by exact_mod_cast Nat.min_le_left (ratFloor X) (K - 1)) (ratFloor_spec hX0).1
  have hx1 : X ≤ ((x + 1 : ℕ) : ℚ) := by
    by_cases hlt : ratFloor X ≤ K - 1
    · rw [show x = ratFloor X from Nat.min_eq_left hlt]; exact le_of_lt (ratFloor_spec hX0).2
    · rw [show x + 1 = K by dsimp only [x]; omega]; exact hXK
  have hy0 : (y : ℚ) ≤ Y := by
    have hfl : ratFloor Y ≤ ratFloor X := ratFloor_mono hY0 hYX
    by_cases hlt : ratFloor Y ≤ x
    · rw [show y = ratFloor Y from Nat.min_eq_left hlt]; exact (ratFloor_spec hY0).1
    · have hx_eq : x = K - 1 := by dsimp only [x] at hlt ⊢; omega
      have hy_eq : y = K - 1 := by dsimp only [y]; omega
      have hYK : (K : ℚ) ≤ Y := le_trans (by exact_mod_cast (by omega : K ≤ ratFloor Y)) (ratFloor_spec hY0).1
      have : ((K - 1 : ℕ) : ℚ) ≤ (K : ℚ) := by exact_mod_cast Nat.sub_le K 1
      rw [hy_eq]; linarith
  have hy1 : Y ≤ ((y + 1 : ℕ) : ℚ) := by
    by_cases hlt : ratFloor Y ≤ x
    · rw [show y = ratFloor Y from Nat.min_eq_left hlt]; exact le_of_lt (ratFloor_spec hY0).2
    · rw [show y = x from Nat.min_eq_right (by omega)]; exact le_trans hYX hx1
  have hz0 : (z : ℚ) ≤ Z := by
    have hfl1 : ratFloor Z ≤ ratFloor Y := ratFloor_mono hZ0 hZY
    have hfl2 : ratFloor Y ≤ ratFloor X := ratFloor_mono hY0 hYX
    by_cases hlt : ratFloor Z ≤ y
    · rw [show z = ratFloor Z from Nat.min_eq_left hlt]; exact (ratFloor_spec hZ0).1
    · have hz_eq : z = K - 1 := by dsimp only [z, y, x] at hlt ⊢; omega
      have hZK : (K : ℚ) ≤ Z := le_trans (by exact_mod_cast (by omega : K ≤ ratFloor Z)) (ratFloor_spec hZ0).1
      have : ((K - 1 : ℕ) : ℚ) ≤ (K : ℚ) := by exact_mod_cast Nat.sub_le K 1
      rw [hz_eq]; linarith
  have hz1 : Z ≤ ((z + 1 : ℕ) : ℚ) := by
    by_cases hlt : ratFloor Z ≤ y
    · rw [show z = ratFloor Z from Nat.min_eq_left hlt]; exact le_of_lt (ratFloor_spec hZ0).2
    · rw [show z = y from Nat.min_eq_right (by omega)]; exact le_trans hZY hy1
  refine ⟨x, y, z, X - (x : ℚ), Y - (y : ℚ), Z - (z : ℚ), hx_lt, hy_le, hz_le,
    by linarith, by push_cast at hx1; linarith,
    by linarith, by push_cast at hy1; linarith,
    by linarith, by push_cast at hz1; linarith,
    fun hyx => by rw [hyx]; linarith,
    fun hzy => by rw [hzy]; linarith,
    by dsimp only [X]; rw [add_sub_cancel, div_mul_cancel₀ _ (ne_of_gt hh_pos)],
    by dsimp only [Y]; rw [add_sub_cancel, div_mul_cancel₀ _ (ne_of_gt hh_pos)],
    by dsimp only [Z]; rw [add_sub_cancel, div_mul_cancel₀ _ (ne_of_gt hh_pos)]⟩

end Erdos128Flag7
