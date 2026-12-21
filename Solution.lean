/-
Copyright 2026 Aleksei Voskresenskii.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Mathlib
public import Erdos128Const40

@[expose] public section

namespace Erdos128

/-- Unconditional all-`n` `1/40` sparse-halves theorem for Erdős Problem #128:
if every induced subgraph of `G` on at least `⌊n/2⌋` vertices (`2 * |V'| + 1 ≥ n`) has more than
`n^2 / 40` edges, then `G` contains a triangle. -/
theorem erdos_128_constant_40 (V : Type) [Fintype V] (G : SimpleGraph V)
    (hdense : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      40 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    ¬ G.CliqueFree 3 := by
  classical
  intro hcf
  have hdense50 : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := fun V' hV' => by
    have h := hdense V' hV'
    omega
  by_cases hn0 : Fintype.card V = 0
  · have h := hdense ∅ (by simp [hn0])
    have hempty : (G.induce (∅ : Set V)).edgeSet = ∅ := by
      ext e; rcases e with ⟨⟨_, hx⟩, _⟩; exact False.elim hx
    simp [hn0, hempty] at h
  have hn_pos : 0 < Fintype.card V := Nat.pos_of_ne_zero hn0
  by_cases h12 : 12 * G.edgeSet.ncard ≤ Fintype.card V ^ 2
  · exact erdos_128_exact_50_edge_le_twelfth V G hdense50 h12 hcf
  by_cases h5 : Fintype.card V ^ 2 ≤ 5 * G.edgeSet.ncard
  · exact erdos_128_exact_50_edge_dense V G hdense50 h5 hcf
  have hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      (1 / 40 : ℚ) * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by
    intro S hScard
    have hge : 2 * (S : Set V).ncard + 1 ≥ Fintype.card V := by
      rw [Set.ncard_coe_finset, hScard]; omega
    have hgt : Fintype.card V ^ 2 < 40 * (G.induce (S : Set V)).edgeSet.ncard := hdense (S : Set V) hge
    have hgt_q : ((Fintype.card V : ℚ) ^ 2) < 40 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by
      exact_mod_cast hgt
    linarith
  have hlo33 : 33 * (Fintype.card V : ℤ) ^ 2 ≤ 400 * (G.edgeSet.ncard : ℤ) := by
    have h12_z : (Fintype.card V : ℤ) ^ 2 < 12 * (G.edgeSet.ncard : ℤ) := by
      have : Fintype.card V ^ 2 < 12 * G.edgeSet.ncard := Nat.lt_of_not_ge h12
      exact_mod_cast this
    omega
  have hhi80 : 400 * (G.edgeSet.ncard : ℤ) ≤ 80 * (Fintype.card V : ℤ) ^ 2 := by
    have h5_z : 5 * (G.edgeSet.ncard : ℤ) < (Fintype.card V : ℤ) ^ 2 := by
      have : 5 * G.edgeSet.ncard < Fintype.card V ^ 2 := Nat.lt_of_not_ge h5
      exact_mod_cast this
    omega
  by_cases hS01 : 400 * (G.edgeSet.ncard : ℤ) ≤ 40 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S01.sd
      (by dsimp only [Erdos128Flag7.S01.sd]; omega) (by dsimp only [Erdos128Flag7.S01.sd]; exact hS01) Erdos128Flag7.S01.valid
  by_cases hS02 : 400 * (G.edgeSet.ncard : ℤ) ≤ 48 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S02.sd
      (by dsimp only [Erdos128Flag7.S02.sd]; omega) (by dsimp only [Erdos128Flag7.S02.sd]; exact hS02) Erdos128Flag7.S02.valid
  by_cases hS03 : 400 * (G.edgeSet.ncard : ℤ) ≤ 54 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S03.sd
      (by dsimp only [Erdos128Flag7.S03.sd]; omega) (by dsimp only [Erdos128Flag7.S03.sd]; exact hS03) Erdos128Flag7.S03.valid
  by_cases hS04 : 400 * (G.edgeSet.ncard : ℤ) ≤ 55 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S04.sd
      (by dsimp only [Erdos128Flag7.S04.sd]; omega) (by dsimp only [Erdos128Flag7.S04.sd]; exact hS04) Erdos128Flag7.S04.valid
  by_cases hS05 : 400 * (G.edgeSet.ncard : ℤ) ≤ 56 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S05.sd
      (by dsimp only [Erdos128Flag7.S05.sd]; omega) (by dsimp only [Erdos128Flag7.S05.sd]; exact hS05) Erdos128Flag7.S05.valid
  by_cases hS06 : 400 * (G.edgeSet.ncard : ℤ) ≤ 57 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S06.sd
      (by dsimp only [Erdos128Flag7.S06.sd]; omega) (by dsimp only [Erdos128Flag7.S06.sd]; exact hS06) Erdos128Flag7.S06.valid
  by_cases hS07 : 400 * (G.edgeSet.ncard : ℤ) ≤ 58 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S07.sd
      (by dsimp only [Erdos128Flag7.S07.sd]; omega) (by dsimp only [Erdos128Flag7.S07.sd]; exact hS07) Erdos128Flag7.S07.valid
  by_cases hS08 : 400 * (G.edgeSet.ncard : ℤ) ≤ 59 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S08.sd
      (by dsimp only [Erdos128Flag7.S08.sd]; omega) (by dsimp only [Erdos128Flag7.S08.sd]; exact hS08) Erdos128Flag7.S08.valid
  by_cases hS09 : 400 * (G.edgeSet.ncard : ℤ) ≤ 60 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S09.sd
      (by dsimp only [Erdos128Flag7.S09.sd]; omega) (by dsimp only [Erdos128Flag7.S09.sd]; exact hS09) Erdos128Flag7.S09.valid
  by_cases hS10 : 400 * (G.edgeSet.ncard : ℤ) ≤ 61 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S10.sd
      (by dsimp only [Erdos128Flag7.S10.sd]; omega) (by dsimp only [Erdos128Flag7.S10.sd]; exact hS10) Erdos128Flag7.S10.valid
  by_cases hS11 : 400 * (G.edgeSet.ncard : ℤ) ≤ 62 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S11.sd
      (by dsimp only [Erdos128Flag7.S11.sd]; omega) (by dsimp only [Erdos128Flag7.S11.sd]; exact hS11) Erdos128Flag7.S11.valid
  by_cases hS12 : 400 * (G.edgeSet.ncard : ℤ) ≤ 63 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S12.sd
      (by dsimp only [Erdos128Flag7.S12.sd]; omega) (by dsimp only [Erdos128Flag7.S12.sd]; exact hS12) Erdos128Flag7.S12.valid
  by_cases hS13 : 400 * (G.edgeSet.ncard : ℤ) ≤ 64 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S13.sd
      (by dsimp only [Erdos128Flag7.S13.sd]; omega) (by dsimp only [Erdos128Flag7.S13.sd]; exact hS13) Erdos128Flag7.S13.valid
  by_cases hS14 : 400 * (G.edgeSet.ncard : ℤ) ≤ 65 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S14.sd
      (by dsimp only [Erdos128Flag7.S14.sd]; omega) (by dsimp only [Erdos128Flag7.S14.sd]; exact hS14) Erdos128Flag7.S14.valid
  by_cases hS15 : 400 * (G.edgeSet.ncard : ℤ) ≤ 66 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S15.sd
      (by dsimp only [Erdos128Flag7.S15.sd]; omega) (by dsimp only [Erdos128Flag7.S15.sd]; exact hS15) Erdos128Flag7.S15.valid
  by_cases hS16 : 400 * (G.edgeSet.ncard : ℤ) ≤ 67 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S16.sd
      (by dsimp only [Erdos128Flag7.S16.sd]; omega) (by dsimp only [Erdos128Flag7.S16.sd]; exact hS16) Erdos128Flag7.S16.valid
  by_cases hS17 : 400 * (G.edgeSet.ncard : ℤ) ≤ 68 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S17.sd
      (by dsimp only [Erdos128Flag7.S17.sd]; omega) (by dsimp only [Erdos128Flag7.S17.sd]; exact hS17) Erdos128Flag7.S17.valid
  by_cases hS18 : 400 * (G.edgeSet.ncard : ℤ) ≤ 69 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S18.sd
      (by dsimp only [Erdos128Flag7.S18.sd]; omega) (by dsimp only [Erdos128Flag7.S18.sd]; exact hS18) Erdos128Flag7.S18.valid
  by_cases hS19 : 400 * (G.edgeSet.ncard : ℤ) ≤ 70 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S19.sd
      (by dsimp only [Erdos128Flag7.S19.sd]; omega) (by dsimp only [Erdos128Flag7.S19.sd]; exact hS19) Erdos128Flag7.S19.valid
  by_cases hS20 : 400 * (G.edgeSet.ncard : ℤ) ≤ 72 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S20.sd
      (by dsimp only [Erdos128Flag7.S20.sd]; omega) (by dsimp only [Erdos128Flag7.S20.sd]; exact hS20) Erdos128Flag7.S20.valid
  by_cases hS21 : 400 * (G.edgeSet.ncard : ℤ) ≤ 74 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S21.sd
      (by dsimp only [Erdos128Flag7.S21.sd]; omega) (by dsimp only [Erdos128Flag7.S21.sd]; exact hS21) Erdos128Flag7.S21.valid
  by_cases hS22 : 400 * (G.edgeSet.ncard : ℤ) ≤ 76 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S22.sd
      (by dsimp only [Erdos128Flag7.S22.sd]; omega) (by dsimp only [Erdos128Flag7.S22.sd]; exact hS22) Erdos128Flag7.S22.valid
  by_cases hS23 : 400 * (G.edgeSet.ncard : ℤ) ≤ 78 * (Fintype.card V : ℤ) ^ 2
  · exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S23.sd
      (by dsimp only [Erdos128Flag7.S23.sd]; omega) (by dsimp only [Erdos128Flag7.S23.sd]; exact hS23) Erdos128Flag7.S23.valid
  exact Erdos128Flag7.flag7_slice_contra G hcf hn_pos hmin Erdos128Flag7.S24.sd
    (by dsimp only [Erdos128Flag7.S24.sd]; omega) (by dsimp only [Erdos128Flag7.S24.sd]; omega) Erdos128Flag7.S24.valid

end Erdos128
