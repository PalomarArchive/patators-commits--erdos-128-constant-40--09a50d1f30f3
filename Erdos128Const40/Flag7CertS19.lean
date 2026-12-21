module

public import Erdos128Const40.Flag7CertDataS19

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace Erdos128Flag7.S19

open Erdos128Flag7

private theorem h_wr1 : checkWR1 sd = true := by decide
private theorem h_wr3_r0_c0 : allRange (fastWR3RawRow sd 0) 0 51 = true := by decide
private theorem h_wr3_r0_c1 : allRange (fastWR3RawRow sd 0) 51 21 = true := by decide
private theorem h_wr3_r0_all : allRange (fastWR3RawRow sd 0) 0 72 = true := by
  have h : allRange (fastWR3RawRow sd 0) 0 51 = true := h_wr3_r0_c0
  have h : allRange (fastWR3RawRow sd 0) 0 72 = true := allRange_append (fastWR3RawRow sd 0) 0 51 21 h h_wr3_r0_c1
  exact h
private theorem h_wr3_r0 : checkWR3RawB sd 0 = true := checkWR3RawB_of_allRange sd 0 h_wr3_r0_all
private theorem h_wr3_s0_f : fastCheckWR3SymB sd 0 = true := by decide
private theorem h_wr3_s0 : checkWR3SymB sd 0 = true := checkWR3SymB_of_fast sd 0 (by decide) h_wr3_s0_f
private theorem h_wr3_r1_c0 : allRange (fastWR3RawRow sd 1) 0 51 = true := by decide
private theorem h_wr3_r1_c1 : allRange (fastWR3RawRow sd 1) 51 21 = true := by decide
private theorem h_wr3_r1_all : allRange (fastWR3RawRow sd 1) 0 72 = true := by
  have h : allRange (fastWR3RawRow sd 1) 0 51 = true := h_wr3_r1_c0
  have h : allRange (fastWR3RawRow sd 1) 0 72 = true := allRange_append (fastWR3RawRow sd 1) 0 51 21 h h_wr3_r1_c1
  exact h
private theorem h_wr3_r1 : checkWR3RawB sd 1 = true := checkWR3RawB_of_allRange sd 1 h_wr3_r1_all
private theorem h_wr3_s1_f : fastCheckWR3SymB sd 1 = true := by decide
private theorem h_wr3_s1 : checkWR3SymB sd 1 = true := checkWR3SymB_of_fast sd 1 (by decide) h_wr3_s1_f
private theorem h_wr3_r2_c0 : allRange (fastWR3RawRow sd 2) 0 51 = true := by decide
private theorem h_wr3_r2_c1 : allRange (fastWR3RawRow sd 2) 51 21 = true := by decide
private theorem h_wr3_r2_all : allRange (fastWR3RawRow sd 2) 0 72 = true := by
  have h : allRange (fastWR3RawRow sd 2) 0 51 = true := h_wr3_r2_c0
  have h : allRange (fastWR3RawRow sd 2) 0 72 = true := allRange_append (fastWR3RawRow sd 2) 0 51 21 h h_wr3_r2_c1
  exact h
private theorem h_wr3_r2 : checkWR3RawB sd 2 = true := checkWR3RawB_of_allRange sd 2 h_wr3_r2_all
private theorem h_wr3_s2_f : fastCheckWR3SymB sd 2 = true := by decide
private theorem h_wr3_s2 : checkWR3SymB sd 2 = true := checkWR3SymB_of_fast sd 2 (by decide) h_wr3_s2_f
private theorem h_wr5_0_rf : fastCheckWR5RawB sd 0 = true := by decide
private theorem h_wr5_0_sf : fastCheckWR5SymB sd 0 = true := by decide
private theorem h_wr5_0 : (checkWR5RawB sd 0 && checkWR5SymB sd 0) = true := by
  rw [checkWR5RawB_of_fast sd 0 h_wr5_0_rf, checkWR5SymB_of_fast sd 0 (by decide) h_wr5_0_sf]; rfl
private theorem h_wr5_1_f : (fastCheckWR5RawB sd 1 && fastCheckWR5SymB sd 1) = true := by decide
private theorem h_wr5_1 : (checkWR5RawB sd 1 && checkWR5SymB sd 1) = true := by
  have h := h_wr5_1_f; rw [Bool.and_eq_true] at h
  rw [checkWR5RawB_of_fast sd 1 h.1, checkWR5SymB_of_fast sd 1 (by decide) h.2]; rfl
private theorem h_wr5_2_f : (fastCheckWR5RawB sd 2 && fastCheckWR5SymB sd 2) = true := by decide
private theorem h_wr5_2 : (checkWR5RawB sd 2 && checkWR5SymB sd 2) = true := by
  have h := h_wr5_2_f; rw [Bool.and_eq_true] at h
  rw [checkWR5RawB_of_fast sd 2 h.1, checkWR5SymB_of_fast sd 2 (by decide) h.2]; rfl
private theorem h_wr5_3_f : (fastCheckWR5RawB sd 3 && fastCheckWR5SymB sd 3) = true := by decide
private theorem h_wr5_3 : (checkWR5RawB sd 3 && checkWR5SymB sd 3) = true := by
  have h := h_wr5_3_f; rw [Bool.and_eq_true] at h
  rw [checkWR5RawB_of_fast sd 3 h.1, checkWR5SymB_of_fast sd 3 (by decide) h.2]; rfl
private theorem h_wr5_4_f : (fastCheckWR5RawB sd 4 && fastCheckWR5SymB sd 4) = true := by decide
private theorem h_wr5_4 : (checkWR5RawB sd 4 && checkWR5SymB sd 4) = true := by
  have h := h_wr5_4_f; rw [Bool.and_eq_true] at h
  rw [checkWR5RawB_of_fast sd 4 h.1, checkWR5SymB_of_fast sd 4 (by decide) h.2]; rfl
private theorem h_wr5_5_f : (fastCheckWR5RawB sd 5 && fastCheckWR5SymB sd 5) = true := by decide
private theorem h_wr5_5 : (checkWR5RawB sd 5 && checkWR5SymB sd 5) = true := by
  have h := h_wr5_5_f; rw [Bool.and_eq_true] at h
  rw [checkWR5RawB_of_fast sd 5 h.1, checkWR5SymB_of_fast sd 5 (by decide) h.2]; rfl
private theorem h_wr5_6_f : (fastCheckWR5RawB sd 6 && fastCheckWR5SymB sd 6) = true := by decide
private theorem h_wr5_6 : (checkWR5RawB sd 6 && checkWR5SymB sd 6) = true := by
  have h := h_wr5_6_f; rw [Bool.and_eq_true] at h
  rw [checkWR5RawB_of_fast sd 6 h.1, checkWR5SymB_of_fast sd 6 (by decide) h.2]; rfl
private theorem h_wr5_7_f : (fastCheckWR5RawB sd 7 && fastCheckWR5SymB sd 7) = true := by decide
private theorem h_wr5_7 : (checkWR5RawB sd 7 && checkWR5SymB sd 7) = true := by
  have h := h_wr5_7_f; rw [Bool.and_eq_true] at h
  rw [checkWR5RawB_of_fast sd 7 h.1, checkWR5SymB_of_fast sd 7 (by decide) h.2]; rfl
private theorem h_wr5_8_f : (fastCheckWR5RawB sd 8 && fastCheckWR5SymB sd 8) = true := by decide
private theorem h_wr5_8 : (checkWR5RawB sd 8 && checkWR5SymB sd 8) = true := by
  have h := h_wr5_8_f; rw [Bool.and_eq_true] at h
  rw [checkWR5RawB_of_fast sd 8 h.1, checkWR5SymB_of_fast sd 8 (by decide) h.2]; rfl
private theorem h_wr5_9_f : (fastCheckWR5RawB sd 9 && fastCheckWR5SymB sd 9) = true := by decide
private theorem h_wr5_9 : (checkWR5RawB sd 9 && checkWR5SymB sd 9) = true := by
  have h := h_wr5_9_f; rw [Bool.and_eq_true] at h
  rw [checkWR5RawB_of_fast sd 9 h.1, checkWR5SymB_of_fast sd 9 (by decide) h.2]; rfl
private theorem h_wr5_10_f : (fastCheckWR5RawB sd 10 && fastCheckWR5SymB sd 10) = true := by decide
private theorem h_wr5_10 : (checkWR5RawB sd 10 && checkWR5SymB sd 10) = true := by
  have h := h_wr5_10_f; rw [Bool.and_eq_true] at h
  rw [checkWR5RawB_of_fast sd 10 h.1, checkWR5SymB_of_fast sd 10 (by decide) h.2]; rfl
private theorem h_wr5_11_f : (fastCheckWR5RawB sd 11 && fastCheckWR5SymB sd 11) = true := by decide
private theorem h_wr5_11 : (checkWR5RawB sd 11 && checkWR5SymB sd 11) = true := by
  have h := h_wr5_11_f; rw [Bool.and_eq_true] at h
  rw [checkWR5RawB_of_fast sd 11 h.1, checkWR5SymB_of_fast sd 11 (by decide) h.2]; rfl
private theorem h_wr5_12_f : (fastCheckWR5RawB sd 12 && fastCheckWR5SymB sd 12) = true := by decide
private theorem h_wr5_12 : (checkWR5RawB sd 12 && checkWR5SymB sd 12) = true := by
  have h := h_wr5_12_f; rw [Bool.and_eq_true] at h
  rw [checkWR5RawB_of_fast sd 12 h.1, checkWR5SymB_of_fast sd 12 (by decide) h.2]; rfl
private theorem h_wr5_13_f : (fastCheckWR5RawB sd 13 && fastCheckWR5SymB sd 13) = true := by decide
private theorem h_wr5_13 : (checkWR5RawB sd 13 && checkWR5SymB sd 13) = true := by
  have h := h_wr5_13_f; rw [Bool.and_eq_true] at h
  rw [checkWR5RawB_of_fast sd 13 h.1, checkWR5SymB_of_fast sd 13 (by decide) h.2]; rfl
private theorem h_cmeta : checkCutsMeta sd = true := by decide
private theorem h_ed_0_meta : fastEd3Meta ed3_0 = true := by decide
private theorem h_ed_0_g_c0 : allRange (fastEd3Row ed3_0) 0 5 = true := by decide
private theorem h_ed_0_g_c1 : allRange (fastEd3Row ed3_0) 5 2 = true := by decide
private theorem h_ed_0_g_c2 : allRange (fastEd3Row ed3_0) 7 1 = true := by decide
private theorem h_ed_0_g_all : allRange (fastEd3Row ed3_0) 0 8 = true := by
  have h : allRange (fastEd3Row ed3_0) 0 5 = true := h_ed_0_g_c0
  have h : allRange (fastEd3Row ed3_0) 0 7 = true := allRange_append (fastEd3Row ed3_0) 0 5 2 h h_ed_0_g_c1
  have h : allRange (fastEd3Row ed3_0) 0 8 = true := allRange_append (fastEd3Row ed3_0) 0 7 1 h h_ed_0_g_c2
  exact h
private theorem h_ed_0 : checkEd3Cert ed3_0 = true := checkEd3Cert_of_allRange ed3_0 h_ed_0_meta h_ed_0_g_all
private theorem h_ed_1_meta : fastEd3Meta ed3_1 = true := by decide
private theorem h_ed_1_g_c0 : allRange (fastEd3Row ed3_1) 0 5 = true := by decide
private theorem h_ed_1_g_c1 : allRange (fastEd3Row ed3_1) 5 2 = true := by decide
private theorem h_ed_1_g_c2 : allRange (fastEd3Row ed3_1) 7 1 = true := by decide
private theorem h_ed_1_g_all : allRange (fastEd3Row ed3_1) 0 8 = true := by
  have h : allRange (fastEd3Row ed3_1) 0 5 = true := h_ed_1_g_c0
  have h : allRange (fastEd3Row ed3_1) 0 7 = true := allRange_append (fastEd3Row ed3_1) 0 5 2 h h_ed_1_g_c1
  have h : allRange (fastEd3Row ed3_1) 0 8 = true := allRange_append (fastEd3Row ed3_1) 0 7 1 h h_ed_1_g_c2
  exact h
private theorem h_ed_1 : checkEd3Cert ed3_1 = true := checkEd3Cert_of_allRange ed3_1 h_ed_1_meta h_ed_1_g_all
private theorem h_ed_2_meta : fastEd3Meta ed3_2 = true := by decide
private theorem h_ed_2_g_c0 : allRange (fastEd3Row ed3_2) 0 5 = true := by decide
private theorem h_ed_2_g_c1 : allRange (fastEd3Row ed3_2) 5 2 = true := by decide
private theorem h_ed_2_g_c2 : allRange (fastEd3Row ed3_2) 7 1 = true := by decide
private theorem h_ed_2_g_all : allRange (fastEd3Row ed3_2) 0 8 = true := by
  have h : allRange (fastEd3Row ed3_2) 0 5 = true := h_ed_2_g_c0
  have h : allRange (fastEd3Row ed3_2) 0 7 = true := allRange_append (fastEd3Row ed3_2) 0 5 2 h h_ed_2_g_c1
  have h : allRange (fastEd3Row ed3_2) 0 8 = true := allRange_append (fastEd3Row ed3_2) 0 7 1 h h_ed_2_g_c2
  exact h
private theorem h_ed_2 : checkEd3Cert ed3_2 = true := checkEd3Cert_of_allRange ed3_2 h_ed_2_meta h_ed_2_g_all
private theorem h_ne_0_meta : fastNe3Meta ne3_0 = true := by decide
private theorem h_ne_0_xs0 : allRange (fastNe3XRow ne3_0) 0 2 = true := by decide
private theorem h_ne_0_xs1 : allRange (fastNe3XRow ne3_0) 2 1 = true := by decide
private theorem h_ne_0_x3_c0 : allRange (fastNe3XY ne3_0 3) 0 3 = true := by decide
private theorem h_ne_0_x3_c1 : allRange (fastNe3XY ne3_0 3) 3 1 = true := by decide
private theorem h_ne_0_x3_all : allRange (fastNe3XY ne3_0 3) 0 4 = true := by
  have h : allRange (fastNe3XY ne3_0 3) 0 3 = true := h_ne_0_x3_c0
  have h : allRange (fastNe3XY ne3_0 3) 0 4 = true := allRange_append (fastNe3XY ne3_0 3) 0 3 1 h h_ne_0_x3_c1
  exact h
private theorem h_ne_0_xr3 : allRange (fastNe3XRow ne3_0) 3 1 = true := by
  dsimp only [allRange]; rw [fastNe3XRow_of_allRange ne3_0 3 h_ne_0_x3_all]; rfl
private theorem h_ne_0_x4_c0 : allRange (fastNe3XY ne3_0 4) 0 3 = true := by decide
private theorem h_ne_0_x4_c1 : allRange (fastNe3XY ne3_0 4) 3 1 = true := by decide
private theorem h_ne_0_x4_c2 : allRange (fastNe3XY ne3_0 4) 4 1 = true := by decide
private theorem h_ne_0_x4_all : allRange (fastNe3XY ne3_0 4) 0 5 = true := by
  have h : allRange (fastNe3XY ne3_0 4) 0 3 = true := h_ne_0_x4_c0
  have h : allRange (fastNe3XY ne3_0 4) 0 4 = true := allRange_append (fastNe3XY ne3_0 4) 0 3 1 h h_ne_0_x4_c1
  have h : allRange (fastNe3XY ne3_0 4) 0 5 = true := allRange_append (fastNe3XY ne3_0 4) 0 4 1 h h_ne_0_x4_c2
  exact h
private theorem h_ne_0_xr4 : allRange (fastNe3XRow ne3_0) 4 1 = true := by
  dsimp only [allRange]; rw [fastNe3XRow_of_allRange ne3_0 4 h_ne_0_x4_all]; rfl
private theorem h_ne_0_grid : allRange (fastNe3XRow ne3_0) 0 5 = true := by
  have h : allRange (fastNe3XRow ne3_0) 0 2 = true := h_ne_0_xs0
  have h : allRange (fastNe3XRow ne3_0) 0 3 = true := allRange_append (fastNe3XRow ne3_0) 0 2 1 h h_ne_0_xs1
  have h : allRange (fastNe3XRow ne3_0) 0 4 = true := allRange_append (fastNe3XRow ne3_0) 0 3 1 h h_ne_0_xr3
  have h : allRange (fastNe3XRow ne3_0) 0 5 = true := allRange_append (fastNe3XRow ne3_0) 0 4 1 h h_ne_0_xr4
  exact h
private theorem h_ne_0 : checkNe3Cert ne3_0 = true := checkNe3Cert_of_allRange ne3_0 h_ne_0_meta h_ne_0_grid
private theorem h_ne_1_meta : fastNe3Meta ne3_1 = true := by decide
private theorem h_ne_1_xs0 : allRange (fastNe3XRow ne3_1) 0 2 = true := by decide
private theorem h_ne_1_xs1 : allRange (fastNe3XRow ne3_1) 2 1 = true := by decide
private theorem h_ne_1_x3_c0 : allRange (fastNe3XY ne3_1 3) 0 3 = true := by decide
private theorem h_ne_1_x3_c1 : allRange (fastNe3XY ne3_1 3) 3 1 = true := by decide
private theorem h_ne_1_x3_all : allRange (fastNe3XY ne3_1 3) 0 4 = true := by
  have h : allRange (fastNe3XY ne3_1 3) 0 3 = true := h_ne_1_x3_c0
  have h : allRange (fastNe3XY ne3_1 3) 0 4 = true := allRange_append (fastNe3XY ne3_1 3) 0 3 1 h h_ne_1_x3_c1
  exact h
private theorem h_ne_1_xr3 : allRange (fastNe3XRow ne3_1) 3 1 = true := by
  dsimp only [allRange]; rw [fastNe3XRow_of_allRange ne3_1 3 h_ne_1_x3_all]; rfl
private theorem h_ne_1_x4_c0 : allRange (fastNe3XY ne3_1 4) 0 3 = true := by decide
private theorem h_ne_1_x4_c1 : allRange (fastNe3XY ne3_1 4) 3 1 = true := by decide
private theorem h_ne_1_x4_c2 : allRange (fastNe3XY ne3_1 4) 4 1 = true := by decide
private theorem h_ne_1_x4_all : allRange (fastNe3XY ne3_1 4) 0 5 = true := by
  have h : allRange (fastNe3XY ne3_1 4) 0 3 = true := h_ne_1_x4_c0
  have h : allRange (fastNe3XY ne3_1 4) 0 4 = true := allRange_append (fastNe3XY ne3_1 4) 0 3 1 h h_ne_1_x4_c1
  have h : allRange (fastNe3XY ne3_1 4) 0 5 = true := allRange_append (fastNe3XY ne3_1 4) 0 4 1 h h_ne_1_x4_c2
  exact h
private theorem h_ne_1_xr4 : allRange (fastNe3XRow ne3_1) 4 1 = true := by
  dsimp only [allRange]; rw [fastNe3XRow_of_allRange ne3_1 4 h_ne_1_x4_all]; rfl
private theorem h_ne_1_grid : allRange (fastNe3XRow ne3_1) 0 5 = true := by
  have h : allRange (fastNe3XRow ne3_1) 0 2 = true := h_ne_1_xs0
  have h : allRange (fastNe3XRow ne3_1) 0 3 = true := allRange_append (fastNe3XRow ne3_1) 0 2 1 h h_ne_1_xs1
  have h : allRange (fastNe3XRow ne3_1) 0 4 = true := allRange_append (fastNe3XRow ne3_1) 0 3 1 h h_ne_1_xr3
  have h : allRange (fastNe3XRow ne3_1) 0 5 = true := allRange_append (fastNe3XRow ne3_1) 0 4 1 h h_ne_1_xr4
  exact h
private theorem h_ne_1 : checkNe3Cert ne3_1 = true := checkNe3Cert_of_allRange ne3_1 h_ne_1_meta h_ne_1_grid
private theorem h_ne_2_meta : fastNe3Meta ne3_2 = true := by decide
private theorem h_ne_2_xs0 : allRange (fastNe3XRow ne3_2) 0 2 = true := by decide
private theorem h_ne_2_xs1 : allRange (fastNe3XRow ne3_2) 2 1 = true := by decide
private theorem h_ne_2_x3_c0 : allRange (fastNe3XY ne3_2 3) 0 3 = true := by decide
private theorem h_ne_2_x3_c1 : allRange (fastNe3XY ne3_2 3) 3 1 = true := by decide
private theorem h_ne_2_x3_all : allRange (fastNe3XY ne3_2 3) 0 4 = true := by
  have h : allRange (fastNe3XY ne3_2 3) 0 3 = true := h_ne_2_x3_c0
  have h : allRange (fastNe3XY ne3_2 3) 0 4 = true := allRange_append (fastNe3XY ne3_2 3) 0 3 1 h h_ne_2_x3_c1
  exact h
private theorem h_ne_2_xr3 : allRange (fastNe3XRow ne3_2) 3 1 = true := by
  dsimp only [allRange]; rw [fastNe3XRow_of_allRange ne3_2 3 h_ne_2_x3_all]; rfl
private theorem h_ne_2_x4_c0 : allRange (fastNe3XY ne3_2 4) 0 3 = true := by decide
private theorem h_ne_2_x4_c1 : allRange (fastNe3XY ne3_2 4) 3 1 = true := by decide
private theorem h_ne_2_x4_c2 : allRange (fastNe3XY ne3_2 4) 4 1 = true := by decide
private theorem h_ne_2_x4_all : allRange (fastNe3XY ne3_2 4) 0 5 = true := by
  have h : allRange (fastNe3XY ne3_2 4) 0 3 = true := h_ne_2_x4_c0
  have h : allRange (fastNe3XY ne3_2 4) 0 4 = true := allRange_append (fastNe3XY ne3_2 4) 0 3 1 h h_ne_2_x4_c1
  have h : allRange (fastNe3XY ne3_2 4) 0 5 = true := allRange_append (fastNe3XY ne3_2 4) 0 4 1 h h_ne_2_x4_c2
  exact h
private theorem h_ne_2_xr4 : allRange (fastNe3XRow ne3_2) 4 1 = true := by
  dsimp only [allRange]; rw [fastNe3XRow_of_allRange ne3_2 4 h_ne_2_x4_all]; rfl
private theorem h_ne_2_grid : allRange (fastNe3XRow ne3_2) 0 5 = true := by
  have h : allRange (fastNe3XRow ne3_2) 0 2 = true := h_ne_2_xs0
  have h : allRange (fastNe3XRow ne3_2) 0 3 = true := allRange_append (fastNe3XRow ne3_2) 0 2 1 h h_ne_2_xs1
  have h : allRange (fastNe3XRow ne3_2) 0 4 = true := allRange_append (fastNe3XRow ne3_2) 0 3 1 h h_ne_2_xr3
  have h : allRange (fastNe3XRow ne3_2) 0 5 = true := allRange_append (fastNe3XRow ne3_2) 0 4 1 h h_ne_2_xr4
  exact h
private theorem h_ne_2 : checkNe3Cert ne3_2 = true := checkNe3Cert_of_allRange ne3_2 h_ne_2_meta h_ne_2_grid
private theorem h_t105_0_f : fastCheckTab105B sd 0 = true := by decide
private theorem h_t105_0 : checkTab105B sd 0 = true := checkTab105B_of_fast sd 0 (by decide) h_t105_0_f
private theorem h_t105_1_f : fastCheckTab105B sd 1 = true := by decide
private theorem h_t105_1 : checkTab105B sd 1 = true := checkTab105B_of_fast sd 1 (by decide) h_t105_1_f
private theorem h_t105_2_f : fastCheckTab105B sd 2 = true := by decide
private theorem h_t105_2 : checkTab105B sd 2 = true := checkTab105B_of_fast sd 2 (by decide) h_t105_2_f
private theorem h_t210_c0 : allRange (fastTab210Row sd) 0 4 = true := by decide
private theorem h_t210_c1 : allRange (fastTab210Row sd) 4 4 = true := by decide
private theorem h_t210_c2 : allRange (fastTab210Row sd) 8 4 = true := by decide
private theorem h_t210_c3 : allRange (fastTab210Row sd) 12 4 = true := by decide
private theorem h_t210_c4 : allRange (fastTab210Row sd) 16 4 = true := by decide
private theorem h_t210_all : allRange (fastTab210Row sd) 0 20 = true := by
  have h : allRange (fastTab210Row sd) 0 4 = true := h_t210_c0
  have h : allRange (fastTab210Row sd) 0 8 = true := allRange_append (fastTab210Row sd) 0 4 4 h h_t210_c1
  have h : allRange (fastTab210Row sd) 0 12 = true := allRange_append (fastTab210Row sd) 0 8 4 h h_t210_c2
  have h : allRange (fastTab210Row sd) 0 16 = true := allRange_append (fastTab210Row sd) 0 12 4 h h_t210_c3
  have h : allRange (fastTab210Row sd) 0 20 = true := allRange_append (fastTab210Row sd) 0 16 4 h h_t210_c4
  exact h
private theorem h_t210 : checkTab210 sd = true := checkTab210_of_allRange sd h_t210_all
private theorem h_t21_0_F : fastCheckTab21Half sd 0 false = true := by decide
private theorem h_t21_0_T : fastCheckTab21Half sd 0 true = true := by decide
private theorem h_t21_0 : checkTab21B sd 0 = true := checkTab21B_of_fast_split sd 0 (by decide) h_t21_0_F h_t21_0_T
private theorem h_t21_1_f : fastCheckTab21B sd 1 = true := by decide
private theorem h_t21_1 : checkTab21B sd 1 = true := checkTab21B_of_fast sd 1 (by decide) h_t21_1_f
private theorem h_t21_2_f : fastCheckTab21B sd 2 = true := by decide
private theorem h_t21_2 : checkTab21B sd 2 = true := checkTab21B_of_fast sd 2 (by decide) h_t21_2_f
private theorem h_t21_3_f : fastCheckTab21B sd 3 = true := by decide
private theorem h_t21_3 : checkTab21B sd 3 = true := checkTab21B_of_fast sd 3 (by decide) h_t21_3_f
private theorem h_t21_4_f : fastCheckTab21B sd 4 = true := by decide
private theorem h_t21_4 : checkTab21B sd 4 = true := checkTab21B_of_fast sd 4 (by decide) h_t21_4_f
private theorem h_t21_5_f : fastCheckTab21B sd 5 = true := by decide
private theorem h_t21_5 : checkTab21B sd 5 = true := checkTab21B_of_fast sd 5 (by decide) h_t21_5_f
private theorem h_t21_6_f : fastCheckTab21B sd 6 = true := by decide
private theorem h_t21_6 : checkTab21B sd 6 = true := checkTab21B_of_fast sd 6 (by decide) h_t21_6_f
private theorem h_t21_7_f : fastCheckTab21B sd 7 = true := by decide
private theorem h_t21_7 : checkTab21B sd 7 = true := checkTab21B_of_fast sd 7 (by decide) h_t21_7_f
private theorem h_t21_8_f : fastCheckTab21B sd 8 = true := by decide
private theorem h_t21_8 : checkTab21B sd 8 = true := checkTab21B_of_fast sd 8 (by decide) h_t21_8_f
private theorem h_t21_9_f : fastCheckTab21B sd 9 = true := by decide
private theorem h_t21_9 : checkTab21B sd 9 = true := checkTab21B_of_fast sd 9 (by decide) h_t21_9_f
private theorem h_t21_10_f : fastCheckTab21B sd 10 = true := by decide
private theorem h_t21_10 : checkTab21B sd 10 = true := checkTab21B_of_fast sd 10 (by decide) h_t21_10_f
private theorem h_t21_11_f : fastCheckTab21B sd 11 = true := by decide
private theorem h_t21_11 : checkTab21B sd 11 = true := checkTab21B_of_fast sd 11 (by decide) h_t21_11_f
private theorem h_t21_12_f : fastCheckTab21B sd 12 = true := by decide
private theorem h_t21_12 : checkTab21B sd 12 = true := checkTab21B_of_fast sd 12 (by decide) h_t21_12_f
private theorem h_t21_13_f : fastCheckTab21B sd 13 = true := by decide
private theorem h_t21_13 : checkTab21B sd 13 = true := checkTab21B_of_fast sd 13 (by decide) h_t21_13_f
private theorem h_slk_c0 : fastCheckSlack7 sd 0 18 = true := by decide
private theorem h_slk_c1 : fastCheckSlack7 sd 18 18 = true := by decide
private theorem h_slk_c2 : fastCheckSlack7 sd 36 18 = true := by decide
private theorem h_slk_c3 : fastCheckSlack7 sd 54 18 = true := by decide
private theorem h_slk_c4 : fastCheckSlack7 sd 72 18 = true := by decide
private theorem h_slk_c5 : fastCheckSlack7 sd 90 17 = true := by decide
private theorem h_slk0 : checkSlack7 sd 0 36 = true :=
  checkSlack7_append sd 0 18 18 (checkSlack7_of_fast sd 0 18 (by decide) h_slk_c0) (checkSlack7_of_fast sd 18 18 (by decide) h_slk_c1)
private theorem h_slk1 : checkSlack7 sd 36 36 = true :=
  checkSlack7_append sd 36 18 18 (checkSlack7_of_fast sd 36 18 (by decide) h_slk_c2) (checkSlack7_of_fast sd 54 18 (by decide) h_slk_c3)
private theorem h_slk2 : checkSlack7 sd 72 35 = true :=
  checkSlack7_append sd 72 18 17 (checkSlack7_of_fast sd 72 18 (by decide) h_slk_c4) (checkSlack7_of_fast sd 90 17 (by decide) h_slk_c5)

private theorem h_wr3 : checkAllWR3 sd = true := by
  have hr : List.range 3 = [0, 1, 2] := rfl
  dsimp only [checkAllWR3]; rw [hr]; dsimp only [List.all]
  rw [h_wr3_r0, h_wr3_s0, h_wr3_r1, h_wr3_s1, h_wr3_r2, h_wr3_s2]; rfl

private theorem h_wr5 : checkAllWR5 sd = true := by
  have hr : List.range 14 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := rfl
  dsimp only [checkAllWR5]; rw [hr]; dsimp only [List.all]
  rw [h_wr5_0, h_wr5_1, h_wr5_2, h_wr5_3, h_wr5_4, h_wr5_5, h_wr5_6,
      h_wr5_7, h_wr5_8, h_wr5_9, h_wr5_10, h_wr5_11, h_wr5_12, h_wr5_13]; rfl

private theorem h_t105 : checkAllTab105 sd = true := by
  have hr : List.range 3 = [0, 1, 2] := rfl
  dsimp only [checkAllTab105]; rw [hr]; dsimp only [List.all]
  rw [h_t105_0, h_t105_1, h_t105_2]; rfl

private theorem h_t21 : checkAllTab21 sd = true := by
  have hr : List.range 14 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := rfl
  dsimp only [checkAllTab21]; rw [hr]; dsimp only [List.all]
  rw [h_t21_0, h_t21_1, h_t21_2, h_t21_3, h_t21_4, h_t21_5, h_t21_6,
      h_t21_7, h_t21_8, h_t21_9, h_t21_10, h_t21_11, h_t21_12, h_t21_13]; rfl

private theorem h_all_ed3 : checkAllEd3 sd = true := by
  dsimp only [checkAllEd3, sd, List.all]; rw [h_ed_0, h_ed_1, h_ed_2]; rfl

private theorem h_all_ne3 : checkAllNe3 sd = true := by
  dsimp only [checkAllNe3, sd, List.all]; rw [h_ne_0, h_ne_1, h_ne_2]; rfl

private theorem h_all_slk : checkAllSlack7 sd = true := by
  dsimp only [checkAllSlack7]; rw [h_slk0, h_slk1, h_slk2]; rfl

theorem valid : checkSliceAll sd = true := by
  dsimp only [checkSliceAll]
  rw [h_wr1, h_wr3, h_wr5, h_cmeta, h_all_ed3, h_all_ne3, h_t105, h_t210, h_t21, h_all_slk]
  rfl

end Erdos128Flag7.S19
