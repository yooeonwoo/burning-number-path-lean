/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import BurningPath.Defs
import Mathlib

/-!
# Burning Number of Paths

Proof of `BurningNumberConjecture.burning_number_conjecture.variants.path`
(Bonato–Janssen–Roshanbin 2016): for every `n ≥ 1`, `burningNumber (pathGraph n) = ⌈√n⌉₊`.
-/

namespace BurningPathProof

open BurningNumberConjecture SimpleGraph

/-- Construct a walk of length `d` in `pathGraph n` from `u` to `v` when `u + d = v`. -/
private lemma exists_walk_of_add {n : ℕ} :
    ∀ (d : ℕ) (u v : Fin n), u.val + d = v.val →
      ∃ p : (SimpleGraph.pathGraph n).Walk u v, p.length = d
  | 0, u, v, h => by
    have huv : u = v := Fin.ext (by omega)
    subst huv
    exact ⟨Walk.nil, rfl⟩
  | d + 1, u, v, h => by
    let w : Fin n := ⟨u.val + 1, by omega⟩
    have hadj : (SimpleGraph.pathGraph n).Adj u w := by
      rw [SimpleGraph.pathGraph_adj]
      left
      rfl
    obtain ⟨p, hp⟩ := exists_walk_of_add d w v (by change u.val + 1 + d = v.val; omega)
    exact ⟨Walk.cons hadj p, by simp [hp]⟩

/-- Construct a walk of exact length `|u - v|` between any two vertices of `pathGraph n`. -/
private lemma exists_walk_exact {n : ℕ} (u v : Fin n) :
    ∃ p : (SimpleGraph.pathGraph n).Walk u v,
      p.length = Int.natAbs ((u : ℤ) - (v : ℤ)) := by
  by_cases h : u.val ≤ v.val
  · obtain ⟨p, hp⟩ := exists_walk_of_add (v.val - u.val) u v (by omega)
    refine ⟨p, ?_⟩
    rw [hp]
    omega
  · obtain ⟨p, hp⟩ := exists_walk_of_add (u.val - v.val) v u (by omega)
    refine ⟨p.reverse, ?_⟩
    rw [Walk.length_reverse, hp]
    omega

/-- Any two vertices in `pathGraph n` are reachable from one another. -/
private lemma pathGraph_reachable {n : ℕ} (u v : Fin n) :
    (SimpleGraph.pathGraph n).Reachable u v := by
  obtain ⟨p, -⟩ := exists_walk_exact u v
  exact ⟨p⟩

/-- Every walk in `pathGraph n` has length at least `|u - v|`. -/
private lemma natAbs_sub_le_walk_length {n : ℕ} {u v : Fin n}
    (p : (SimpleGraph.pathGraph n).Walk u v) :
    Int.natAbs ((u : ℤ) - (v : ℤ)) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj p' ih =>
    rw [SimpleGraph.pathGraph_adj] at hadj
    simp only [Walk.length_cons]
    omega

/-- The exact graph distance in `pathGraph n` is `|u - v|`. -/
private lemma pathGraph_dist {n : ℕ} (u v : Fin n) :
    (SimpleGraph.pathGraph n).dist u v = Int.natAbs ((u : ℤ) - (v : ℤ)) := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_exact u v
    exact hp ▸ SimpleGraph.dist_le p
  · obtain ⟨p, hp⟩ := (pathGraph_reachable u v).exists_walk_length_eq_dist
    exact hp ▸ natAbs_sub_le_walk_length p

/-- Sum of the first `m` odd numbers equals `m ^ 2`. -/
private lemma sum_range_odd (m : ℕ) :
    ∑ j ∈ Finset.range m, (2 * j + 1) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Upper bound: `pathGraph n` has a burning sequence of length `⌈√n⌉₊`. -/
private lemma exists_burningSequence_ceil_sqrt (n : ℕ) (hn : 1 ≤ n) :
    ∃ x : Fin ⌈Real.sqrt n⌉₊ → Fin n,
      IsBurningSequence (SimpleGraph.pathGraph n) x := by
  set k : ℕ := ⌈Real.sqrt n⌉₊
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hle_sq : n ≤ k ^ 2 := by
    have h1 : Real.sqrt n ≤ (k : ℝ) := Nat.le_ceil _
    have h2 : (n : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (n : ℝ)) h1 2
      rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
    exact_mod_cast h2
  let x : Fin k → Fin n := fun i =>
    ⟨min (n - 1) (k ^ 2 - (k - i.val) ^ 2 + (k - 1 - i.val)), by omega⟩
  refine ⟨x, fun v => ?_⟩
  set m : ℕ := Nat.sqrt (k ^ 2 - 1 - v.val)
  have hm_le : m * m ≤ k ^ 2 - 1 - v.val := Nat.sqrt_le _
  have hm_lt : k ^ 2 - 1 - v.val < (m + 1) * (m + 1) := Nat.lt_succ_sqrt _
  have hm_lt_k : m < k := by
    by_contra h
    push Not at h
    have hkk : k * k ≤ m * m := Nat.mul_le_mul h h
    have hk2 : k ^ 2 = k * k := sq k
    have hv : v.val < k ^ 2 := lt_of_lt_of_le v.isLt hle_sq
    omega
  let i : Fin k := ⟨k - 1 - m, by omega⟩
  have hki : k - i.val = m + 1 := by
    change k - (k - 1 - m) = m + 1
    omega
  have hk1i : k - 1 - i.val = m := by
    change k - 1 - (k - 1 - m) = m
    omega
  have hsq_le : (m + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hv_lt_k2 : v.val < k ^ 2 := lt_of_lt_of_le v.isLt hle_sq
  have hm1_sq : (m + 1) ^ 2 = (m + 1) * (m + 1) := sq (m + 1)
  have hm1_exp : (m + 1) ^ 2 = m * m + 2 * m + 1 := by ring
  have hlow : k ^ 2 - (m + 1) ^ 2 ≤ v.val := by
    omega
  have hhigh : v.val ≤ k ^ 2 - (m + 1) ^ 2 + 2 * m := by
    omega
  have hdist : Int.natAbs (((x i : Fin n) : ℤ) - (v : ℤ)) ≤ m := by
    have hxi : (x i).val = min (n - 1) (k ^ 2 - (m + 1) ^ 2 + m) := by
      simp [x, hki, hk1i]
    have hv_le : v.val ≤ n - 1 := by omega
    omega
  refine ⟨i, pathGraph_reachable (x i) v, ?_⟩
  rw [pathGraph_dist]
  omega

/-- Lower bound: any burning sequence of `pathGraph n` of length `k` satisfies `n ≤ k ^ 2`. -/
private lemma le_sq_of_isBurningSequence {n k : ℕ} {x : Fin k → Fin n}
    (hx : IsBurningSequence (SimpleGraph.pathGraph n) x) :
    n ≤ k ^ 2 := by
  let B : Fin k → Finset (Fin n) := fun i =>
    Finset.univ.filter (fun v => Int.natAbs (((x i : Fin n) : ℤ) - (v : ℤ)) ≤ k - 1 - i.val)
  have hcover : (Finset.univ : Finset (Fin n)) ⊆ Finset.univ.biUnion B := by
    intro v _
    obtain ⟨i, _, hlt⟩ := hx v
    rw [pathGraph_dist] at hlt
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hB_card : ∀ i : Fin k, (B i).card ≤ 2 * (k - 1 - i.val) + 1 := by
    intro i
    let f : Fin n → ℕ := fun v => v.val + (k - 1 - i.val) - (x i).val
    have hmaps : Set.MapsTo f (B i : Set (Fin n))
        (Finset.range (2 * (k - 1 - i.val) + 1) : Set ℕ) := by
      intro v hv
      simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_coe, Finset.mem_range, f]
      omega
    have hinj : Set.InjOn f (B i : Set (Fin n)) := by
      intro v₁ hv₁ v₂ hv₂ hfeq
      simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      simp only [f] at hfeq
      exact Fin.ext (by omega)
    have hle := Finset.card_le_card_of_injOn f hmaps hinj
    simpa [Finset.card_range] using hle
  have hsum : ∑ i : Fin k, (2 * (k - 1 - i.val) + 1) = k ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => 2 * (k - 1 - j) + 1) k]
    rw [Finset.sum_range_reflect (fun j => 2 * j + 1) k]
    exact sum_range_odd k
  calc
    n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ (Finset.univ.biUnion B).card := Finset.card_le_card hcover
    _ ≤ ∑ i : Fin k, (B i).card := Finset.card_biUnion_le
    _ ≤ ∑ i : Fin k, (2 * (k - 1 - i.val) + 1) := Finset.sum_le_sum (fun i _ => hB_card i)
    _ = k ^ 2 := hsum

public theorem burning_number_path (n : ℕ) (hn : 1 ≤ n) :
    burningNumber (SimpleGraph.pathGraph n) = ⌈Real.sqrt n⌉₊ := by
  have hne : {k | ∃ x : Fin k → Fin n, IsBurningSequence (SimpleGraph.pathGraph n) x}.Nonempty :=
    ⟨⌈Real.sqrt n⌉₊, exists_burningSequence_ceil_sqrt n hn⟩
  apply le_antisymm
  · exact Nat.sInf_le (exists_burningSequence_ceil_sqrt n hn)
  · refine le_csInf hne ?_
    rintro k ⟨x, hx⟩
    have hle : n ≤ k ^ 2 := le_sq_of_isBurningSequence hx
    rw [Nat.ceil_le]
    have hleR : (n : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hle
    exact (Real.sqrt_le_left (Nat.cast_nonneg k)).mpr hleR

end BurningPathProof
