/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Complete, zero-`sorry`, zero-`native_decide` proof of:
  `Arxiv.«0805.3777».isGenericRank_matrix`
-/
module

public import UpstreamDefs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace MatrixGenericRankProof

open Arxiv.«0805.3777» Filter Topology

/-! ### 1. 1D and 2D `HolorIndex` constructors and cases -/

def mkIdx1 {d : ℕ} (i : Fin d) : HolorIndex [d] :=
  ⟨[i.1], List.Forall₂.cons i.2 List.Forall₂.nil⟩

def mkIdx2 {m n : ℕ} (i : Fin m) (j : Fin n) : HolorIndex [m, n] :=
  ⟨[i.1, j.1], List.Forall₂.cons i.2 (List.Forall₂.cons j.2 List.Forall₂.nil)⟩

lemma mkIdx2_inj {m n : ℕ} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n}
    (h : mkIdx2 i₁ j₁ = mkIdx2 i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hval : [i₁.1, j₁.1] = [i₂.1, j₂.1] := congrArg Subtype.val h
  injection hval with hi htail
  injection htail with hj _
  exact ⟨Fin.ext hi, Fin.ext hj⟩

lemma holorIndex1_eq {d : ℕ} (idx : HolorIndex [d]) :
    ∃ i : Fin d, idx = mkIdx1 i := by
  rcases idx with ⟨is, h⟩
  cases h with
  | cons ha hrest =>
    cases hrest with
    | nil =>
      exact ⟨⟨_, ha⟩, rfl⟩

lemma holorIndex2_eq {m n : ℕ} (idx : HolorIndex [m, n]) :
    ∃ (i : Fin m) (j : Fin n), idx = mkIdx2 i j := by
  rcases idx with ⟨is, h⟩
  cases h with
  | cons ha hrest =>
    cases hrest with
    | cons hb hnil =>
      cases hnil with
      | nil =>
        exact ⟨⟨_, ha⟩, ⟨_, hb⟩, rfl⟩

lemma mkIdx2_take {m n : ℕ} (i : Fin m) (j : Fin n) :
    HolorIndex.take (ds₁ := [m]) (ds₂ := [n]) (mkIdx2 i j) = mkIdx1 i := by
  apply Subtype.ext
  rfl

lemma mkIdx2_drop {m n : ℕ} (i : Fin m) (j : Fin n) :
    HolorIndex.drop (ds₁ := [m]) (ds₂ := [n]) (mkIdx2 i j) = mkIdx1 j := by
  apply Subtype.ext
  rfl

@[simp]
lemma holor_mul_mkIdx2 {m n : ℕ} (u : Holor ℂ [m]) (v : Holor ℂ [n])
    (i : Fin m) (j : Fin n) :
    Holor.mul u v (mkIdx2 i j) = u (mkIdx1 i) * v (mkIdx1 j) := by
  change u (HolorIndex.take (ds₁ := [m]) (ds₂ := [n]) (mkIdx2 i j)) *
    v (HolorIndex.drop (ds₁ := [m]) (ds₂ := [n]) (mkIdx2 i j)) = _
  rw [mkIdx2_take, mkIdx2_drop]

/-! ### 2. Empty case (`m = 0 ∨ n = 0`) -/

lemma holorIndex2_isEmpty_of_zero {m n : ℕ} (h : m = 0 ∨ n = 0) :
    IsEmpty (HolorIndex [m, n]) := by
  refine ⟨fun idx => ?_⟩
  rcases holorIndex2_eq idx with ⟨i, j, _⟩
  rcases h with rfl | rfl
  · exact Fin.elim0 i
  · exact Fin.elim0 j

lemma cprank_zero_holor {ds : List ℕ} : (0 : Holor ℂ ds).cprank = 0 := by
  classical
  unfold Holor.cprank
  exact Nat.le_zero.mp (Nat.find_min' _ Holor.CPRankMax.zero)

/-! ### 3. CP-rank upper bound `T.cprank ≤ min m n` via slicing and transpose symmetry -/

lemma cprankMax1_singleton {d : ℕ} (T : Holor ℂ [d]) : Holor.CPRankMax1 T := by
  let S : Holor ℂ [] := fun _ => 1
  have h : Holor.mul T S = T := by
    funext idx
    change T (HolorIndex.take (ds₁ := [d]) (ds₂ := []) idx) * 1 = T idx
    rw [mul_one]
    congr 1
    rcases holorIndex1_eq idx with ⟨i, rfl⟩
    apply Subtype.ext
    rfl
  exact h ▸ Holor.CPRankMax1.cons T S (Holor.CPRankMax1.nil S)

lemma cprankMax_two_left {m n : ℕ} (T : Holor ℂ [m, n]) :
    Holor.CPRankMax m T := by
  have hv (i : {j // j ∈ Finset.range m}) :
      Holor.CPRankMax 1
        (Holor.mul (Holor.unitVec m i.1) (Holor.slice T i.1 (Finset.mem_range.mp i.2))) :=
    Holor.cprankMax_mul 1 _ _
      (Holor.cprankMax_1 (cprankMax1_singleton (Holor.slice T i.1 (Finset.mem_range.mp i.2))))
  have h := Holor.cprankMax_sum (Finset.range m).attach
    (fun i => Holor.mul (Holor.unitVec m i.1) (Holor.slice T i.1 (Finset.mem_range.mp i.2)))
    (fun i _ => hv i)
  simpa only [Finset.card_attach, Finset.card_range, Nat.mul_one, Holor.sum_unitVec_mul_slice]
    using h

def swapIdx {m n : ℕ} (idx : HolorIndex [m, n]) : HolorIndex [n, m] :=
  match idx with
  | ⟨a :: b :: [], h⟩ =>
    ⟨[b, a], List.Forall₂.cons
      (by cases h with | cons _ h1 => cases h1 with | cons hb _ => exact hb)
      (List.Forall₂.cons
        (by cases h with | cons ha _ => exact ha)
        List.Forall₂.nil)⟩
  | ⟨[], h⟩ => by exfalso; cases h
  | ⟨[_], h⟩ => by exfalso; cases h with | cons _ h1 => cases h1
  | ⟨_ :: _ :: _ :: _, h⟩ => by
    exfalso
    cases h with | cons _ h1 => cases h1 with | cons _ h2 => cases h2

@[simp]
lemma swapIdx_mkIdx2 {m n : ℕ} (i : Fin m) (j : Fin n) :
    swapIdx (mkIdx2 i j) = mkIdx2 j i := rfl

def swapHolor {m n : ℕ} (T : Holor ℂ [m, n]) : Holor ℂ [n, m] :=
  fun idx => T (swapIdx idx)

@[simp]
lemma swapHolor_zero {m n : ℕ} : swapHolor (0 : Holor ℂ [m, n]) = 0 := rfl

@[simp]
lemma swapHolor_add {m n : ℕ} (T₁ T₂ : Holor ℂ [m, n]) :
    swapHolor (T₁ + T₂) = swapHolor T₁ + swapHolor T₂ := rfl

@[simp]
lemma swapHolor_swapHolor {m n : ℕ} (T : Holor ℂ [m, n]) :
    swapHolor (swapHolor T) = T := by
  funext idx
  rcases holorIndex2_eq idx with ⟨i, j, rfl⟩
  rfl

lemma cprankMax1_two_iff {m n : ℕ} {S : Holor ℂ [m, n]} (h : Holor.CPRankMax1 S) :
    ∃ (u : Holor ℂ [m]) (v : Holor ℂ [n]), S = Holor.mul u v := by
  cases h with
  | cons u v _ => exact ⟨u, v, rfl⟩

lemma cprankMax1_swapHolor {n m : ℕ} {S : Holor ℂ [n, m]} (h : Holor.CPRankMax1 S) :
    Holor.CPRankMax1 (swapHolor S) := by
  rcases cprankMax1_two_iff h with ⟨x, y, rfl⟩
  have hswap : swapHolor (Holor.mul x y) = Holor.mul y x := by
    funext idx
    rcases holorIndex2_eq idx with ⟨i, j, rfl⟩
    change Holor.mul x y (mkIdx2 j i) = Holor.mul y x (mkIdx2 i j)
    simp [mul_comm]
  rw [hswap]
  exact Holor.CPRankMax1.cons y x (cprankMax1_singleton x)

lemma cprankMax_swapHolor {n m : ℕ} :
    ∀ {k : ℕ} {S : Holor ℂ [n, m]}, Holor.CPRankMax k S → Holor.CPRankMax k (swapHolor S)
  | 0, _, Holor.CPRankMax.zero => by
    rw [swapHolor_zero]
    exact Holor.CPRankMax.zero
  | k + 1, _, Holor.CPRankMax.succ _ S₁ S₂ h₁ h₂ => by
    rw [swapHolor_add]
    exact Holor.CPRankMax.succ k (swapHolor S₁) (swapHolor S₂)
      (cprankMax1_swapHolor h₁) (cprankMax_swapHolor h₂)

lemma cprank_le_min {m n : ℕ} (T : Holor ℂ [m, n]) : T.cprank ≤ min m n := by
  classical
  refine le_min ?_ ?_
  · unfold Holor.cprank
    exact Nat.find_min' _ (cprankMax_two_left T)
  · unfold Holor.cprank
    have hswap : Holor.CPRankMax n (swapHolor T) := cprankMax_two_left (swapHolor T)
    have hT : Holor.CPRankMax n T := by
      simpa only [swapHolor_swapHolor] using cprankMax_swapHolor hswap
    exact Nat.find_min' _ hT

/-! ### 4. Top-left `r × r` minor factorization and CP-rank lower bound -/

def embLeft (m n : ℕ) (i : Fin (min m n)) : Fin m :=
  ⟨i.1, lt_of_lt_of_le i.2 (Nat.min_le_left m n)⟩

def embRight (m n : ℕ) (j : Fin (min m n)) : Fin n :=
  ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right m n)⟩

lemma embLeft_inj {m n : ℕ} {i₁ i₂ : Fin (min m n)} (h : embLeft m n i₁ = embLeft m n i₂) :
    i₁ = i₂ := by
  have hv : (embLeft m n i₁).1 = (embLeft m n i₂).1 := congrArg Fin.val h
  exact Fin.ext hv

lemma embRight_inj {m n : ℕ} {j₁ j₂ : Fin (min m n)} (h : embRight m n j₁ = embRight m n j₂) :
    j₁ = j₂ := by
  have hv : (embRight m n j₁).1 = (embRight m n j₂).1 := congrArg Fin.val h
  exact Fin.ext hv

def topLeftMinor {m n : ℕ} (T : Holor ℂ [m, n]) : Matrix (Fin (min m n)) (Fin (min m n)) ℂ :=
  fun i j => T (mkIdx2 (embLeft m n i) (embRight m n j))

@[simp]
lemma topLeftMinor_zero {m n : ℕ} : topLeftMinor (0 : Holor ℂ [m, n]) = 0 := rfl

@[simp]
lemma topLeftMinor_add {m n : ℕ} (T₁ T₂ : Holor ℂ [m, n]) :
    topLeftMinor (T₁ + T₂) = topLeftMinor T₁ + topLeftMinor T₂ := rfl

@[simp]
lemma topLeftMinor_smul {m n : ℕ} (c : ℂ) (T : Holor ℂ [m, n]) :
    topLeftMinor (c • T) = c • topLeftMinor T := rfl

lemma topLeftMinor_factor_of_cprankMax {m n : ℕ} :
    ∀ {k : ℕ} {T : Holor ℂ [m, n]}, Holor.CPRankMax k T →
      ∃ (P : Matrix (Fin (min m n)) (Fin k) ℂ) (Q : Matrix (Fin k) (Fin (min m n)) ℂ),
        topLeftMinor T = P * Q
  | 0, _, Holor.CPRankMax.zero =>
    ⟨0, 0, by ext i j; simp [Matrix.mul_apply]⟩
  | k + 1, _, Holor.CPRankMax.succ _ S₁ S₂ h₁ h₂ => by
    rcases cprankMax1_two_iff h₁ with ⟨u, v, hS₁⟩
    rcases topLeftMinor_factor_of_cprankMax h₂ with ⟨P, Q, hPQ⟩
    let P' : Matrix (Fin (min m n)) (Fin (k + 1)) ℂ :=
      fun i t => Fin.cases (u (mkIdx1 (embLeft m n i))) (fun t' => P i t') t
    let Q' : Matrix (Fin (k + 1)) (Fin (min m n)) ℂ :=
      fun t j => Fin.cases (v (mkIdx1 (embRight m n j))) (fun t' => Q t' j) t
    refine ⟨P', Q', ?_⟩
    ext i j
    have hmul : (P' * Q') i j =
        u (mkIdx1 (embLeft m n i)) * v (mkIdx1 (embRight m n j)) + (P * Q) i j := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp [P', Q', Matrix.mul_apply]
    have htop : topLeftMinor (S₁ + S₂) i j =
        u (mkIdx1 (embLeft m n i)) * v (mkIdx1 (embRight m n j)) + (P * Q) i j := by
      rw [topLeftMinor_add, Matrix.add_apply, hS₁, hPQ]
      simp [topLeftMinor]
    rw [htop, hmul]

lemma min_le_cprank_of_det_ne_zero {m n : ℕ} {T : Holor ℂ [m, n]}
    (hdet : (topLeftMinor T).det ≠ 0) : min m n ≤ T.cprank := by
  classical
  have hspec : Holor.CPRankMax T.cprank T := by
    unfold Holor.cprank
    exact Nat.find_spec (p := fun k => Holor.CPRankMax k T)
      ⟨[m, n].prod, Holor.cprankMax_upper_bound T⟩
  rcases topLeftMinor_factor_of_cprankMax hspec with ⟨P, Q, hPQ⟩
  have hPQ_det : IsUnit (P * Q).det := (hPQ ▸ hdet).isUnit
  have hPQ_unit : IsUnit (P * Q) := (Matrix.isUnit_iff_isUnit_det (P * Q)).mpr hPQ_det
  have hinj_PQ : Function.Injective (P * Q).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hPQ_unit
  have hinj_Q : Function.Injective Q.mulVecLin := by
    intro x y hxy
    apply hinj_PQ
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change P.mulVec (Q.mulVecLin x) = P.mulVec (Q.mulVecLin y)
    rw [hxy]
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj_Q
  simpa [Module.finrank_pi] using hfin

/-! ### 5. Openness and density of `{T | (topLeftMinor T).det ≠ 0}` -/

lemma continuous_sum_complex {X α : Type*} [TopologicalSpace X] (s : Finset α)
    (f : α → X → ℂ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X => (0 : ℂ))
  | insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x => ∑ b ∈ s, f b x) :=
      ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have hsum : Continuous (fun x => f a x + ∑ b ∈ s, f b x) := h1.add h2
    simpa only [Finset.sum_insert ha] using hsum

lemma continuous_prod_complex {X α : Type*} [TopologicalSpace X] (s : Finset α)
    (f : α → X → ℂ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x => ∏ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X => (1 : ℂ))
  | insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x => ∏ b ∈ s, f b x) :=
      ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have hprod : Continuous (fun x => f a x * ∏ b ∈ s, f b x) := h1.mul h2
    simpa only [Finset.prod_insert ha] using hprod

lemma continuous_topLeftMinor_det (m n : ℕ) :
    Continuous (fun T : Holor ℂ [m, n] => (topLeftMinor T).det) := by
  classical
  simp only [Matrix.det_apply']
  refine continuous_sum_complex _ _ fun σ _ => ?_
  refine Continuous.mul continuous_const ?_
  refine continuous_prod_complex _ _ fun i _ => ?_
  exact @continuous_apply (HolorIndex [m, n]) (fun _ => ℂ) _
    (mkIdx2 (embLeft m n (σ i)) (embRight m n i))

noncomputable def diagHolor (m n : ℕ) : Holor ℂ [m, n] := by
  classical
  exact fun idx =>
    if ∃ i : Fin (min m n), idx = mkIdx2 (embLeft m n i) (embRight m n i) then 1 else 0

lemma topLeftMinor_diagHolor (m n : ℕ) :
    topLeftMinor (diagHolor m n) = (1 : Matrix (Fin (min m n)) (Fin (min m n)) ℂ) := by
  classical
  ext i j
  simp only [topLeftMinor, diagHolor, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have hex : ∃ k : Fin (min m n),
        mkIdx2 (embLeft m n i) (embRight m n i) = mkIdx2 (embLeft m n k) (embRight m n k) :=
      ⟨i, rfl⟩
    simp [hex]
  · have hno : ¬ ∃ k : Fin (min m n),
        mkIdx2 (embLeft m n i) (embRight m n j) = mkIdx2 (embLeft m n k) (embRight m n k) := by
      rintro ⟨k, hk⟩
      rcases mkIdx2_inj hk with ⟨hl, hr⟩
      exact hij ((embLeft_inj hl).trans (embRight_inj hr).symm)
    simp [hij, hno]

lemma inv_seq_injective : Function.Injective (fun k : ℕ => (1 : ℂ) / ((k : ℂ) + 1)) := by
  intro a b hab
  simp only [one_div] at hab
  have heq : (a : ℂ) + 1 = (b : ℂ) + 1 := inv_inj.mp hab
  have hcast : (a : ℂ) = (b : ℂ) := add_right_cancel heq
  exact Nat.cast_inj.mp hcast

lemma tendsto_perturb (m n : ℕ) (T : Holor ℂ [m, n]) :
    Tendsto (fun k : ℕ => T + ((1 : ℂ) / ((k : ℂ) + 1)) • diagHolor m n) atTop (𝓝 T) := by
  refine (tendsto_pi_nhds (f := fun (k : ℕ) (idx : HolorIndex [m, n]) =>
    T idx + ((1 : ℂ) / ((k : ℂ) + 1)) * diagHolor m n idx) (g := T)).mpr ?_
  intro idx
  have h0 : Tendsto (fun k : ℕ => (1 : ℂ) / ((k : ℂ) + 1)) atTop (𝓝 (0 : ℂ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hmul : Tendsto (fun k : ℕ => ((1 : ℂ) / ((k : ℂ) + 1)) * diagHolor m n idx)
      atTop (𝓝 ((0 : ℂ) * diagHolor m n idx)) :=
    h0.mul tendsto_const_nhds
  have hadd : Tendsto (fun k : ℕ => T idx + ((1 : ℂ) / ((k : ℂ) + 1)) * diagHolor m n idx)
      atTop (𝓝 (T idx + (0 : ℂ) * diagHolor m n idx)) :=
    tendsto_const_nhds.add hmul
  simpa using hadd

lemma eval_neg_charpoly_eq_perturbed_det {m n : ℕ} (T : Holor ℂ [m, n]) (z : ℂ) :
    ((-topLeftMinor T).charpoly).eval z =
      (topLeftMinor (T + z • diagHolor m n)).det := by
  rw [Matrix.eval_charpoly]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [topLeftMinor_diagHolor, Matrix.scalar_apply, add_comm]
  · simp [hij, topLeftMinor_diagHolor, Matrix.scalar_apply]

theorem isGenericRank_matrix_proof (m n : ℕ) : IsGenericRank [m, n] (min m n) := by
  by_cases hzero : m = 0 ∨ n = 0
  · have : IsEmpty (HolorIndex [m, n]) := holorIndex2_isEmpty_of_zero hzero
    have hmin : min m n = 0 := by rcases hzero with rfl | rfl <;> simp
    rw [hmin]
    refine ⟨Set.univ, isOpen_univ, dense_univ, ?_⟩
    intro T _
    have hT0 : T = 0 := by
      funext idx
      exact IsEmpty.elim ‹IsEmpty (HolorIndex [m, n])› idx
    rw [hT0]
    exact cprank_zero_holor
  · classical
    let U : Set (Holor ℂ [m, n]) := {T | (topLeftMinor T).det ≠ 0}
    refine ⟨U, ?_, ?_, ?_⟩
    · exact isOpen_compl_singleton.preimage (continuous_topLeftMinor_det m n)
    · intro T
      rw [mem_closure_iff_nhds]
      intro V hV
      have hev := (tendsto_perturb m n T).eventually hV
      rw [Filter.eventually_atTop] at hev
      rcases hev with ⟨K₀, hK₀⟩
      let P : Polynomial ℂ := (-topLeftMinor T).charpoly
      have hP_ne : P ≠ 0 := (Matrix.charpoly_monic (-topLeftMinor T)).ne_zero
      let z : ℕ → ℂ := fun k => (1 : ℂ) / ((k : ℂ) + 1)
      let S : Finset ℕ := Finset.Ico K₀ (K₀ + P.roots.card + 1)
      have hcardS : (S.image z).card = P.roots.card + 1 := by
        rw [Finset.card_image_of_injective S inv_seq_injective, Nat.card_Ico]
        omega
      have hcardR : P.roots.toFinset.card ≤ P.roots.card :=
        Multiset.toFinset_card_le P.roots
      have hnot_sub : ¬ S.image z ⊆ P.roots.toFinset := by
        intro hsub
        have := Finset.card_le_card hsub
        omega
      rcases Finset.not_subset.mp hnot_sub with ⟨w, hwS, hwR⟩
      rcases Finset.mem_image.mp hwS with ⟨k, hkS, rfl⟩
      have hk_ge : K₀ ≤ k := (Finset.mem_Ico.mp hkS).1
      have heval_ne : P.eval (z k) ≠ 0 := by
        intro heval0
        apply hwR
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
        exact heval0
      refine ⟨T + z k • diagHolor m n, hK₀ k hk_ge, ?_⟩
      change (topLeftMinor (T + z k • diagHolor m n)).det ≠ 0
      rwa [← eval_neg_charpoly_eq_perturbed_det T (z k)]
    · intro T hTU
      exact le_antisymm (cprank_le_min T) (min_le_cprank_of_det_ne_zero hTU)

end MatrixGenericRankProof
