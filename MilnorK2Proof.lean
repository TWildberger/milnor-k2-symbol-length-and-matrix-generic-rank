/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Complete, zero-`sorry`, zero-`native_decide` proof of Becher–Hoffmann (2004, Prop. 4.5):
  `SymbolLengthMilnorKTheory.symbol_length_problem.variants.degree_two_ge`
via minimum-lexicographic tail valuation, univariate leading-slice `(X - j)`-adic root
multiplicities, the 4-case lex-ultrametric Steinberg law (uniform across all primes including
`p = 2`), a truncated graded `ZMod p`-ring lift of `MilnorK`, and Rank-Nullity (`2 * r ≤ 2 * k`).
-/
module

public import UpstreamDefs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.PiLex

@[expose] public section

namespace MilnorK2Proof

open MilnorK Polynomial
open scoped Matrix

/-! ### 1. Truncated graded `ZMod p` Milnor target ring -/

structure TruncMilnorRing (r p : ℕ) where
  d0 : ZMod p
  e1 : Fin r → ZMod p
  w1 : Fin r → ZMod p
  S2 : Matrix (Fin r) (Fin r) (ZMod p)
  M2 : Matrix (Fin r) (Fin r) (ZMod p)

namespace TruncMilnorRing

section RingInst
variable {r p : ℕ}

lemma ext' {x y : TruncMilnorRing r p}
    (hd0 : x.d0 = y.d0)
    (he1 : ∀ i, x.e1 i = y.e1 i)
    (hw1 : ∀ j, x.w1 j = y.w1 j)
    (hS2 : ∀ i k, x.S2 i k = y.S2 i k)
    (hM2 : ∀ i j, x.M2 i j = y.M2 i j) : x = y := by
  cases x
  cases y
  congr
  · exact funext he1
  · exact funext hw1
  · exact Matrix.ext hS2
  · exact Matrix.ext hM2

instance : Zero (TruncMilnorRing r p) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : One (TruncMilnorRing r p) := ⟨⟨1, 0, 0, 0, 0⟩⟩

instance : Add (TruncMilnorRing r p) :=
  ⟨fun x y => ⟨x.d0 + y.d0, x.e1 + y.e1, x.w1 + y.w1, x.S2 + y.S2, x.M2 + y.M2⟩⟩

instance : Neg (TruncMilnorRing r p) :=
  ⟨fun x => ⟨-x.d0, -x.e1, -x.w1, -x.S2, -x.M2⟩⟩

instance : Sub (TruncMilnorRing r p) :=
  ⟨fun x y => ⟨x.d0 - y.d0, x.e1 - y.e1, x.w1 - y.w1, x.S2 - y.S2, x.M2 - y.M2⟩⟩

instance : Mul (TruncMilnorRing r p) :=
  ⟨fun x y =>
    { d0 := x.d0 * y.d0
      e1 := fun i => x.d0 * y.e1 i + x.e1 i * y.d0
      w1 := fun j => x.d0 * y.w1 j + x.w1 j * y.d0
      S2 := fun i k =>
        x.d0 * y.S2 i k + x.S2 i k * y.d0 + (x.e1 i * y.e1 k - x.e1 k * y.e1 i)
      M2 := fun i j =>
        x.d0 * y.M2 i j + x.M2 i j * y.d0 + (x.e1 i * y.w1 j - y.e1 i * x.w1 j) }⟩

instance : NatCast (TruncMilnorRing r p) := ⟨fun n => ⟨(n : ZMod p), 0, 0, 0, 0⟩⟩
instance : IntCast (TruncMilnorRing r p) := ⟨fun z => ⟨(z : ZMod p), 0, 0, 0, 0⟩⟩

@[simp] lemma zero_d0 : (0 : TruncMilnorRing r p).d0 = 0 := rfl
@[simp] lemma zero_e1 (i : Fin r) : (0 : TruncMilnorRing r p).e1 i = 0 := rfl
@[simp] lemma zero_w1 (j : Fin r) : (0 : TruncMilnorRing r p).w1 j = 0 := rfl
@[simp] lemma zero_S2 (i k : Fin r) : (0 : TruncMilnorRing r p).S2 i k = 0 := rfl
@[simp] lemma zero_M2 (i j : Fin r) : (0 : TruncMilnorRing r p).M2 i j = 0 := rfl

@[simp] lemma one_d0 : (1 : TruncMilnorRing r p).d0 = 1 := rfl
@[simp] lemma one_e1 (i : Fin r) : (1 : TruncMilnorRing r p).e1 i = 0 := rfl
@[simp] lemma one_w1 (j : Fin r) : (1 : TruncMilnorRing r p).w1 j = 0 := rfl
@[simp] lemma one_S2 (i k : Fin r) : (1 : TruncMilnorRing r p).S2 i k = 0 := rfl
@[simp] lemma one_M2 (i j : Fin r) : (1 : TruncMilnorRing r p).M2 i j = 0 := rfl

@[simp] lemma add_d0 (x y : TruncMilnorRing r p) : (x + y).d0 = x.d0 + y.d0 := rfl
@[simp] lemma add_e1 (x y : TruncMilnorRing r p) (i : Fin r) : (x + y).e1 i = x.e1 i + y.e1 i := rfl
@[simp] lemma add_w1 (x y : TruncMilnorRing r p) (j : Fin r) : (x + y).w1 j = x.w1 j + y.w1 j := rfl
@[simp] lemma add_S2 (x y : TruncMilnorRing r p) (i k : Fin r) :
    (x + y).S2 i k = x.S2 i k + y.S2 i k := rfl
@[simp] lemma add_M2 (x y : TruncMilnorRing r p) (i j : Fin r) :
    (x + y).M2 i j = x.M2 i j + y.M2 i j := rfl

@[simp] lemma neg_d0 (x : TruncMilnorRing r p) : (-x).d0 = -x.d0 := rfl
@[simp] lemma neg_e1 (x : TruncMilnorRing r p) (i : Fin r) : (-x).e1 i = -x.e1 i := rfl
@[simp] lemma neg_w1 (x : TruncMilnorRing r p) (j : Fin r) : (-x).w1 j = -x.w1 j := rfl
@[simp] lemma neg_S2 (x : TruncMilnorRing r p) (i k : Fin r) : (-x).S2 i k = -x.S2 i k := rfl
@[simp] lemma neg_M2 (x : TruncMilnorRing r p) (i j : Fin r) : (-x).M2 i j = -x.M2 i j := rfl

@[simp] lemma sub_d0 (x y : TruncMilnorRing r p) : (x - y).d0 = x.d0 - y.d0 := rfl
@[simp] lemma sub_e1 (x y : TruncMilnorRing r p) (i : Fin r) : (x - y).e1 i = x.e1 i - y.e1 i := rfl
@[simp] lemma sub_w1 (x y : TruncMilnorRing r p) (j : Fin r) : (x - y).w1 j = x.w1 j - y.w1 j := rfl
@[simp] lemma sub_S2 (x y : TruncMilnorRing r p) (i k : Fin r) :
    (x - y).S2 i k = x.S2 i k - y.S2 i k := rfl
@[simp] lemma sub_M2 (x y : TruncMilnorRing r p) (i j : Fin r) :
    (x - y).M2 i j = x.M2 i j - y.M2 i j := rfl

@[simp] lemma mul_d0 (x y : TruncMilnorRing r p) : (x * y).d0 = x.d0 * y.d0 := rfl
@[simp] lemma mul_e1 (x y : TruncMilnorRing r p) (i : Fin r) :
    (x * y).e1 i = x.d0 * y.e1 i + x.e1 i * y.d0 := rfl
@[simp] lemma mul_w1 (x y : TruncMilnorRing r p) (j : Fin r) :
    (x * y).w1 j = x.d0 * y.w1 j + x.w1 j * y.d0 := rfl
@[simp] lemma mul_S2 (x y : TruncMilnorRing r p) (i k : Fin r) :
    (x * y).S2 i k =
      x.d0 * y.S2 i k + x.S2 i k * y.d0 + (x.e1 i * y.e1 k - x.e1 k * y.e1 i) := rfl
@[simp] lemma mul_M2 (x y : TruncMilnorRing r p) (i j : Fin r) :
    (x * y).M2 i j =
      x.d0 * y.M2 i j + x.M2 i j * y.d0 + (x.e1 i * y.w1 j - y.e1 i * x.w1 j) := rfl

@[simp] lemma natCast_d0 (n : ℕ) : (n : TruncMilnorRing r p).d0 = (n : ZMod p) := rfl
@[simp] lemma natCast_e1 (n : ℕ) (i : Fin r) : (n : TruncMilnorRing r p).e1 i = 0 := rfl
@[simp] lemma natCast_w1 (n : ℕ) (j : Fin r) : (n : TruncMilnorRing r p).w1 j = 0 := rfl
@[simp] lemma natCast_S2 (n : ℕ) (i k : Fin r) : (n : TruncMilnorRing r p).S2 i k = 0 := rfl
@[simp] lemma natCast_M2 (n : ℕ) (i j : Fin r) : (n : TruncMilnorRing r p).M2 i j = 0 := rfl

@[simp] lemma intCast_d0 (z : ℤ) : (z : TruncMilnorRing r p).d0 = (z : ZMod p) := rfl
@[simp] lemma intCast_e1 (z : ℤ) (i : Fin r) : (z : TruncMilnorRing r p).e1 i = 0 := rfl
@[simp] lemma intCast_w1 (z : ℤ) (j : Fin r) : (z : TruncMilnorRing r p).w1 j = 0 := rfl
@[simp] lemma intCast_S2 (z : ℤ) (i k : Fin r) : (z : TruncMilnorRing r p).S2 i k = 0 := rfl
@[simp] lemma intCast_M2 (z : ℤ) (i j : Fin r) : (z : TruncMilnorRing r p).M2 i j = 0 := rfl

instance : AddCommGroup (TruncMilnorRing r p) where
  add_assoc x y z := by
    refine ext' ?_ (fun i => ?_) (fun j => ?_) (fun i k => ?_) (fun i j => ?_) <;> simp [add_assoc]
  zero_add x := by
    refine ext' ?_ (fun i => ?_) (fun j => ?_) (fun i k => ?_) (fun i j => ?_) <;> simp
  add_zero x := by
    refine ext' ?_ (fun i => ?_) (fun j => ?_) (fun i k => ?_) (fun i j => ?_) <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by
    refine ext' ?_ (fun i => ?_) (fun j => ?_) (fun i k => ?_) (fun i j => ?_) <;> simp
  sub_eq_add_neg x y := by
    refine ext' ?_ (fun i => ?_) (fun j => ?_) (fun i k => ?_) (fun i j => ?_) <;>
      simp [sub_eq_add_neg]
  add_comm x y := by
    refine ext' ?_ (fun i => ?_) (fun j => ?_) (fun i k => ?_) (fun i j => ?_) <;> simp [add_comm]

instance : Ring (TruncMilnorRing r p) where
  mul_assoc x y z := by
    refine ext' ?_ (fun i => ?_) (fun j => ?_) (fun i k => ?_) (fun i j => ?_) <;>
      simp <;> ring
  one_mul x := by
    refine ext' ?_ (fun i => ?_) (fun j => ?_) (fun i k => ?_) (fun i j => ?_) <;> simp
  mul_one x := by
    refine ext' ?_ (fun i => ?_) (fun j => ?_) (fun i k => ?_) (fun i j => ?_) <;> simp
  left_distrib x y z := by
    refine ext' ?_ (fun i => ?_) (fun j => ?_) (fun i k => ?_) (fun i j => ?_) <;>
      simp <;> ring
  right_distrib x y z := by
    refine ext' ?_ (fun i => ?_) (fun j => ?_) (fun i k => ?_) (fun i j => ?_) <;>
      simp <;> ring
  zero_mul x := by
    refine ext' ?_ (fun i => ?_) (fun j => ?_) (fun i k => ?_) (fun i j => ?_) <;> simp
  mul_zero x := by
    refine ext' ?_ (fun i => ?_) (fun j => ?_) (fun i k => ?_) (fun i j => ?_) <;> simp
  natCast := Nat.cast
  natCast_zero := by
    refine ext' ?_ (fun i => ?_) (fun j => ?_) (fun i k => ?_) (fun i j => ?_) <;> simp
  natCast_succ n := by
    refine ext' ?_ (fun i => ?_) (fun j => ?_) (fun i k => ?_) (fun i j => ?_) <;> simp
  intCast := Int.cast
  intCast_ofNat n := by
    refine ext' ?_ (fun i => ?_) (fun j => ?_) (fun i k => ?_) (fun i j => ?_) <;> simp
  intCast_negSucc n := by
    refine ext' ?_ (fun i => ?_) (fun j => ?_) (fun i k => ?_) (fun i j => ?_) <;>
      simp [Int.cast_negSucc]

def deg1 (e w : Fin r → ZMod p) : TruncMilnorRing r p := ⟨0, e, w, 0, 0⟩

@[simp]
lemma deg1_zero : deg1 (0 : Fin r → ZMod p) 0 = 0 := rfl

lemma deg1_add (e₁ e₂ w₁ w₂ : Fin r → ZMod p) :
    deg1 (e₁ + e₂) (w₁ + w₂) = deg1 e₁ w₁ + deg1 e₂ w₂ := by
  refine ext' ?_ (fun i => ?_) (fun j => ?_) (fun i k => ?_) (fun i j => ?_) <;> simp [deg1]

lemma deg1_mul (e₁ w₁ e₂ w₂ : Fin r → ZMod p) :
    deg1 e₁ w₁ * deg1 e₂ w₂ =
      { d0 := 0
        e1 := 0
        w1 := 0
        S2 := fun i k => e₁ i * e₂ k - e₁ k * e₂ i
        M2 := fun i j => e₁ i * w₂ j - e₂ i * w₁ j } := by
  refine ext' ?_ (fun i => ?_) (fun j => ?_) (fun i k => ?_) (fun i j => ?_) <;> simp [deg1]

lemma natCast_p_eq_zero : (p : TruncMilnorRing r p) = 0 := by
  refine ext' ?_ (fun i => ?_) (fun j => ?_) (fun i k => ?_) (fun i j => ?_) <;> simp

lemma sum_S2 {ι : Type*} (s : Finset ι) (f : ι → TruncMilnorRing r p) (i k : Fin r) :
    (∑ t ∈ s, f t).S2 i k = ∑ t ∈ s, (f t).S2 i k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma sum_M2 {ι : Type*} (s : Finset ι) (f : ι → TruncMilnorRing r p) (i j : Fin r) :
    (∑ t ∈ s, f t).M2 i j = ∑ t ∈ s, (f t).M2 i j := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end RingInst

end TruncMilnorRing

/-! ### 2. Minimum-lexicographic tail exponent `e0` and univariate slice polynomial `slicePoly` -/

section PolyValuations

variable {r : ℕ}

abbrev RPoly (r : ℕ) := MvPolynomial (Fin (r + 1)) ℂ
abbrev FRat (r : ℕ) := MvRatFunc (Fin (r + 1)) ℂ

def tailExp (d : Fin (r + 1) →₀ ℕ) : Fin r → ℕ :=
  fun i => d i.succ

noncomputable def mkExp (k : ℕ) (a : Fin r → ℕ) : Fin (r + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons k a)

@[simp]
lemma mkExp_zero (k : ℕ) (a : Fin r → ℕ) : mkExp k a 0 = k := by
  simp [mkExp]

@[simp]
lemma mkExp_succ (k : ℕ) (a : Fin r → ℕ) (i : Fin r) : mkExp k a i.succ = a i := by
  simp [mkExp]

@[simp]
lemma tailExp_mkExp (k : ℕ) (a : Fin r → ℕ) : tailExp (mkExp k a) = a := by
  ext i
  simp [tailExp]

@[simp]
lemma mkExp_head_tail (d : Fin (r + 1) →₀ ℕ) : mkExp (d 0) (tailExp d) = d := by
  ext idx
  refine Fin.cases ?_ ?_ idx
  · simp
  · intro i
    simp [tailExp]

lemma mkExp_zero_zero : mkExp (0 : ℕ) (0 : Fin r → ℕ) = 0 := by
  ext idx
  refine Fin.cases ?_ ?_ idx <;> simp

lemma mkExp_eq_zero_iff {k : ℕ} {a : Fin r → ℕ} :
    mkExp k a = 0 ↔ k = 0 ∧ a = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using congrArg (fun d => d 0) h
    · ext i
      simpa using congrArg (fun d => d i.succ) h
  · rintro ⟨rfl, rfl⟩
    exact mkExp_zero_zero

lemma mkExp_add (k₁ k₂ : ℕ) (a₁ a₂ : Fin r → ℕ) :
    mkExp (k₁ + k₂) (a₁ + a₂) = mkExp k₁ a₁ + mkExp k₂ a₂ := by
  ext idx
  refine Fin.cases ?_ ?_ idx <;> simp

lemma tailExp_add (d₁ d₂ : Fin (r + 1) →₀ ℕ) :
    tailExp (d₁ + d₂) = tailExp d₁ + tailExp d₂ := by
  ext i
  simp [tailExp]

lemma mkExp_inj {k₁ k₂ : ℕ} {a₁ a₂ : Fin r → ℕ} (h : mkExp k₁ a₁ = mkExp k₂ a₂) :
    k₁ = k₂ ∧ a₁ = a₂ := by
  refine ⟨?_, ?_⟩
  · simpa using congrArg (fun d => d 0) h
  · simpa using congrArg tailExp h

lemma toLex_add_lt_add_right {a b : Fin r → ℕ} (c : Fin r → ℕ)
    (h : toLex a < toLex b) : toLex (a + c) < toLex (b + c) := by
  rcases h with ⟨i, hpre, hi⟩
  refine ⟨i, ?_, Nat.add_lt_add_right hi (c i)⟩
  intro j hj
  simp [show a j = b j from hpre j hj]

lemma toLex_add_lt_add_left (c : Fin r → ℕ) {a b : Fin r → ℕ}
    (h : toLex a < toLex b) : toLex (c + a) < toLex (c + b) := by
  simpa [add_comm] using toLex_add_lt_add_right c h

lemma toLex_add_le_add {a₁ a₂ b₁ b₂ : Fin r → ℕ}
    (h₁ : toLex a₁ ≤ toLex a₂) (h₂ : toLex b₁ ≤ toLex b₂) :
    toLex (a₁ + b₁) ≤ toLex (a₂ + b₂) := by
  have step1 : toLex (a₁ + b₁) ≤ toLex (a₂ + b₁) := by
    rcases lt_or_eq_of_le h₁ with hlt | heq
    · exact (toLex_add_lt_add_right b₁ hlt).le
    · rw [show a₁ = a₂ from congrArg ofLex heq]
  have step2 : toLex (a₂ + b₁) ≤ toLex (a₂ + b₂) := by
    rcases lt_or_eq_of_le h₂ with hlt | heq
    · exact (toLex_add_lt_add_left a₂ hlt).le
    · rw [show b₁ = b₂ from congrArg ofLex heq]
  exact step1.trans step2

lemma eq_and_eq_of_toLex_le_of_add_eq {a₁ a₂ b₁ b₂ : Fin r → ℕ}
    (h₁ : toLex a₁ ≤ toLex a₂) (h₂ : toLex b₁ ≤ toLex b₂)
    (hsum : a₂ + b₂ = a₁ + b₁) : a₂ = a₁ ∧ b₂ = b₁ := by
  have ha : a₂ = a₁ := by
    rcases lt_or_eq_of_le h₁ with hlt | heq
    · exfalso
      have hlt1 := toLex_add_lt_add_right b₁ hlt
      have hle2 : toLex (a₂ + b₁) ≤ toLex (a₂ + b₂) := by
        rcases lt_or_eq_of_le h₂ with hlt' | heq'
        · exact (toLex_add_lt_add_left a₂ hlt').le
        · rw [show b₁ = b₂ from congrArg ofLex heq']
      have hlt_tot := lt_of_lt_of_le hlt1 hle2
      rw [hsum] at hlt_tot
      exact lt_irrefl _ hlt_tot
    · exact (congrArg ofLex heq).symm
  refine ⟨ha, ?_⟩
  subst ha
  ext i
  have := congrFun hsum i
  dsimp at this
  omega

noncomputable def tailSet (P : RPoly r) : Finset (Lex (Fin r → ℕ)) :=
  P.support.image (fun d => toLex (tailExp d))

lemma tailSet_nonempty {P : RPoly r} (hP : P ≠ 0) : (tailSet P).Nonempty :=
  (MvPolynomial.support_nonempty.mpr hP).image _

noncomputable def e0 (P : RPoly r) (hP : P ≠ 0) : Fin r → ℕ :=
  ofLex ((tailSet P).min' (tailSet_nonempty hP))

lemma e0_le_of_coeff_ne_zero {P : RPoly r} (hP : P ≠ 0) {d : Fin (r + 1) →₀ ℕ}
    (hd : P.coeff d ≠ 0) :
    toLex (e0 P hP) ≤ toLex (tailExp d) := by
  have hmem : toLex (tailExp d) ∈ tailSet P :=
    Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr hd)
  exact Finset.min'_le (tailSet P) _ hmem

lemma coeff_eq_zero_of_lt_e0 {P : RPoly r} (hP : P ≠ 0) {d : Fin (r + 1) →₀ ℕ}
    (hlt : toLex (tailExp d) < toLex (e0 P hP)) :
    P.coeff d = 0 := by
  by_contra hne
  exact not_le_of_gt hlt (e0_le_of_coeff_ne_zero hP hne)

lemma exists_coeff_e0_ne_zero (P : RPoly r) (hP : P ≠ 0) :
    ∃ k : ℕ, P.coeff (mkExp k (e0 P hP)) ≠ 0 := by
  have hmin : toLex (e0 P hP) ∈ tailSet P := by
    unfold e0
    simpa using Finset.min'_mem (tailSet P) (tailSet_nonempty hP)
  rcases Finset.mem_image.mp hmin with ⟨d, hd_mem, hd_eq⟩
  have htail : tailExp d = e0 P hP := congrArg ofLex hd_eq
  refine ⟨d 0, ?_⟩
  rw [← htail, mkExp_head_tail]
  exact MvPolynomial.mem_support_iff.mp hd_mem

lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (k : ℕ) :
    (∑ d ∈ s, f d).coeff k = ∑ d ∈ s, (f d).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

/-- Univariate slice polynomial in `X 0` along a fixed tail exponent `a : Fin r → ℕ`. -/
noncomputable def slicePoly (a : Fin r → ℕ) (P : RPoly r) : ℂ[X] :=
  ∑ d ∈ P.support,
    if tailExp d = a then Polynomial.C (P.coeff d) * Polynomial.X ^ (d 0) else 0

@[simp]
lemma coeff_slicePoly (a : Fin r → ℕ) (P : RPoly r) (k : ℕ) :
    (slicePoly a P).coeff k = P.coeff (mkExp k a) := by
  classical
  unfold slicePoly
  rw [poly_coeff_sum]
  by_cases hmem : mkExp k a ∈ P.support
  · rw [Finset.sum_eq_single (mkExp k a)]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro d _ hne
      by_cases hta : tailExp d = a
      · have hk : k ≠ d 0 := by
          intro hkeq
          apply hne
          rw [← mkExp_head_tail d, hta, ← hkeq]
        simp [hta, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hk]
      · simp [hta]
    · intro hnot
      exact absurd hmem hnot
  · refine (Finset.sum_eq_zero ?_).trans ?_
    · intro d _
      by_cases hta : tailExp d = a
      · have hk : k ≠ d 0 := by
          intro hkeq
          apply hmem
          have : mkExp k a = d := by rw [hkeq, ← hta, mkExp_head_tail]
          rwa [this]
        simp [hta, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hk]
      · simp [hta]
    · symm
      exact MvPolynomial.notMem_support_iff.mp hmem

lemma slicePoly_add (a : Fin r → ℕ) (P Q : RPoly r) :
    slicePoly a (P + Q) = slicePoly a P + slicePoly a Q := by
  ext k
  simp

lemma slicePoly_eq_zero_of_lt_e0 {P : RPoly r} (hP : P ≠ 0) {a : Fin r → ℕ}
    (hlt : toLex a < toLex (e0 P hP)) : slicePoly a P = 0 := by
  ext k
  rw [coeff_slicePoly, Polynomial.coeff_zero]
  apply coeff_eq_zero_of_lt_e0 hP
  simpa using hlt

lemma e0_le_of_slicePoly_ne_zero {P : RPoly r} (hP : P ≠ 0) {a : Fin r → ℕ}
    (h : slicePoly a P ≠ 0) : toLex (e0 P hP) ≤ toLex a := by
  by_contra hnot
  exact h (slicePoly_eq_zero_of_lt_e0 hP (lt_of_not_ge hnot))

noncomputable def c0 (P : RPoly r) (hP : P ≠ 0) : ℂ[X] :=
  slicePoly (e0 P hP) P

lemma c0_ne_zero (P : RPoly r) (hP : P ≠ 0) : c0 P hP ≠ 0 := by
  rcases exists_coeff_e0_ne_zero P hP with ⟨k, hk⟩
  intro hzero
  have := congrArg (fun f : ℂ[X] => f.coeff k) hzero
  simp [c0, hk] at this

lemma e0_eq_of_lt_zero_of_ne_zero {P : RPoly r} (hP : P ≠ 0) {a : Fin r → ℕ}
    (hlow : ∀ b : Fin r → ℕ, toLex b < toLex a → slicePoly b P = 0)
    (hne : slicePoly a P ≠ 0) : e0 P hP = a := by
  have hle : toLex (e0 P hP) ≤ toLex a := e0_le_of_slicePoly_ne_zero hP hne
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact absurd (hlow (e0 P hP) hlt) (c0_ne_zero P hP)
  · exact congrArg ofLex heq

lemma slicePoly_mul_e0 {P Q : RPoly r} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    slicePoly (e0 P hP + e0 Q hQ) (P * Q) = c0 P hP * c0 Q hQ := by
  classical
  ext k
  rw [coeff_slicePoly, MvPolynomial.coeff_mul, Polynomial.coeff_mul]
  let φ : ℕ × ℕ → (Fin (r + 1) →₀ ℕ) × (Fin (r + 1) →₀ ℕ) :=
    fun p => (mkExp p.1 (e0 P hP), mkExp p.2 (e0 Q hQ))
  have hφ_inj : ∀ p₁ ∈ Finset.antidiagonal k, ∀ p₂ ∈ Finset.antidiagonal k,
      φ p₁ = φ p₂ → p₁ = p₂ := by
    intro p₁ _ p₂ _ h
    injection h with h1 h2
    exact Prod.ext (mkExp_inj h1).1 (mkExp_inj h2).1
  have hsub : (Finset.antidiagonal k).image φ ⊆
      Finset.antidiagonal (mkExp k (e0 P hP + e0 Q hQ)) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    rw [Finset.mem_antidiagonal] at hp ⊢
    dsimp [φ]
    rw [← mkExp_add, hp]
  symm
  calc
    ∑ p ∈ Finset.antidiagonal k, (c0 P hP).coeff p.1 * (c0 Q hQ).coeff p.2
      = ∑ p ∈ Finset.antidiagonal k,
          P.coeff (φ p).1 * Q.coeff (φ p).2 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp [c0, φ]
    _ = ∑ x ∈ (Finset.antidiagonal k).image φ,
          P.coeff x.1 * Q.coeff x.2 := by
        rw [Finset.sum_image hφ_inj]
    _ = ∑ x ∈ Finset.antidiagonal (mkExp k (e0 P hP + e0 Q hQ)),
          P.coeff x.1 * Q.coeff x.2 := by
        refine Finset.sum_subset hsub ?_
        intro x hx hnot
        by_contra hne
        rcases mul_ne_zero_iff.mp hne with ⟨h1, h2⟩
        have hle1 := e0_le_of_coeff_ne_zero hP h1
        have hle2 := e0_le_of_coeff_ne_zero hQ h2
        rw [Finset.mem_antidiagonal] at hx
        have htail_sum : tailExp x.1 + tailExp x.2 = e0 P hP + e0 Q hQ := by
          rw [← tailExp_add, hx, tailExp_mkExp]
        rcases eq_and_eq_of_toLex_le_of_add_eq hle1 hle2 htail_sum with ⟨ht1, ht2⟩
        have hhead_sum : x.1 0 + x.2 0 = k := by
          have := congrArg (fun d => d 0) hx
          simpa using this
        apply hnot
        refine Finset.mem_image.mpr ⟨(x.1 0, x.2 0), Finset.mem_antidiagonal.mpr hhead_sum, ?_⟩
        dsimp [φ]
        ext <;> [rw [← ht1, mkExp_head_tail]; rw [← ht2, mkExp_head_tail]]

lemma e0_mul {P Q : RPoly r} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    e0 (P * Q) (mul_ne_zero hP hQ) = e0 P hP + e0 Q hQ := by
  classical
  have hPQ : P * Q ≠ 0 := mul_ne_zero hP hQ
  apply e0_eq_of_lt_zero_of_ne_zero hPQ
  · intro b hlt
    ext k
    rw [coeff_slicePoly, Polynomial.coeff_zero, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    by_contra hne
    rcases mul_ne_zero_iff.mp hne with ⟨h1, h2⟩
    have hle1 := e0_le_of_coeff_ne_zero hP h1
    have hle2 := e0_le_of_coeff_ne_zero hQ h2
    have hle_sum := toLex_add_le_add hle1 hle2
    rw [Finset.mem_antidiagonal] at hx
    have htail : tailExp x.1 + tailExp x.2 = b := by
      rw [← tailExp_add, hx, tailExp_mkExp]
    rw [htail] at hle_sum
    exact not_lt_of_ge hle_sum hlt
  · rw [slicePoly_mul_e0 hP hQ]
    exact mul_ne_zero (c0_ne_zero P hP) (c0_ne_zero Q hQ)

lemma c0_mul {P Q : RPoly r} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    c0 (P * Q) (mul_ne_zero hP hQ) = c0 P hP * c0 Q hQ := by
  unfold c0
  rw [e0_mul hP hQ]
  exact slicePoly_mul_e0 hP hQ

lemma e0_one : e0 (1 : RPoly r) one_ne_zero = 0 := by
  classical
  apply e0_eq_of_lt_zero_of_ne_zero (P := (1 : RPoly r)) one_ne_zero
  · intro b hlt
    exfalso
    rcases hlt with ⟨i, _, hi⟩
    exact Nat.not_lt_zero _ hi
  · intro hzero
    have := congrArg (fun f : ℂ[X] => f.coeff 0) hzero
    rw [coeff_slicePoly, Polynomial.coeff_zero, mkExp_zero_zero, MvPolynomial.coeff_one] at this
    simp at this

lemma c0_one : c0 (1 : RPoly r) one_ne_zero = 1 := by
  classical
  unfold c0
  rw [e0_one]
  ext k
  rw [coeff_slicePoly, MvPolynomial.coeff_one, Polynomial.coeff_one]
  by_cases hk : k = 0
  · subst hk
    simp [mkExp_zero_zero]
  · have hne : (0 : Fin (r + 1) →₀ ℕ) ≠ mkExp k (0 : Fin r → ℕ) := by
      intro h
      exact hk (mkExp_eq_zero_iff.mp h.symm).1
    simp [hk, hne]

/-! ### 3. Lifting `e` and `(X - j)`-adic root multiplicity `w` to `(MvRatFunc (Fin (r + 1)) ℂ)ˣ` -/

def IsUnitRepr (u : (FRat r)ˣ) (P Q : RPoly r) : Prop :=
  algebraMap (RPoly r) (FRat r) P = (u : FRat r) * algebraMap (RPoly r) (FRat r) Q

lemma sec_den_ne_zero (u : (FRat r)ˣ) :
    ((IsLocalization.sec (nonZeroDivisors (RPoly r)) (u : FRat r)).2 : RPoly r) ≠ 0 :=
  mem_nonZeroDivisors_iff_ne_zero.mp
    (IsLocalization.sec (nonZeroDivisors (RPoly r)) (u : FRat r)).2.2

lemma sec_num_ne_zero (u : (FRat r)ˣ) :
    (IsLocalization.sec (nonZeroDivisors (RPoly r)) (u : FRat r)).1 ≠ 0 := by
  intro h0
  have hspec := IsLocalization.sec_spec (nonZeroDivisors (RPoly r)) (u : FRat r)
  rw [h0, map_zero] at hspec
  rcases mul_eq_zero.mp hspec with hu | hden
  · exact u.ne_zero hu
  · exact sec_den_ne_zero u ((map_eq_zero_iff _ (IsFractionRing.injective (RPoly r) (FRat r))).mp hden)

lemma sec_isUnitRepr (u : (FRat r)ˣ) :
    IsUnitRepr u (IsLocalization.sec (nonZeroDivisors (RPoly r)) (u : FRat r)).1
      ((IsLocalization.sec (nonZeroDivisors (RPoly r)) (u : FRat r)).2 : RPoly r) :=
  (IsLocalization.sec_spec (nonZeroDivisors (RPoly r)) (u : FRat r)).symm

lemma cross_mul_of_isUnitRepr {u : (FRat r)ˣ} {P₁ Q₁ P₂ Q₂ : RPoly r}
    (h₁ : IsUnitRepr u P₁ Q₁) (h₂ : IsUnitRepr u P₂ Q₂) :
    P₁ * Q₂ = P₂ * Q₁ := by
  apply IsFractionRing.injective (RPoly r) (FRat r)
  rw [map_mul, map_mul, h₁, h₂]
  ring

noncomputable def eVal (u : (FRat r)ˣ) : Fin r → ℤ :=
  let P₀ := (IsLocalization.sec (nonZeroDivisors (RPoly r)) (u : FRat r)).1
  let Q₀ := ((IsLocalization.sec (nonZeroDivisors (RPoly r)) (u : FRat r)).2 : RPoly r)
  fun i => (e0 P₀ (sec_num_ne_zero u) i : ℤ) - (e0 Q₀ (sec_den_ne_zero u) i : ℤ)

noncomputable def wVal (u : (FRat r)ˣ) : Fin r → ℤ :=
  let P₀ := (IsLocalization.sec (nonZeroDivisors (RPoly r)) (u : FRat r)).1
  let Q₀ := ((IsLocalization.sec (nonZeroDivisors (RPoly r)) (u : FRat r)).2 : RPoly r)
  fun (j : Fin r) =>
    (Polynomial.rootMultiplicity ((j : ℕ) : ℂ) (c0 P₀ (sec_num_ne_zero u)) : ℤ) -
      (Polynomial.rootMultiplicity ((j : ℕ) : ℂ) (c0 Q₀ (sec_den_ne_zero u)) : ℤ)

lemma eVal_eq_of_repr {u : (FRat r)ˣ} {P Q : RPoly r} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hrepr : IsUnitRepr u P Q) :
    eVal u = fun i => (e0 P hP i : ℤ) - (e0 Q hQ i : ℤ) := by
  let P₀ := (IsLocalization.sec (nonZeroDivisors (RPoly r)) (u : FRat r)).1
  let Q₀ := ((IsLocalization.sec (nonZeroDivisors (RPoly r)) (u : FRat r)).2 : RPoly r)
  have hP₀ : P₀ ≠ 0 := sec_num_ne_zero u
  have hQ₀ : Q₀ ≠ 0 := sec_den_ne_zero u
  have hcross : P * Q₀ = P₀ * Q := cross_mul_of_isUnitRepr hrepr (sec_isUnitRepr u)
  have he : e0 P hP + e0 Q₀ hQ₀ = e0 P₀ hP₀ + e0 Q hQ := by
    have h1 := e0_mul hP hQ₀
    have h2 := e0_mul hP₀ hQ
    have hcongr : e0 (P * Q₀) (mul_ne_zero hP hQ₀) = e0 (P₀ * Q) (mul_ne_zero hP₀ hQ) := by
      congr 1
    exact h1.symm.trans (hcongr.trans h2)
  ext i
  have hi := congrFun he i
  dsimp [eVal, P₀, Q₀] at hi ⊢
  omega

lemma wVal_eq_of_repr {u : (FRat r)ˣ} {P Q : RPoly r} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hrepr : IsUnitRepr u P Q) :
    wVal u = fun (j : Fin r) =>
      (Polynomial.rootMultiplicity ((j : ℕ) : ℂ) (c0 P hP) : ℤ) -
        (Polynomial.rootMultiplicity ((j : ℕ) : ℂ) (c0 Q hQ) : ℤ) := by
  let P₀ := (IsLocalization.sec (nonZeroDivisors (RPoly r)) (u : FRat r)).1
  let Q₀ := ((IsLocalization.sec (nonZeroDivisors (RPoly r)) (u : FRat r)).2 : RPoly r)
  have hP₀ : P₀ ≠ 0 := sec_num_ne_zero u
  have hQ₀ : Q₀ ≠ 0 := sec_den_ne_zero u
  have hcross : P * Q₀ = P₀ * Q := cross_mul_of_isUnitRepr hrepr (sec_isUnitRepr u)
  have hc : c0 P hP * c0 Q₀ hQ₀ = c0 P₀ hP₀ * c0 Q hQ := by
    have h1 := c0_mul hP hQ₀
    have h2 := c0_mul hP₀ hQ
    have hcongr : c0 (P * Q₀) (mul_ne_zero hP hQ₀) = c0 (P₀ * Q) (mul_ne_zero hP₀ hQ) := by
      congr 1
    exact h1.symm.trans (hcongr.trans h2)
  ext j
  have hrm1 := Polynomial.rootMultiplicity_mul (x := ((j : ℕ) : ℂ))
    (mul_ne_zero (c0_ne_zero P hP) (c0_ne_zero Q₀ hQ₀))
  have hrm2 := Polynomial.rootMultiplicity_mul (x := ((j : ℕ) : ℂ))
    (mul_ne_zero (c0_ne_zero P₀ hP₀) (c0_ne_zero Q hQ))
  have hrm_eq :
      Polynomial.rootMultiplicity ((j : ℕ) : ℂ) (c0 P hP) +
        Polynomial.rootMultiplicity ((j : ℕ) : ℂ) (c0 Q₀ hQ₀) =
      Polynomial.rootMultiplicity ((j : ℕ) : ℂ) (c0 P₀ hP₀) +
        Polynomial.rootMultiplicity ((j : ℕ) : ℂ) (c0 Q hQ) := by
    rw [← hrm1, hc, hrm2]
  have hcast :
      (Polynomial.rootMultiplicity ((j : ℕ) : ℂ) (c0 P hP) : ℤ) +
        (Polynomial.rootMultiplicity ((j : ℕ) : ℂ) (c0 Q₀ hQ₀) : ℤ) =
      (Polynomial.rootMultiplicity ((j : ℕ) : ℂ) (c0 P₀ hP₀) : ℤ) +
        (Polynomial.rootMultiplicity ((j : ℕ) : ℂ) (c0 Q hQ) : ℤ) := by
    exact_mod_cast hrm_eq
  change (Polynomial.rootMultiplicity ((j : ℕ) : ℂ) (c0 P₀ hP₀) : ℤ) -
      (Polynomial.rootMultiplicity ((j : ℕ) : ℂ) (c0 Q₀ hQ₀) : ℤ) =
    (Polynomial.rootMultiplicity ((j : ℕ) : ℂ) (c0 P hP) : ℤ) -
      (Polynomial.rootMultiplicity ((j : ℕ) : ℂ) (c0 Q hQ) : ℤ)
  omega

lemma eVal_one : eVal (1 : (FRat r)ˣ) = 0 := by
  have hrepr : IsUnitRepr (1 : (FRat r)ˣ) 1 1 := by simp [IsUnitRepr]
  rw [eVal_eq_of_repr one_ne_zero one_ne_zero hrepr]
  ext i
  simp

lemma wVal_one : wVal (1 : (FRat r)ˣ) = 0 := by
  have hrepr : IsUnitRepr (1 : (FRat r)ˣ) 1 1 := by simp [IsUnitRepr]
  rw [wVal_eq_of_repr one_ne_zero one_ne_zero hrepr]
  ext j
  simp

lemma eVal_mul (u v : (FRat r)ˣ) : eVal (u * v) = eVal u + eVal v := by
  let P₁ := (IsLocalization.sec (nonZeroDivisors (RPoly r)) (u : FRat r)).1
  let Q₁ := ((IsLocalization.sec (nonZeroDivisors (RPoly r)) (u : FRat r)).2 : RPoly r)
  let P₂ := (IsLocalization.sec (nonZeroDivisors (RPoly r)) (v : FRat r)).1
  let Q₂ := ((IsLocalization.sec (nonZeroDivisors (RPoly r)) (v : FRat r)).2 : RPoly r)
  have hP₁ : P₁ ≠ 0 := sec_num_ne_zero u
  have hQ₁ : Q₁ ≠ 0 := sec_den_ne_zero u
  have hP₂ : P₂ ≠ 0 := sec_num_ne_zero v
  have hQ₂ : Q₂ ≠ 0 := sec_den_ne_zero v
  have hrepr : IsUnitRepr (u * v) (P₁ * P₂) (Q₁ * Q₂) := by
    unfold IsUnitRepr
    rw [map_mul, map_mul, sec_isUnitRepr u, sec_isUnitRepr v, Units.val_mul]
    ring
  rw [eVal_eq_of_repr (mul_ne_zero hP₁ hP₂) (mul_ne_zero hQ₁ hQ₂) hrepr]
  ext i
  simp only [e0_mul hP₁ hP₂, e0_mul hQ₁ hQ₂, Pi.add_apply, Nat.cast_add]
  dsimp [eVal, P₁, Q₁, P₂, Q₂]
  ring

lemma wVal_mul (u v : (FRat r)ˣ) : wVal (u * v) = wVal u + wVal v := by
  let P₁ := (IsLocalization.sec (nonZeroDivisors (RPoly r)) (u : FRat r)).1
  let Q₁ := ((IsLocalization.sec (nonZeroDivisors (RPoly r)) (u : FRat r)).2 : RPoly r)
  let P₂ := (IsLocalization.sec (nonZeroDivisors (RPoly r)) (v : FRat r)).1
  let Q₂ := ((IsLocalization.sec (nonZeroDivisors (RPoly r)) (v : FRat r)).2 : RPoly r)
  have hP₁ : P₁ ≠ 0 := sec_num_ne_zero u
  have hQ₁ : Q₁ ≠ 0 := sec_den_ne_zero u
  have hP₂ : P₂ ≠ 0 := sec_num_ne_zero v
  have hQ₂ : Q₂ ≠ 0 := sec_den_ne_zero v
  have hrepr : IsUnitRepr (u * v) (P₁ * P₂) (Q₁ * Q₂) := by
    unfold IsUnitRepr
    rw [map_mul, map_mul, sec_isUnitRepr u, sec_isUnitRepr v, Units.val_mul]
    ring
  rw [wVal_eq_of_repr (mul_ne_zero hP₁ hP₂) (mul_ne_zero hQ₁ hQ₂) hrepr]
  ext j
  rw [c0_mul hP₁ hP₂, c0_mul hQ₁ hQ₂,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (c0_ne_zero P₁ hP₁) (c0_ne_zero P₂ hP₂)),
      Polynomial.rootMultiplicity_mul (mul_ne_zero (c0_ne_zero Q₁ hQ₁) (c0_ne_zero Q₂ hQ₂))]
  simp only [Pi.add_apply, Nat.cast_add]
  dsimp [wVal, P₁, Q₁, P₂, Q₂]
  ring

/-! ### 4. The 4-case lex-ultrametric Steinberg law (`u + v = 1`) -/

lemma rootMultiplicity_neg_poly (x : ℂ) (f : ℂ[X]) :
    Polynomial.rootMultiplicity x (-f) = Polynomial.rootMultiplicity x f := by
  have h : -f = Polynomial.C (-1 : ℂ) * f := by simp
  rw [h]
  exact Polynomial.rootMultiplicity_C_mul (by norm_num : (-1 : ℂ) ≠ 0)

lemma steinberg_four_cases {u v : (FRat r)ˣ} (huv : (u : FRat r) + (v : FRat r) = 1) :
    (eVal v = 0 ∧ wVal v = 0) ∨
    (eVal v = eVal u ∧ wVal v = wVal u) ∨
    (eVal u = 0 ∧ eVal v = 0) ∨
    (eVal u = 0 ∧ wVal u = 0) := by
  let P₁ := (IsLocalization.sec (nonZeroDivisors (RPoly r)) (u : FRat r)).1
  let Q₁ := ((IsLocalization.sec (nonZeroDivisors (RPoly r)) (u : FRat r)).2 : RPoly r)
  let P₂ := (IsLocalization.sec (nonZeroDivisors (RPoly r)) (v : FRat r)).1
  let Q₂ := ((IsLocalization.sec (nonZeroDivisors (RPoly r)) (v : FRat r)).2 : RPoly r)
  have hP₁ : P₁ ≠ 0 := sec_num_ne_zero u
  have hQ₁ : Q₁ ≠ 0 := sec_den_ne_zero u
  have hP₂ : P₂ ≠ 0 := sec_num_ne_zero v
  have hQ₂ : Q₂ ≠ 0 := sec_den_ne_zero v
  let A : RPoly r := P₁ * Q₂
  let B : RPoly r := P₂ * Q₁
  let Q : RPoly r := Q₁ * Q₂
  have hA : A ≠ 0 := mul_ne_zero hP₁ hQ₂
  have hB : B ≠ 0 := mul_ne_zero hP₂ hQ₁
  have hQ : Q ≠ 0 := mul_ne_zero hQ₁ hQ₂
  have hrepr_u : IsUnitRepr u A Q := by
    unfold IsUnitRepr A Q
    rw [map_mul, map_mul, sec_isUnitRepr u]
    ring
  have hrepr_v : IsUnitRepr v B Q := by
    unfold IsUnitRepr B Q
    rw [map_mul, map_mul, sec_isUnitRepr v]
    ring
  have hABQ : A + B = Q := by
    apply IsFractionRing.injective (RPoly r) (FRat r)
    rw [map_add, hrepr_u, hrepr_v, ← add_mul, huv, one_mul]
  have heu := eVal_eq_of_repr hA hQ hrepr_u
  have hwu := wVal_eq_of_repr hA hQ hrepr_u
  have hev := eVal_eq_of_repr hB hQ hrepr_v
  have hwv := wVal_eq_of_repr hB hQ hrepr_v
  rcases lt_trichotomy (toLex (e0 Q hQ)) (toLex (e0 A hA)) with hQ_lt_A | hQA_eq | hA_lt_Q
  · left
    have hslice_Q : slicePoly (e0 Q hQ) B = c0 Q hQ := by
      have := congrArg (slicePoly (e0 Q hQ)) hABQ
      rw [slicePoly_add, slicePoly_eq_zero_of_lt_e0 hA hQ_lt_A, zero_add] at this
      simpa only [c0] using this
    have heB : e0 B hB = e0 Q hQ := by
      apply e0_eq_of_lt_zero_of_ne_zero hB
      · intro b hlt
        have := congrArg (slicePoly b) hABQ
        rw [slicePoly_add, slicePoly_eq_zero_of_lt_e0 hA (lt_trans hlt hQ_lt_A),
            slicePoly_eq_zero_of_lt_e0 hQ hlt, zero_add] at this
        exact this
      · rw [hslice_Q]
        exact c0_ne_zero Q hQ
    have hcB : c0 B hB = c0 Q hQ := by
      change slicePoly (e0 B hB) B = c0 Q hQ
      rw [heB, hslice_Q]
    refine ⟨?_, ?_⟩
    · rw [hev]
      ext i
      dsimp [Pi.zero_apply]
      rw [heB, sub_self]
    · rw [hwv]
      ext j
      dsimp [Pi.zero_apply]
      rw [hcB, sub_self]
  · have heA : e0 A hA = e0 Q hQ := (congrArg ofLex hQA_eq).symm
    have heu0 : eVal u = 0 := by
      rw [heu]
      ext i
      dsimp [Pi.zero_apply]
      rw [heA, sub_self]
    by_cases heB_eq : e0 B hB = e0 Q hQ
    · right; right; left
      refine ⟨heu0, ?_⟩
      rw [hev]
      ext i
      dsimp [Pi.zero_apply]
      rw [heB_eq, sub_self]
    · right; right; right
      have hQ_le_B : toLex (e0 Q hQ) ≤ toLex (e0 B hB) := by
        by_contra hnot
        have hB_lt_Q : toLex (e0 B hB) < toLex (e0 Q hQ) := lt_of_not_ge hnot
        have hB_lt_A : toLex (e0 B hB) < toLex (e0 A hA) := by
          simpa [heA] using hB_lt_Q
        have := congrArg (slicePoly (e0 B hB)) hABQ
        rw [slicePoly_add, slicePoly_eq_zero_of_lt_e0 hA hB_lt_A,
            slicePoly_eq_zero_of_lt_e0 hQ hB_lt_Q, zero_add] at this
        exact c0_ne_zero B hB this
      have hQ_lt_B : toLex (e0 Q hQ) < toLex (e0 B hB) :=
        lt_of_le_of_ne hQ_le_B (fun h => heB_eq (congrArg ofLex h).symm)
      have hcA : c0 A hA = c0 Q hQ := by
        have := congrArg (slicePoly (e0 Q hQ)) hABQ
        rw [slicePoly_add, slicePoly_eq_zero_of_lt_e0 hB hQ_lt_B, add_zero] at this
        unfold c0
        rwa [heA]
      refine ⟨heu0, ?_⟩
      rw [hwu]
      ext j
      dsimp [Pi.zero_apply]
      rw [hcA, sub_self]
  · right; left
    have hslice_A : slicePoly (e0 A hA) B = -c0 A hA := by
      have := congrArg (slicePoly (e0 A hA)) hABQ
      rw [slicePoly_add, slicePoly_eq_zero_of_lt_e0 hQ hA_lt_Q] at this
      simpa only [c0] using eq_neg_of_add_eq_zero_right this
    have heB : e0 B hB = e0 A hA := by
      apply e0_eq_of_lt_zero_of_ne_zero hB
      · intro b hlt
        have := congrArg (slicePoly b) hABQ
        rw [slicePoly_add, slicePoly_eq_zero_of_lt_e0 hA hlt,
            slicePoly_eq_zero_of_lt_e0 hQ (lt_trans hlt hA_lt_Q), zero_add] at this
        exact this
      · rw [hslice_A]
        exact neg_ne_zero.mpr (c0_ne_zero A hA)
    have hcB : c0 B hB = -c0 A hA := by
      change slicePoly (e0 B hB) B = -c0 A hA
      rw [heB, hslice_A]
    refine ⟨?_, ?_⟩
    · rw [hev, heu]
      ext i
      simp only [heB]
    · rw [hwv, hwu]
      ext j
      simp only [hcB, rootMultiplicity_neg_poly]

/-! ### 5. Ring homomorphism `MilnorK (FRat r) p →+* TruncMilnorRing r p` and witness `ξ` -/

noncomputable def eMod (p : ℕ) (u : (FRat r)ˣ) : Fin r → ZMod p :=
  fun i => (eVal u i : ZMod p)

noncomputable def wMod (p : ℕ) (u : (FRat r)ˣ) : Fin r → ZMod p :=
  fun j => (wVal u j : ZMod p)

lemma eMod_one (p : ℕ) : eMod p (1 : (FRat r)ˣ) = 0 := by
  ext i
  simp [eMod, eVal_one]

lemma wMod_one (p : ℕ) : wMod p (1 : (FRat r)ˣ) = 0 := by
  ext j
  simp [wMod, wVal_one]

lemma eMod_mul (p : ℕ) (u v : (FRat r)ˣ) : eMod p (u * v) = eMod p u + eMod p v := by
  ext i
  simp [eMod, eVal_mul]

lemma wMod_mul (p : ℕ) (u v : (FRat r)ˣ) : wMod p (u * v) = wMod p u + wMod p v := by
  ext j
  simp [wMod, wVal_mul]

noncomputable def unitToTruncHom (r p : ℕ) : Additive (FRat r)ˣ →+ TruncMilnorRing r p where
  toFun a := TruncMilnorRing.deg1 (eMod p a.toMul) (wMod p a.toMul)
  map_zero' := by simp [eMod_one, wMod_one]
  map_add' a b := by
    change TruncMilnorRing.deg1 (eMod p (a.toMul * b.toMul)) (wMod p (a.toMul * b.toMul)) = _
    rw [eMod_mul, wMod_mul, TruncMilnorRing.deg1_add]

noncomputable def milnorToTrunc (r p : ℕ) : MilnorK (FRat r) p →+* TruncMilnorRing r p :=
  RingQuot.lift ⟨(TensorAlgebra.lift ℤ (unitToTruncHom r p).toIntLinearMap).toRingHom, by
    intro x y hrel
    cases hrel with
    | steinberg u v huv =>
      rw [map_zero, map_mul]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, TensorAlgebra.lift_ι_apply]
      change TruncMilnorRing.deg1 (eMod p u) (wMod p u) *
        TruncMilnorRing.deg1 (eMod p v) (wMod p v) = 0
      rw [TruncMilnorRing.deg1_mul]
      rcases steinberg_four_cases huv with ⟨hev, hwv⟩ | ⟨hev, hwv⟩ | ⟨heu, hev⟩ | ⟨heu, hwu⟩
      · have hev' : eMod p v = 0 := by ext i; simp [eMod, hev]
        have hwv' : wMod p v = 0 := by ext j; simp [wMod, hwv]
        refine TruncMilnorRing.ext' rfl (fun _ => rfl) (fun _ => rfl) (fun i k => ?_) (fun i j => ?_) <;>
          simp [hev', hwv']
      · have hev' : eMod p v = eMod p u := by ext i; simp [eMod, hev]
        have hwv' : wMod p v = wMod p u := by ext j; simp [wMod, hwv]
        refine TruncMilnorRing.ext' rfl (fun _ => rfl) (fun _ => rfl) (fun i k => ?_) (fun i j => ?_)
        · simp [hev']; ring
        · simp [hev', hwv']
      · have heu' : eMod p u = 0 := by ext i; simp [eMod, heu]
        have hev' : eMod p v = 0 := by ext i; simp [eMod, hev]
        refine TruncMilnorRing.ext' rfl (fun _ => rfl) (fun _ => rfl) (fun i k => ?_) (fun i j => ?_) <;>
          simp [heu', hev']
      · have heu' : eMod p u = 0 := by ext i; simp [eMod, heu]
        have hwu' : wMod p u = 0 := by ext j; simp [wMod, hwu]
        refine TruncMilnorRing.ext' rfl (fun _ => rfl) (fun _ => rfl) (fun i k => ?_) (fun i j => ?_) <;>
          simp [heu', hwu']
    | natCast =>
      rw [map_natCast, map_zero]
      exact TruncMilnorRing.natCast_p_eq_zero⟩

@[simp]
lemma milnorToTrunc_of (r p : ℕ) (u : (FRat r)ˣ) :
    milnorToTrunc r p (MilnorK.of p u) =
      TruncMilnorRing.deg1 (eMod p u) (wMod p u) := by
  simp [milnorToTrunc, MilnorK.of, RingQuot.lift_mkRingHom_apply, unitToTruncHom]

lemma milnorToTrunc_symbol2 (r p : ℕ) (s : Fin 2 → (FRat r)ˣ) :
    milnorToTrunc r p (MilnorK.symbol p s) =
      { d0 := 0
        e1 := 0
        w1 := 0
        S2 := fun i k => eMod p (s 0) i * eMod p (s 1) k - eMod p (s 0) k * eMod p (s 1) i
        M2 := fun i j => eMod p (s 0) i * wMod p (s 1) j - eMod p (s 1) i * wMod p (s 0) j } := by
  rw [MilnorK.symbol_succ, MilnorK.symbol_one, map_mul, milnorToTrunc_of, milnorToTrunc_of]
  exact TruncMilnorRing.deg1_mul _ _ _ _

/-- Lift a nonzero polynomial `P : RPoly r` to a unit in `(FRat r)ˣ`. -/
noncomputable def mkPolyUnit (P : RPoly r) (hP : P ≠ 0) : (FRat r)ˣ :=
  Units.mk0 (algebraMap (RPoly r) (FRat r) P)
    (fun h0 => hP ((map_eq_zero_iff _ (IsFractionRing.injective (RPoly r) (FRat r))).mp h0))

lemma mkPolyUnit_repr (P : RPoly r) (hP : P ≠ 0) :
    IsUnitRepr (mkPolyUnit P hP) P 1 := by
  simp [IsUnitRepr, mkPolyUnit]

lemma eVal_mkPolyUnit (P : RPoly r) (hP : P ≠ 0) :
    eVal (mkPolyUnit P hP) = fun i => (e0 P hP i : ℤ) := by
  rw [eVal_eq_of_repr hP one_ne_zero (mkPolyUnit_repr P hP)]
  ext i
  simp [e0_one]

lemma wVal_mkPolyUnit (P : RPoly r) (hP : P ≠ 0) :
    wVal (mkPolyUnit P hP) =
      fun (j : Fin r) => (Polynomial.rootMultiplicity ((j : ℕ) : ℂ) (c0 P hP) : ℤ) := by
  rw [wVal_eq_of_repr hP one_ne_zero (mkPolyUnit_repr P hP)]
  ext j
  have hrm1 : Polynomial.rootMultiplicity ((j : ℕ) : ℂ) (1 : ℂ[X]) = 0 :=
    Polynomial.rootMultiplicity_C (1 : ℂ) ((j : ℕ) : ℂ)
  simp [c0_one, hrm1]

noncomputable abbrev pTail (i : Fin r) : RPoly r :=
  MvPolynomial.X i.succ

lemma pTail_ne_zero (i : Fin r) : pTail i ≠ 0 :=
  MvPolynomial.X_ne_zero i.succ

noncomputable abbrev pHead (i : Fin r) : RPoly r :=
  MvPolynomial.X 0 - MvPolynomial.C ((i : ℕ) : ℂ)

lemma coeff_pHead_one_zero (i : Fin r) :
    (pHead i).coeff (mkExp 1 (0 : Fin r → ℕ)) = 1 := by
  classical
  have hsingle : mkExp 1 (0 : Fin r → ℕ) = Finsupp.single (0 : Fin (r + 1)) 1 := by
    ext idx
    refine Fin.cases ?_ ?_ idx
    · simp
    · intro l
      simp
  have hne0 : (0 : Fin (r + 1) →₀ ℕ) ≠ mkExp 1 (0 : Fin r → ℕ) := by
    intro h
    have := (mkExp_eq_zero_iff.mp h.symm).1
    omega
  change (MvPolynomial.X (0 : Fin (r + 1)) : RPoly r).coeff (mkExp 1 (0 : Fin r → ℕ)) -
    (MvPolynomial.C ((i : ℕ) : ℂ) : RPoly r).coeff (mkExp 1 (0 : Fin r → ℕ)) = 1
  rw [MvPolynomial.coeff_C, ite_eq_right hne0, sub_zero, hsingle, MvPolynomial.coeff_X_same]

lemma pHead_ne_zero (i : Fin r) : pHead i ≠ 0 := by
  intro h0
  have := coeff_pHead_one_zero i
  rw [h0] at this
  simp at this

lemma mkExp_zero_single (i : Fin r) :
    mkExp 0 (Pi.single i (1 : ℕ)) = Finsupp.single i.succ 1 := by
  ext idx
  refine Fin.cases ?_ ?_ idx
  · have hi0 : i.succ ≠ 0 := Fin.succ_ne_zero i
    simp [hi0]
  · intro l
    by_cases h : l = i
    · subst h
      simp
    · simp [h]

lemma e0_pTail (i : Fin r) :
    e0 (pTail i) (pTail_ne_zero i) = Pi.single i 1 := by
  classical
  apply e0_eq_of_lt_zero_of_ne_zero (pTail_ne_zero i)
  · intro b hlt
    ext k
    rw [coeff_slicePoly, Polynomial.coeff_zero, MvPolynomial.coeff_X]
    have hne : Finsupp.single i.succ 1 ≠ mkExp k b := by
      intro heq
      rw [← mkExp_zero_single i] at heq
      have hb : Pi.single i 1 = b := (mkExp_inj heq).2
      rw [hb] at hlt
      exact lt_irrefl _ hlt
    simp [hne]
  · intro hzero
    have := congrArg (fun f : ℂ[X] => f.coeff 0) hzero
    rw [coeff_slicePoly, Polynomial.coeff_zero, mkExp_zero_single, MvPolynomial.coeff_X_same]
      at this
    exact one_ne_zero this

lemma c0_pTail (i : Fin r) :
    c0 (pTail i) (pTail_ne_zero i) = 1 := by
  classical
  unfold c0
  rw [e0_pTail i]
  ext k
  rw [coeff_slicePoly, MvPolynomial.coeff_X, ← mkExp_zero_single i, Polynomial.coeff_one]
  by_cases hk : k = 0
  · subst hk
    simp
  · have hne : mkExp 0 (Pi.single i (1 : ℕ)) ≠ mkExp k (Pi.single i 1) := by
      intro heq
      exact hk (mkExp_inj heq).1.symm
    simp [hk, hne]

lemma e0_pHead (i : Fin r) :
    e0 (pHead i) (pHead_ne_zero i) = 0 := by
  apply e0_eq_of_lt_zero_of_ne_zero (pHead_ne_zero i)
  · intro b hlt
    exfalso
    rcases hlt with ⟨l, _, hl⟩
    exact Nat.not_lt_zero _ hl
  · intro hzero
    have := congrArg (fun f : ℂ[X] => f.coeff 1) hzero
    rw [coeff_slicePoly, Polynomial.coeff_zero, coeff_pHead_one_zero] at this
    exact one_ne_zero this

lemma c0_pHead (i : Fin r) :
    c0 (pHead i) (pHead_ne_zero i) = Polynomial.X - Polynomial.C ((i : ℕ) : ℂ) := by
  classical
  unfold c0
  rw [e0_pHead i]
  ext k
  rw [coeff_slicePoly, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_X]
  change (MvPolynomial.X (0 : Fin (r + 1)) : RPoly r).coeff (mkExp k (0 : Fin r → ℕ)) -
      (MvPolynomial.C ((i : ℕ) : ℂ) : RPoly r).coeff (mkExp k (0 : Fin r → ℕ)) = _
  rw [MvPolynomial.coeff_X, MvPolynomial.coeff_C]
  congr 1
  · by_cases hk : k = 1
    · subst hk
      have hsingle : Finsupp.single (0 : Fin (r + 1)) 1 = mkExp 1 (0 : Fin r → ℕ) := by
        ext idx
        refine Fin.cases ?_ ?_ idx
        · simp
        · intro l
          simp
      simp [hsingle]
    · have hne : Finsupp.single (0 : Fin (r + 1)) 1 ≠ mkExp k (0 : Fin r → ℕ) := by
        intro heq
        have := congrArg (fun d => d 0) heq
        simp at this
        exact hk this.symm
      have hk' : ¬ (1 = k) := fun h => hk h.symm
      simp [hne, hk']
  · by_cases hk : k = 0
    · subst hk
      simp [mkExp_zero_zero]
    · have hne : (0 : Fin (r + 1) →₀ ℕ) ≠ mkExp k (0 : Fin r → ℕ) := by
        intro h
        exact hk (mkExp_eq_zero_iff.mp h.symm).1
      simp [hk, hne]

noncomputable def uTail (i : Fin r) : (FRat r)ˣ :=
  mkPolyUnit (pTail i) (pTail_ne_zero i)

noncomputable def uHead (i : Fin r) : (FRat r)ˣ :=
  mkPolyUnit (pHead i) (pHead_ne_zero i)

lemma eMod_uTail (p : ℕ) (i l : Fin r) :
    eMod p (uTail i) l = if l = i then 1 else 0 := by
  simp only [eMod, uTail, eVal_mkPolyUnit, e0_pTail, Pi.single_apply]
  by_cases h : l = i <;> simp [h]

lemma wMod_uTail (p : ℕ) (i j : Fin r) :
    wMod p (uTail i) j = 0 := by
  unfold wMod uTail
  rw [wVal_mkPolyUnit]
  dsimp
  rw [c0_pTail]
  have hrm1 : Polynomial.rootMultiplicity ((j : ℕ) : ℂ) (1 : ℂ[X]) = 0 :=
    Polynomial.rootMultiplicity_C (1 : ℂ) ((j : ℕ) : ℂ)
  simp [hrm1]

lemma eMod_uHead (p : ℕ) (i l : Fin r) :
    eMod p (uHead i) l = 0 := by
  unfold eMod uHead
  rw [eVal_mkPolyUnit]
  dsimp
  rw [e0_pHead]
  simp

lemma wMod_uHead (p : ℕ) (i j : Fin r) :
    wMod p (uHead i) j = if j = i then 1 else 0 := by
  classical
  unfold wMod uHead
  rw [wVal_mkPolyUnit]
  dsimp
  rw [c0_pHead, Polynomial.rootMultiplicity_X_sub_C]
  by_cases h : j = i
  · subst h
    simp
  · have hcast : ¬ (((j : ℕ) : ℂ) = ((i : ℕ) : ℂ)) := by
      intro heq
      exact h (Fin.ext (Nat.cast_inj.mp heq))
    simp [h, hcast]

noncomputable def witnessXi (r p : ℕ) : MilnorK (FRat r) p :=
  ∑ i : Fin r, MilnorK.symbol p ![uTail i, uHead i]

lemma witnessXi_mem_grade (r p : ℕ) : witnessXi r p ∈ MilnorK.grade (FRat r) p 2 := by
  unfold witnessXi
  exact AddSubgroup.sum_mem _ fun i _ => MilnorK.symbol_mem_grade (FRat r) p ![uTail i, uHead i]

lemma milnorToTrunc_witnessXi_S2 (r p : ℕ) :
    (milnorToTrunc r p (witnessXi r p)).S2 = 0 := by
  apply Matrix.ext
  intro l q
  unfold witnessXi
  rw [map_sum, TruncMilnorRing.sum_S2]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [milnorToTrunc_symbol2]
  simp [eMod_uHead]

lemma milnorToTrunc_witnessXi_M2 (r p : ℕ) :
    (milnorToTrunc r p (witnessXi r p)).M2 = (1 : Matrix (Fin r) (Fin r) (ZMod p)) := by
  apply Matrix.ext
  intro l j
  unfold witnessXi
  rw [map_sum, TruncMilnorRing.sum_M2]
  simp only [milnorToTrunc_symbol2, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    eMod_uTail, wMod_uHead, eMod_uHead, wMod_uTail, zero_mul, sub_zero]
  by_cases hlj : l = j
  · subst hlj
    rw [Finset.sum_eq_single l]
    · simp
    · intro i _ hne
      have hne' : l ≠ i := hne.symm
      simp [hne']
    · intro hnot
      exact absurd (Finset.mem_univ l) hnot
  · have hsum0 :
        (∑ i : Fin r, (if l = i then (1 : ZMod p) else 0) * (if j = i then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hli : l = i
      · subst hli
        have hji : j ≠ l := fun h => hlj h.symm
        simp [hji]
      · simp [hli]
    rw [hsum0]
    simp [hlj]

/-! ### 6. Rank-Nullity lower bound `2 * r ≤ 2 * k` (`r ≤ k`) -/

lemma rank_nullity_symplectic_bound {r k p : ℕ} (hp : p.Prime)
    (A B X Y : Matrix (Fin r) (Fin k) (ZMod p))
    (hS : A * Bᵀ - B * Aᵀ = 0)
    (hM : A * Yᵀ - B * Xᵀ = 1) : r ≤ k := by
  have : Fact p.Prime := ⟨hp⟩
  let L : ((Fin k → ZMod p) × (Fin k → ZMod p)) →ₗ[ZMod p] (Fin r → ZMod p) :=
    A.mulVecLin.comp (LinearMap.fst (ZMod p) (Fin k → ZMod p) (Fin k → ZMod p)) -
      B.mulVecLin.comp (LinearMap.snd (ZMod p) (Fin k → ZMod p) (Fin k → ZMod p))
  let Rinv : (Fin r → ZMod p) →ₗ[ZMod p] ((Fin k → ZMod p) × (Fin k → ZMod p)) :=
    LinearMap.prod Yᵀ.mulVecLin Xᵀ.mulVecLin
  let J : (Fin r → ZMod p) →ₗ[ZMod p] ((Fin k → ZMod p) × (Fin k → ZMod p)) :=
    LinearMap.prod Bᵀ.mulVecLin Aᵀ.mulVecLin
  let Jleft : ((Fin k → ZMod p) × (Fin k → ZMod p)) →ₗ[ZMod p] (Fin r → ZMod p) :=
    Y.mulVecLin.comp (LinearMap.snd (ZMod p) (Fin k → ZMod p) (Fin k → ZMod p)) -
      X.mulVecLin.comp (LinearMap.fst (ZMod p) (Fin k → ZMod p) (Fin k → ZMod p))
  have hLR : ∀ z : Fin r → ZMod p, L (Rinv z) = z := by
    intro z
    change A.mulVec (Yᵀ.mulVec z) - B.mulVec (Xᵀ.mulVec z) = z
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, hM, Matrix.one_mulVec]
  have hM_tr : Y * Aᵀ - X * Bᵀ = (1 : Matrix (Fin r) (Fin r) (ZMod p)) := by
    apply Matrix.transpose_inj.mp
    simpa [Matrix.transpose_sub, Matrix.transpose_mul] using hM
  have hJleft : ∀ w : Fin r → ZMod p, Jleft (J w) = w := by
    intro w
    change Y.mulVec (Aᵀ.mulVec w) - X.mulVec (Bᵀ.mulVec w) = w
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, hM_tr, Matrix.one_mulVec]
  have hLJ : ∀ w : Fin r → ZMod p, L (J w) = 0 := by
    intro w
    change A.mulVec (Bᵀ.mulVec w) - B.mulVec (Aᵀ.mulVec w) = 0
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, hS, Matrix.zero_mulVec]
  have hL_surj : LinearMap.range L = ⊤ := by
    rw [eq_top_iff]
    intro z _
    exact ⟨Rinv z, hLR z⟩
  have hJ_inj : Function.Injective J :=
    Function.LeftInverse.injective hJleft
  have hrange_le_ker : LinearMap.range J ≤ LinearMap.ker L := by
    rintro _ ⟨w, rfl⟩
    exact hLJ w
  have hr_rangeL : Module.finrank (ZMod p) (LinearMap.range L) = r := by
    rw [hL_surj, finrank_top]
    simp
  have hr_rangeJ : Module.finrank (ZMod p) (LinearMap.range J) = r := by
    rw [LinearMap.finrank_range_of_inj hJ_inj]
    simp
  have hr_le_ker : r ≤ Module.finrank (ZMod p) (LinearMap.ker L) :=
    calc
      r = Module.finrank (ZMod p) (LinearMap.range J) := hr_rangeJ.symm
      _ ≤ Module.finrank (ZMod p) (LinearMap.ker L) := Submodule.finrank_mono hrange_le_ker
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  have hmid : Module.finrank (ZMod p) ((Fin k → ZMod p) × (Fin k → ZMod p)) = k + k := by
    simp [Module.finrank_prod]
  omega

theorem degree_two_ge_proof (m : ℕ) (hm : 1 ≤ m) (p : ℕ) (hp : p.Prime) :
    ∀ k ∈ MilnorK.symbolLengthBounds (MvRatFunc (Fin m) ℂ) p 2, m - 1 ≤ k := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases eq_or_ne r 0 with rfl | _
  · intro k _
    exact Nat.zero_le k
  · intro k hk
    rcases hk (witnessXi r p) (witnessXi_mem_grade r p) with ⟨k', hk'le, s, hs⟩
    let A : Matrix (Fin r) (Fin k') (ZMod p) := Matrix.of fun i t => eMod p (s t 0) i
    let B : Matrix (Fin r) (Fin k') (ZMod p) := Matrix.of fun i t => eMod p (s t 1) i
    let X : Matrix (Fin r) (Fin k') (ZMod p) := Matrix.of fun j t => wMod p (s t 0) j
    let Y : Matrix (Fin r) (Fin k') (ZMod p) := Matrix.of fun j t => wMod p (s t 1) j
    have hΦ := congrArg (milnorToTrunc r p) hs
    have hS : A * Bᵀ - B * Aᵀ = 0 := by
      apply Matrix.ext
      intro i l
      have hSl := congrFun (congrFun (congrArg TruncMilnorRing.S2 hΦ) i) l
      rw [milnorToTrunc_witnessXi_S2, map_sum, TruncMilnorRing.sum_S2] at hSl
      simp only [milnorToTrunc_symbol2, Finset.sum_sub_distrib] at hSl
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
      dsimp [A, B]
      have hcomm : (∑ t : Fin k', eMod p (s t 1) i * eMod p (s t 0) l) =
          ∑ t : Fin k', eMod p (s t 0) l * eMod p (s t 1) i :=
        Finset.sum_congr rfl fun t _ => mul_comm _ _
      rw [hcomm, ← hSl]
      rfl
    have hM : A * Yᵀ - B * Xᵀ = 1 := by
      apply Matrix.ext
      intro i j
      have hMj := congrFun (congrFun (congrArg TruncMilnorRing.M2 hΦ) i) j
      rw [milnorToTrunc_witnessXi_M2, map_sum, TruncMilnorRing.sum_M2] at hMj
      simp only [milnorToTrunc_symbol2, Finset.sum_sub_distrib] at hMj
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
      dsimp [A, B, X, Y]
      exact hMj.symm
    exact (rank_nullity_symplectic_bound hp A B X Y hS hM).trans hk'le

end PolyValuations

end MilnorK2Proof
