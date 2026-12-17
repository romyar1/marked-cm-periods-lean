import ColmezArithmetic.ArchResidue
import Lib.Adelic.Reduction.FirstMinimumShortBases
import Lib.Adelic.AutomorphicForms.PAdicGauge
import Lib.Adelic.Unitary.CongruenceLevels
import Lib.Adelic.Hecke.ClassSums

/-!
# A residue code for definite unitary double cosets

We use the pair of invariants from Axiom Math's
`New.UpperBound.Size.ClassCount` at c578e9b1, with an arbitrary CM field,
rank and different multiple. A short frame need only be a rational
basis, so its Gram matrix alone need not recover the lattice. The second
matrix records the inverse frame modulo the integral finite adeles.

We bound the entries of both matrices simultaneously and reduce them
modulo a single rational integer using `card_small_integral_tuples`.
The congruence-level bound then follows by a double-coset surjection.
-/

noncomputable section

namespace Colmez.Arch

open NumberField New New.Space Matrix Fintype DoubleCoset Units

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- Coordinates of a rational basis at the finite lattice of a class. -/
def frameAt (g : StdClasses (stdLevel E n)) (Y : GL n E) : GL n (𝔸f E) :=
  (g.out⁻¹ : Gf E n) * Y.map (algebraMap E (𝔸f E))

/-- A short integral frame and a rational approximation to its inverse. -/
structure Frame (g : StdClasses (stdLevel E n)) (N : ℕ) where
  Y : GL n E
  X : Matrix n n E
  integral : IsIntMatrix (Ô E) (frameAt g Y).val
  short : ∀ (w : InfinitePlace E) (i j : n), ‖Φ w (Y i j)‖ ≤ shortBasisConst E n N
  near : IsIntMatrix (Ô E) ((frameAt g Y)⁻¹.val - X.map (algebraMap E (𝔸f E)))
  small : ∀ (w : InfinitePlace E) (i j : n), ‖Φ w (X i j)‖ ≤ Core.numInfPlaces E * N

variable {N : ℕ} {g g' : StdClasses (stdLevel E n)}

theorem exists_frame [NeZero N] (hN : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    (g : StdClasses (stdLevel E n)) : Nonempty (Frame g N) := by
  obtain ⟨Y, hi, hs⟩ := exists_short_basis_stdSpace hN g.out
  have approx (i j : n) : ∃ x : E,
      (frameAt g Y)⁻¹.val i j - algebraMap E (𝔸f E) x ∈ Ô E ∧
      ∀ w : InfinitePlace E, ‖Φ w x‖ ≤ Core.numInfPlaces E * N := by
    simpa using exists_principal_near_of_mem_differentIdeal NeZero.out hN 0
      ((frameAt g Y)⁻¹.val i j)
  choose X hX hb using approx
  exact ⟨⟨Y, Matrix.of X, hi, fun w => hs (Φ w), hX, fun w i j => hb i j w⟩⟩

namespace Frame

def gram (p : Frame g N) : GL n E := star p.Y * p.Y

/-- The two integral matrices determine the double coset. -/
def code (p : Frame g N) (t : Bool × n × n) : E :=
  (if t.1 then p.gram.val * p.X else p.gram.val) t.2.1 t.2.2

theorem integral_product (p : Frame g N) :
    IsIntMatrix (Ô E) ((frameAt g p.Y).val * p.X.map (algebraMap E (𝔸f E))) := by
  have h := p.integral.mul p.near
  rw [mul_sub, Units.mul_inv] at h
  simpa using IsIntMatrix.one.sub h

theorem class_eq (p : Frame g N) (q : Frame g' N) (h : p.code = q.code) : g = g' := by
  have hgram : p.gram.val = q.gram.val :=
    Matrix.ext fun i j => congrFun h (false, i, j)
  have hprod : p.gram.val * p.X = q.gram.val * q.X :=
    Matrix.ext fun i j => congrFun h (true, i, j)
  rw [hgram] at hprod
  have hX : p.X = q.X := q.gram.mul_right_inj.mp hprod
  have hint : IsIntMatrix (Ô E) (frameAt g p.Y * (frameAt g' q.Y)⁻¹).val := by
    have hdiff := p.integral.mul q.near
    rw [mul_sub, ← hX] at hdiff
    simpa only [val_mul, sub_add_cancel] using hdiff.add p.integral_product
  have hu : q.Y * p.Y⁻¹ ∈ U (stdSpace E n).J := by
    apply gram_mul_of_gram_eq rfl
    apply gram_inv_of_gram_eq
    simpa [gram, star_eq_conjTranspose] using hgram
  let u := (stdSpace E n).embFin ⟨q.Y * p.Y⁻¹, hu⟩
  let k := (u * g.out)⁻¹ * g'.out
  have hk : k ∈ stdLevel E n := by
    have he : (k : GL n (𝔸f E)) = frameAt g p.Y * (frameAt g' q.Y)⁻¹ := by
      simp [k, u, frameAt, mul_assoc]
    rwa [mem_stdLevel, he]
  apply Quotient.out_equiv_out.mp
  exact rel_iff.mpr ⟨u, ⟨_, rfl⟩, k, hk, by simp [k, mul_assoc]⟩

private theorem integral_pair {A B : Matrix n n E} (z : Gf E n)
    (ha : IsIntMatrix (Ô E) ((z : Matrix n n (𝔸f E)) * A.map (algebraMap E (𝔸f E))))
    (hb : IsIntMatrix (Ô E) ((z : Matrix n n (𝔸f E)) * B.map (algebraMap E (𝔸f E))))
    (i j : n) : IsIntegral ℤ ((Aᴴ * B) i j) := by
  have hi := (ha.conjTranspose.mul IsIntMatrix.one).mul hb
  rw [U.gram_invariant z] at hi
  rw [← algebraMap_mem_Ô]
  simpa [Matrix.mul_apply] using hi i j

theorem integral_code (p : Frame g N) (t : Bool × n × n) : IsIntegral ℤ (p.code t) := by
  have hy : IsIntMatrix (Ô E) (((g.out⁻¹ : Gf E n) : Matrix n n (𝔸f E)) *
      (p.Y.val * p.X).map (algebraMap E (𝔸f E))) := by
    simpa [Matrix.map_mul, ← mul_assoc, frameAt] using p.integral_product
  rcases t with ⟨_|_, i, j⟩
  · exact integral_pair (g.out⁻¹ : Gf E n) (A := p.Y.val) (B := p.Y.val)
      p.integral p.integral i j
  · simpa [code, gram, star_eq_conjTranspose, mul_assoc] using
      integral_pair (g.out⁻¹ : Gf E n) (A := p.Y.val) p.integral hy i j

omit [DecidableEq n] in
private theorem entry_mul_bound {A B : Matrix n n E} (w : InfinitePlace E) {a b : ℝ}
    (ha : ∀ i j, ‖Φ w (A i j)‖ ≤ a) (hb : ∀ i j, ‖Φ w (B i j)‖ ≤ b)
    (i j : n) : ‖Φ w ((A * B) i j)‖ ≤ card n * (a * b) := by
  simp only [Matrix.mul_apply, map_sum, map_mul]
  refine (norm_sum_le _ _).trans ?_
  have h (k : n) : ‖Φ w (A i k) * Φ w (B k j)‖ ≤ a * b := by
    rw [norm_mul]
    exact mul_le_mul (ha i k) (hb k j) (norm_nonneg _) ((norm_nonneg _).trans (ha i k))
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun k _ => h k)

/-- We use the same radius for the two matrices. The `1` in the
parenthesis also covers the empty-rank case. -/
def radius (f r N : ℕ) : ℕ := r * (2 * N * (f * r)) ^ 2 * (1 + r * f * N)

theorem code_le (p : Frame g N) (t : Bool × n × n) (w : InfinitePlace E) :
    ‖Φ w (p.code t)‖ ≤ radius (Core.numInfPlaces E) (card n) N := by
  let c : ℝ := shortBasisConst E n N
  have hg (i j : n) : ‖Φ w (p.gram.val i j)‖ ≤ card n * (c * c) := by
    have hstar (k l : n) : ‖Φ w (p.Y.valᴴ k l)‖ ≤ c := by
      simpa [c] using p.short w l k
    exact entry_mul_bound w hstar (p.short w) i j
  rcases t with ⟨_|_, i, j⟩
  · refine (hg i j).trans ?_
    unfold radius c shortBasisConst
    push_cast
    rw [← sq]
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  · refine (entry_mul_bound w hg (p.small w) i j).trans ?_
    unfold radius c shortBasisConst
    push_cast
    rw [mul_add, mul_one]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact le_of_eq (by ring)

end Frame

/-- Explicit genus bound with the field, rank and different multiple
allowed to vary. -/
theorem maximal_classes_le [NeZero N] (hN : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) :
    Nat.card (StdClasses (stdLevel E n)) ≤
      (1 + 2 * Frame.radius (Core.numInfPlaces E) (card n) N) ^
        (4 * Core.numInfPlaces E * card n ^ 2) := by
  let p := fun g : StdClasses (stdLevel E n) => Classical.choice (exists_frame hN g)
  have hi : Function.Injective (fun g => (p g).code) :=
    fun {x y} h => (p x).class_eq (p y) h
  refine (card_small_integral_tuples (fun g => (p g).code) hi
    (fun g => (p g).integral_code) (fun g => (p g).code_le)).trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_bool]
  ring

open Subgroup in
/-- From the maximal integral level to *any* subgroup containing the
principal congruence group, with the full matrix entry count. -/
theorem level_classes_le [NeZero N] (hN : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    {G : ℕ} [NeZero G] {K : Subgroup (Gf E n)} (hK : principalLevel n (G : 𝓞 E) ≤ K) :
    Nat.card (StdClasses K) ≤
      (1 + 2 * Frame.radius (Core.numInfPlaces E) (card n) N) ^
        (4 * Core.numInfPlaces E * card n ^ 2) * G ^ (2 * Core.numInfPlaces E * card n ^ 2) := by
  have : Fact ((G : 𝓞 E) ≠ 0) := ⟨NeZero.out⟩
  have hfi : (principalLevel n (G : 𝓞 E)).relIndex (stdLevel E n) ≠ 0 :=
    relIndex_ne_zero_of_isLevel _
  have : (K.subgroupOf (stdLevel E n)).FiniteIndex :=
    ⟨fun hz => hfi (relIndex_eq_zero_of_le_left hK hz)⟩
  have hindex : K.relIndex (stdLevel E n) ≤ G ^ (2 * Core.numInfPlaces E * card n ^ 2) := by
    refine (relIndex_le_of_le_left hK hfi).trans ((relIndex_principalLevel_le NeZero.out).trans_eq ?_)
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, finrank_eq_two_mul_card_infinitePlace,
      ← pow_mul]
  have h := Nat.card_le_card_of_surjective _
    (surjective_doubleCoset_mk_mul (stdSpace E n).Γf (stdLevel E n) K)
  rw [Nat.card_prod, ← index, ← relIndex] at h
  exact h.trans (Nat.mul_le_mul (maximal_classes_le hN) hindex)

end Colmez.Arch
